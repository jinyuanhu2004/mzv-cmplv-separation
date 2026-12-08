import GeneralGrowth

/-! Finite form of the Carlitz–Sheats digit-allocation theorem. The
polynomial exponent N supplies digit capacities. If the normalized
coefficient at x^m corresponds to a monic of degree d, its ordinary
polynomial degree is d*N−m. Thus uniqueness of the maximum polynomial
degree is precisely uniqueness of the minimum offsetCost here.
See S. Shi, Canad. Math. Bull., Theorem 2.1 (Carlitz–Sheats),
doi:10.4153/S0008439521000035. -/

namespace MZV.GeneralGrowth
open Thakur Packets PacketCoefficients Joint

def digitLoad (p i : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => digit p k i + digitLoad p i ks

def parts (q : Nat) (ks : List Nat) := ∀ k∈ks, 0<k ∧ q-1∣k

def FiniteFeasible (p q N : Nat) (ks : List Nat) : Prop :=
  parts q ks ∧ ∀ i, digitLoad p i ks ≤ digit p N i

/-- Finite no-carry allocations of the positive q-even coordinates of a
degree-d monic. The unused digits are exactly the residual monic coordinate. -/
def FiniteUniqueMinimum (p q : Nat) : Prop :=
  ∀ N d, (∃ ks, ks.length=d ∧ FiniteFeasible p q N ks) →
  ∃ ks, ks.length=d ∧ FiniteFeasible p q N ks ∧
    ∀ ys, ys.length=d → FiniteFeasible p q N ys →
      offsetCost 0 ks≤offsetCost 0 ys ∧ (offsetCost 0 ys=offsetCost 0 ks → ys=ks)

theorem digit_sum_without_carry {p s k : Nat} (hp : 1<p) (hs : 0<s)
    (h : ∀ i, digit p (s-1) i+digit p k i<p) (i : Nat) :
    digit p (s+k-1) i = digit p (s-1) i + digit p k i := by
  obtain ⟨xs,hx,hd⟩ := digit_list hp k
  have hf : fits p s xs := fun i => (hd i).symm ▸ h i
  have he := raw_digits hp s xs hf i
  rwa [hx,hd,show s-1+k=s+k-1 by omega] at he

theorem admissible_iff_budget {p : Nat} (hp : 1<p) (q s : Nat) (hs : 0<s) (ks : List Nat) :
    admissible p q s ks ↔ parts q ks ∧ ∀ i, digit p (s-1) i+digitLoad p i ks<p := by
  induction ks generalizing s with
  | nil =>
    refine ⟨fun _ => ⟨by simp [parts],?_⟩,fun _ => trivial⟩
    exact fun i => by simpa only [digitLoad,Nat.add_zero,digit] using Nat.mod_lt ((s-1)/p^i) (by omega : 0<p)
  | cons k ks ih =>
    constructor
    · rintro ⟨hpart,hadd,hk⟩
      obtain ⟨hp',he⟩ := (ih (s+k) (by omega)).mp hk
      refine ⟨fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ hpart) (hp' j),?_⟩
      intro i
      have hi := he i
      rw [digit_sum_without_carry hp hs hadd] at hi
      change digit p (s-1) i+(digit p k i+digitLoad p i ks)<p
      omega
    · rintro ⟨hp',he⟩
      have hsum i := he i
      simp only [digitLoad] at hsum
      have hk i : digit p (s-1) i+digit p k i<p := by have := hsum i; omega
      exact ⟨hp' k (by simp),hk,(ih (s+k) (by omega)).mpr
        ⟨fun j hj => hp' j (by simp [hj]),fun i => by
          rw [digit_sum_without_carry hp hs hk]; have := hsum i; omega⟩⟩

private theorem digit_high {p u M i : Nat} (hp : 1<p) (hu : u < p^M) (hi : M≤i) :
    digit p u i=0 := by
  have hle := Nat.pow_le_pow_right (by omega : 0<p) hi
  simp [digit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hu hle)]

/-- The first M digits of p^M−1−u are the (p−1)-complements of the digits of u. -/
theorem complement_digit {p : Nat} (hp : 1<p) (M : Nat) {u : Nat} (hu : u<p^M) (i : Nat) (hi : i<M) :
    digit p (p^M-1-u) i=p-1-digit p u i := by
  induction M generalizing u i with
  | zero => omega
  | succ M ih =>
    let a := p^M
    let v := u/p
    let r := u%p
    have hU : r+p*v=u := Nat.mod_add_div .. 
    have hr : r<p := Nat.mod_lt _ (by omega)
    have hv : v<a := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr
      simpa only [Nat.pow_succ] using hu
    have heq : p*(a-1-v)+p+p*v=p*a := by
      rw [←Nat.mul_succ,←Nat.mul_add,show (a-1-v).succ+v=a by omega]
    have split : p^(M+1)-1-u=(p-1-r)+p*(a-1-v) := by
      rw [Nat.pow_succ']; change p*a-1-u=_
      omega
    cases i with
    | zero =>
      simp only [digit,Nat.pow_zero,Nat.div_one,split,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    | succ i =>
      rw [next_digit,next_digit,split,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega : p-1-r<p),
        Nat.zero_add]
      exact ih hv i (by omega)

private theorem cost_bounds_entry (j : Nat) (ks : List Nat) (k : Nat) (hk : k∈ks) :
    k≤offsetCost j ks := by
  induction ks generalizing j with
  | nil => simp at hk
  | cons b ks ih =>
    change k≤(j+1)*b+offsetCost (j+1) ks
    rcases List.mem_cons.mp hk with rfl|h
    · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right ..)
    · exact Nat.le_trans (ih (j+1) h) (Nat.le_add_left ..)

private theorem load_high {p M i : Nat} (hp : 1<p) (hi : M≤i) (ks : List Nat)
    (h : ∀ k∈ks,k<p^M) : digitLoad p i ks=0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [digitLoad,digit_high hp (h k (by simp)) hi,ih (fun k hk => h k (by simp [hk])),Nat.zero_add]

theorem finite_of_small {p q s M : Nat} (hp : 1<p) (hs : 0<s) (hw : s≤p^M)
    (ks : List Nat) (hh : admissible p q s ks) (hc : offsetCost 0 ks<p^M) :
    FiniteFeasible p q (p^M-s) ks := by
  obtain ⟨parts,hb⟩ := (admissible_iff_budget hp q s hs ks).mp hh
  refine ⟨parts,?_⟩
  intro i
  by_cases h : i<M
  · have e : p^M-s=p^M-1-(s-1) := by omega
    rw [e,complement_digit hp M (by omega) i h]
    have hi := hb i
    omega
  · rw [load_high hp (by omega : M≤i) ks (fun k hk => Nat.lt_of_le_of_lt (cost_bounds_entry 0 ks k hk) hc)]
    exact Nat.zero_le _

theorem adm_of_finite {p q s M : Nat} (hp : 1<p) (hs : 0<s) (hw : s≤p^M)
    (ks : List Nat) (h : FiniteFeasible p q (p^M-s) ks) : admissible p q s ks := by
  apply (admissible_iff_budget hp q s hs ks).mpr
  refine ⟨h.1,?_⟩
  intro i
  have hi := h.2 i
  have hd : digit p (s-1) i<p := Nat.mod_lt _ (by omega)
  by_cases hh : i<M
  · rw [show p^M-s=p^M-1-(s-1) by omega,complement_digit hp M (by omega) i hh] at hi
    omega
  · rw [digit_high hp (by omega : p^M-s<p^M) (by omega : M≤i)] at hi
    omega

/-- A single finite approximation suffices, even though the negative
exponent supplies infinitely many digits. -/
theorem least_from_finite {p q s d : Nat} (hp : 1<p) (hs : 0<s)
    (H : FiniteUniqueMinimum p q) (nonempty : ∃ ks, ks.length=d ∧ admissible p q s ks) :
    ∃ ks, Least p q s d ks := by
  obtain ⟨ys,hy,hgood⟩ := nonempty
  let B := offsetCost 0 ys
  let M := max s B
  have hbig : M<p^M := Nat.lt_pow_self hp
  have hw : s≤p^M := Nat.le_trans (Nat.le_max_left ..) (Nat.le_of_lt hbig)
  have hB : B<p^M := Nat.lt_of_le_of_lt (Nat.le_max_right ..) hbig
  have fy := finite_of_small hp hs hw ys hgood hB
  obtain ⟨ks,hk,fg,hMin⟩ := H (p^M-s) d ⟨ys,hy,fy⟩
  have hsm : offsetCost 0 ks < p^M := Nat.lt_of_le_of_lt (hMin ys hy fy).1 hB
  refine ⟨ks,hk,adm_of_finite hp hs hw ks fg,?_,?_⟩
  · intro xs hx had
    by_cases hl : offsetCost 0 xs<p^M
    · exact (hMin xs hx (finite_of_small hp hs hw xs had hl)).1
    · omega
  · intro xs hx had hcost
    exact (hMin xs hx (finite_of_small hp hs hw xs had (by omega))).2 hcost

theorem degree_growth_of_carlitz_sheats {K : Type u} [CutoffRing K] (A : Alphabet K) {p f : Nat}
    (hp : MZV.FieldMoments.PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (H : FiniteUniqueMinimum p A.elems.length) : DegreeGrowth A hOne hd := by
  have ch := MZV.FieldMoments.characteristic_of_prime_power A hOne hd hp size
  apply growth_from_unique A hp.1 hq ch hOne hd
  intro s hs d
  exact least_from_finite hp.1 hs H (has_admissible A hp.1 hq ch hOne hd s d hs)

end MZV.GeneralGrowth
