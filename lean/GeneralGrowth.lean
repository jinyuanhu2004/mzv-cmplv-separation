import PacketHigher

/-! All-degree expansion in the free coefficients of a monic polynomial.
The remaining minimum principle is a statement of integer combinatorics. -/

namespace MZV.GeneralGrowth

open Thakur CutoffRing Carlitz Packets PacketCoefficients FieldMoments Joint

variable {K : Type u} [CutoffRing K]

def offsetCost (j : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => (j+1)*k+offsetCost (j+1) ks

def admissible (p q s : Nat) : List Nat → Prop
  | [] => True
  | k::ks => (0<k ∧ q-1∣k) ∧ (∀ i, digit p (s-1) i+digit p k i<p) ∧
    admissible p q (s+k) ks

/-- The residual monic polynomial after the first j variable coefficients
have been set to zero. -/
private abbrev padded (j : Nat) (a : List K) := List.replicate j (0:K) ++ a
private abbrev inv (a : List K) : Series K := ⟨inverseCoeff a⟩

def residual (A : Alphabet K) (j d s n : Nat) : K :=
  fs (fun a => (seriesPow (inv (padded j a)) s).coeff n) (monics A d)

private theorem pad_zero (j : Nat) (a : List K) : padded j (0::a)=padded (j+1) a := by
  change List.replicate j 0 ++ 0::a = List.replicate (j+1) 0 ++ a
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (List.cons _) ih

private theorem den_free (a : List K) (j : Nat) (b : K) :
    denominator (padded j (b::a)) = denominator (padded (j+1) a)+monomial (j+1) b := by
  rw [←pad_zero j a]
  apply Series.ext
  funext n
  cases n with
  | zero => exact (add_zero _).symm
  | succ n =>
    change (((List.replicate j (0:K))++b::a)[n]?).getD 0 =
      (((List.replicate j (0:K))++0::a)[n]?).getD 0+(if n+1=j+1 then b else 0)
    by_cases h : n<j
    · rw [List.getElem?_append_left (by simpa using h),List.getElem?_append_left (by simpa using h),
        if_neg (by omega),add_zero]
    · have hg : (List.replicate j (0:K)).length≤n := by simpa using Nat.le_of_not_lt h
      simp only [List.getElem?_append_right hg,List.length_replicate]
      by_cases e : n=j
      · subst n; simp [zero_add]
      · have hp : 0<n-j := by omega
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-j≠0)
        rw [if_neg (by omega),add_zero,hk]
        rfl

private theorem fs_swap' {α : Type v} {β : Type w} (xs : List α) (ys : List β) (f : α → β → K) :
    fs (fun a => fs (f a) ys) xs=fs (fun b => fs (fun a => f a b) xs) ys :=
  PacketCoefficients.fs_swap xs ys f

/-- Peeling the next coefficient yields a one-axis Taylor sum involving
a signed binomial coefficient, a field moment, and a residual of smaller
dimension. -/
theorem residual_succ (A : Alphabet K) (j d s n : Nat) :
    residual A j (d+1) s n =
      degreeSum (fun k => if (j+1)*k≤n then (negBinom s k*moment A k) *
          residual A (j+1) d (s+k) (n-(j+1)*k) else 0) (n+1) := by
  change fs _ (A.elems.flatMap (fun b => (monics A d).map (List.cons b)))=_
  rw [fs_flat]
  simp only [fs_map]
  rw [fs_swap']
  have haxis (a : List K) := average_axis A (denominator (padded (j+1) a)) (inv (padded (j+1) a))
    (denominator_mul_inverse _) (j+1) (by omega) (fun b => inv (padded j (b::a)))
    (fun b => by rw [←den_free]; exact denominator_mul_inverse _) s n
  simp only [haxis]
  rw [fs_degreeSum]
  apply degree_eq
  intro k _
  by_cases h : (j+1)*k≤n
  · simp only [if_pos h,fs_mul]; rfl
  · simp only [if_neg h,fs_zero]

private theorem padded_empty (j s n : Nat) (A : Alphabet K) :
    residual A j 0 s n = if n=0 then 1 else 0 := by
  have den : denominator (List.replicate j (0:K))=1 := by
    apply Series.ext
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change ((List.replicate j (0:K))[n]?).getD 0=0
      by_cases h : n<j <;> simp [List.getElem?_replicate,h]
  have h := denominator_mul_inverse (List.replicate j (0:K))
  rw [den,mul_comm,mul_one] at h
  change (seriesPow (inv (List.replicate j 0 ++ [])) s).coeff n + 0 = _
  rw [List.append_nil,add_zero]
  unfold inv
  rw [h]
  have e : seriesPow (1:Series K) s=1 := degreeFactor_zero 2 s
  rw [e]
  rfl

private theorem factor_nz (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0) (hd : DomainLaw K) {s : Nat} (hs : 0<s) (k : Nat) :
    negBinom s k * moment A k ≠0 ↔ (0<k ∧ A.elems.length-1∣k) ∧
      ∀ i, digit p (s-1) i + digit p k i < p := by
  rw [nonzero_mul_iff hd,negative_lucas hp ch hOne hd hs,moment_nz A hq hOne hd]
  exact and_comm

/-- Every nonzero normalized coefficient has an admissible carry-free
allocation of the required weight. -/
theorem allocation_of_nonzero (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0) (hd : DomainLaw K) (j d s n : Nat) (hs : 0<s)
    (hn : residual A j d s n ≠ 0) :
    ∃ ks, ks.length=d ∧ admissible p A.elems.length s ks ∧ offsetCost j ks=n := by
  induction d generalizing j s n with
  | zero =>
    rw [padded_empty] at hn
    by_cases e : n=0
    · exact ⟨[],rfl,trivial,e.symm⟩
    · rw [if_neg e] at hn; exact False.elim (hn rfl)
  | succ d ih =>
    rw [residual_succ] at hn
    obtain ⟨k,_,h⟩ := degree_nz _ _ hn
    by_cases he : (j+1)*k≤n
    · rw [if_pos he,nonzero_mul_iff hd,factor_nz A hp hq ch hOne hd hs k] at h
      obtain ⟨ks,hl,had,hc⟩ := ih (j+1) (s+k) _ (by omega) h.2
      exact ⟨k::ks,by simp [hl],⟨h.1.1,h.1.2,had⟩,by simp only [offsetCost]; omega⟩
    · rw [if_neg he] at h; exact False.elim (h rfl)

private theorem degree_only (f : Nat → K) (N k : Nat) (hk : k<N) (h : ∀ i<N, i≠k → f i=0) :
    degreeSum f N = f k := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases eq : k=n
    · subst k
      have hz (i : Nat) (hi : i≤n) : degreeSum f i=0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [degreeSum,ih (by omega),h i (by omega) (by omega),add_zero]
      rw [degreeSum,hz _ (by omega),zero_add]
    · rw [degreeSum,ih (by omega) (fun i hi => h i (by omega)),h n (by omega) (Ne.symm eq),add_zero]

/-- Conversely, a unique admissible allocation at a fixed order yields a
nonzero coefficient. This is a local statement, independent of a global
greedy-minimum theorem. -/
theorem nonzero_of_unique (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (j s : Nat) (hs : 0<s) (ks : List Nat) (had : admissible p A.elems.length s ks)
    (hu : ∀ zs, zs.length=ks.length → admissible p A.elems.length s zs →
      offsetCost j zs=offsetCost j ks → zs=ks) :
    residual A j ks.length s (offsetCost j ks) ≠ 0 := by
  induction ks generalizing j s with
  | nil =>
    change residual A j 0 s 0 ≠ 0
    rw [padded_empty,if_pos rfl]; exact hOne
  | cons k ks ih =>
    let T := offsetCost (j+1) ks
    let N := (j+1)*k+T
    have hg : 0<k := had.1.1
    have hi : k ≤ (j+1)*k := Nat.le_mul_of_pos_left k (by omega)
    have hkN : k<N+1 := by dsimp [N]; omega
    let f := fun r => if (j+1)*r≤N then (negBinom s r*moment A r) *
              residual A (j+1) ks.length (s+r) (N-(j+1)*r) else 0
    have hr (r : Nat) (_hr : r<N+1) (he : r≠k) : f r=0 := by
      apply Classical.byContradiction
      intro hNZ
      change f r≠0 at hNZ
      unfold f at hNZ
      by_cases h : (j+1)*r≤N
      · rw [if_pos h,nonzero_mul_iff hd,factor_nz A hp hq ch hOne hd hs] at hNZ
        obtain ⟨ys,hy,hay,hval⟩ := allocation_of_nonzero A hp hq ch hOne hd (j+1) ks.length (s+r) _ (by omega) hNZ.2
        have ee := hu (r::ys) (by simp [hy]) ⟨hNZ.1.1,hNZ.1.2,hay⟩ (by
          change (j+1)*r+offsetCost (j+1) ys = N
          omega)
        exact he (List.cons.inj ee).1
      · rw [if_neg h] at hNZ; exact hNZ rfl
    change residual A j (ks.length+1) s N ≠ 0
    rw [residual_succ]
    change degreeSum f (N+1)≠0
    rw [degree_only f _ k hkN hr]
    unfold f
    have hn : (j+1)*k≤N := Nat.le_add_right .. 
    rw [if_pos hn, show N-(j+1)*k=T by dsimp [N]; omega, nonzero_mul_iff hd,
      factor_nz A hp hq ch hOne hd hs]
    refine ⟨⟨had.1,had.2.1⟩, ih (j+1) (s+k) (by omega) had.2.2 ?_⟩
    intro ys hy hay he
    have e := hu (k::ys) (by simp [hy]) ⟨had.1,had.2.1,hay⟩ (by simp [offsetCost,he])
    exact (List.cons.inj e).2

/-- A unique least allocation. This involves only natural numbers and digit
inequalities, not a property of power sums. -/
structure Least (p q s d : Nat) (ks : List Nat) : Prop where
  len : ks.length=d
  good : admissible p q s ks
  least : ∀ ys, ys.length=d → admissible p q s ys → offsetCost 0 ks ≤ offsetCost 0 ys
  unique : ∀ ys, ys.length=d → admissible p q s ys → offsetCost 0 ys=offsetCost 0 ks → ys=ks

theorem residual_at_zero (A : Alphabet K) (d s n : Nat) :
    (powerSum A d s).coeff (d*s+n)=residual A 0 d s n := sum_monic A d s n

theorem order_from_least (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {s d : Nat} (hs : 0<s) {ks : List Nat} (H : Least p A.elems.length s d ks) :
    HasXOrder (powerSum A d s) (d*s+offsetCost 0 ks) := by
  constructor
  · intro n hn
    by_cases hl : n<d*s
    · exact powerSum_low _ _ _ _ hl
    · apply Classical.byContradiction
      intro hz
      change (powerSum A d s).coeff n≠0 at hz
      have hval : residual A 0 d s (n-d*s) ≠ 0 := by
        rw [← residual_at_zero,show d*s+(n-d*s)=n by omega]; exact hz
      obtain ⟨ys,he,hg,hc⟩ := allocation_of_nonzero A hp hq ch hOne hd 0 d s _ hs hval
      have ht := H.least ys he hg
      omega
  · rw [residual_at_zero,← H.len]
    exact nonzero_of_unique A hp hq ch hOne hd 0 s hs ks H.good
      (fun ys hy => H.unique ys (hy.trans H.len))

private theorem take_good (p q s : Nat) (xs : List Nat) (n : Nat) (h : admissible p q s xs) :
    admissible p q s (xs.take n) := by
  induction n generalizing xs s with
  | zero => trivial
  | succ n ih =>
    cases xs with
    | nil => trivial
    | cons k xs => exact ⟨h.1,h.2.1,ih (s+k) xs h.2.2⟩

private theorem cost_take (j : Nat) (xs : List Nat) (d : Nat) :
    offsetCost j (xs.take d)≤offsetCost j xs := by
  induction d generalizing xs j with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons k xs => exact Nat.add_le_add_left (ih (j+1) xs) _

private theorem order_unique {f : Series K} {i j : Nat} (h : HasXOrder f i) (h' : HasXOrder f j) :
    i=j := by
  by_cases hlt : i<j
  · exact False.elim (h.2 (h'.1 _ hlt))
  by_cases hlt' : j<i
  · exact False.elim (h'.2 (h.1 _ hlt'))
  omega

theorem growth_from_unique (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (H : ∀ s, 0<s → ∀ d, ∃ ks, Least p A.elems.length s d ks) :
    DegreeGrowth A hOne hd := by
  intro s hs d e hde
  obtain ⟨xs,hx⟩ := H s hs d
  obtain ⟨ys,hy⟩ := H s hs e
  have de := order_unique (degreeOrder_spec A hOne hd hs d) (order_from_least A hp hq ch hOne hd hs hx)
  have ee := order_unique (degreeOrder_spec A hOne hd hs e) (order_from_least A hp hq ch hOne hd hs hy)
  have hlen : (ys.take d).length=d := by rw [List.length_take,hy.len,Nat.min_eq_left (by omega)]
  have hmini := hx.least _ hlen (take_good _ _ _ ys d hy.good)
  rw [de,ee]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hde hs) (Nat.le_trans hmini (cost_take 0 ys d))

/-- There is always at least one feasible allocation at positive weight.
The analytic input used here is the already verified polynomial
nonvanishing of the actual fixed-degree power sums. -/
theorem has_admissible (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0) (hd : DomainLaw K) (s d : Nat) (hs : 0<s) :
    ∃ ks, ks.length=d ∧ admissible p A.elems.length s ks := by
  obtain ⟨k,hk⟩ := PowerSumDegree.powerSum_has_order A hOne hd d hs
  have hds : d*s≤k := Nat.le_of_not_gt (fun h => hk.2 (powerSum_low _ _ _ _ h))
  have hval : residual A 0 d s (k-d*s)≠0 := by
    rw [←residual_at_zero,show d*s+(k-d*s)=k by omega]; exact hk.2
  obtain ⟨ks,h₁,h₂,_⟩ := allocation_of_nonzero A hp hq ch hOne hd 0 d s _ hs hval
  exact ⟨ks,h₁,h₂⟩

end MZV.GeneralGrowth
