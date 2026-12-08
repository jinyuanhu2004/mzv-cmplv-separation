import SheatsGrowth

/-! The finite Carlitz–Sheats minimum for q=p. Every positive q-even part
contains at least p−1 digit units. The last r parts therefore have sum at
least the sum of the smallest r(p−1) available units. These simultaneous
bounds determine all entries of the unique optimal vector. -/
namespace MZV.PrimeGrowth

open Packets PacketCoefficients GeneralGrowth Thakur Joint

private theorem raw_erase (p : Nat) (ys : List Nat) (w : Nat) (hw : w∈ys) :
    p^w+raw p (ys.erase w)=raw p ys := by
  induction ys with
  | nil => simp at hw
  | cons a ys ih =>
    by_cases e : a=w
    · subst a; simp [raw,total]
    · rw [List.erase_cons_tail (by simpa using e)]
      have h := ih ((List.mem_cons.mp hw).resolve_left (Ne.symm e))
      change p^w+(p^a+raw p (ys.erase w))=p^a+raw p ys
      omega

theorem sorted_prefix_min (p : Nat) (hp : 1<p) (ws ys : List Nat)
    (sort : ws.Pairwise (·≤·)) (sub : ∀ i, ys.count i≤ws.count i) :
    ys.length≤ws.length ∧ ∀ n, n≤ys.length → raw p (ws.take n)≤raw p ys := by
  induction ws generalizing ys with
  | nil =>
    have e : ys=[] := by
      cases ys with
      | nil => rfl
      | cons y ys => have h := sub y; simp [List.count_cons] at h
    subst ys
    exact ⟨by simp,by simp [raw,total]⟩
  | cons w ws ih =>
    obtain ⟨hw,hd⟩ := List.pairwise_cons.mp sort
    cases ys with
    | nil =>
      refine ⟨by simp,?_⟩
      intro n hn
      have he : n=0 := by simpa using hn
      subst n
      exact Nat.le_refl _
    | cons y ys =>
      let source := y::ys
      have next (takew : w∈source) :
          ∀ i, (source.erase w).count i≤ws.count i := by
        intro i
        have h := sub i
        change source.count i ≤ (w::ws).count i at h
        by_cases e : i=w
        · subst i; rw [List.count_erase_self]; simp [List.count_cons] at h; omega
        · rw [List.count_erase_of_ne e]; simpa [List.count_cons,e,Ne.symm e] using h
      by_cases e : w∈source
      · obtain ⟨hl,hm⟩ := ih (source.erase w) hd (next e)
        have he := List.length_erase_of_mem e
        have hs := raw_erase p source w e
        change (source.erase w).length=source.length-1 at he
        have he' : (source.erase w).length=ys.length := by
          calc _ = source.length-1 := he
            _ = _ := by simp [source]
        refine ⟨by simp [hl,he'] at *; omega,?_⟩
        intro n hn
        cases n with
        | zero => exact Nat.zero_le _
        | succ n =>
          have h := hm n (by rw [he']; simpa using hn)
          change p^w+raw p (ws.take n)≤raw p source
          omega
      · have ne : y≠w := fun eq => e (by simp [source,eq])
        have hm : y∈ws := by
          have h := sub y
          apply List.count_pos_iff.mp
          simp [List.count_cons,ne,Ne.symm ne] at h
          omega
        have hc (i : Nat) : ys.count i≤ws.count i := by
          by_cases hi : i=w
          · subst i
            have h : ys.count w=0 := List.count_eq_zero.mpr (fun hh => e (List.mem_cons_of_mem y hh))
            omega
          · have h := sub i
            simp [List.count_cons,Ne.symm hi] at h
            omega
        obtain ⟨hl,hn⟩ := ih ys hd hc
        refine ⟨by simp;omega,?_⟩
        intro n he
        cases n with
        | zero => exact Nat.zero_le _
        | succ n =>
          have hv := hn n (by simp at he;omega)
          exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (hw y hm)) hv

private theorem raw_congr_length {p : Nat} (hp : 1<p) (xs : List Nat) :
    (p-1)∣raw p xs ↔ (p-1)∣xs.length := by
  have powrep (i : Nat) : ∃ t, p^i=1+(p-1)*t := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨t,e⟩ := ih
      refine ⟨p*t+1,?_⟩
      rw [Nat.pow_succ',e,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one,Nat.mul_left_comm]
      omega
  have rep : ∃ t, raw p xs=xs.length+(p-1)*t := by
    induction xs with
    | nil => exact ⟨0,by simp [raw,total]⟩
    | cons i xs ih =>
      obtain ⟨t,e⟩ := ih
      obtain ⟨v,f⟩ := powrep i
      refine ⟨t+v,?_⟩
      change p^i+raw p xs= xs.length+1+(p-1)*(t+v)
      rw [e,f,Nat.mul_add]; omega
  obtain ⟨t,e⟩ := rep
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,e,Nat.add_mul_mod_self_left]

theorem all_coins {p : Nat} (hp : 1<p) (ks : List Nat) (pos : parts p ks) :
    ∃ ys, raw p ys=ks.sum ∧ ks.length*(p-1)≤ys.length ∧ ∀ i,ys.count i=digitLoad p i ks := by
  induction ks with
  | nil => exact ⟨[],rfl,by simp,by simp [digitLoad]⟩
  | cons k ks ih =>
    obtain ⟨xs,hx,hcount⟩ := digit_list hp k
    have hpart := pos k (by simp)
    have hlen : 0<xs.length := by
      apply List.length_pos_iff.mpr
      intro z; rw [z] at hx
      exact Nat.ne_of_gt hpart.1 hx.symm
    have hdiv : p-1∣xs.length := (raw_congr_length hp xs).mp (hx ▸ hpart.2)
    obtain ⟨ys,hy,hl,hc⟩ := ih (fun b hb => pos b (by simp [hb]))
    refine ⟨xs++ys,by rw [raw_join,hx,hy,List.sum_cons],?_,?_⟩
    · have lb := Nat.le_of_dvd hlen hdiv
      rw [List.length_cons,Nat.succ_mul,List.length_append]; omega
    · intro i; rw [List.count_append,hcount,hc,digitLoad]

/-- Allocate the next block of p−1 smallest available digits to the new
first entry. Higher positions retain all smaller blocks. -/
def blocks (p : Nat) (ws : List Nat) : Nat → List Nat
  | 0 => []
  | d+1 => raw p ((ws.drop (d*(p-1))).take (p-1)) :: blocks p ws d

theorem blocks_len (p : Nat) (ws : List Nat) (d : Nat) : (blocks p ws d).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [blocks,ih]

theorem blocks_sum (p : Nat) (ws : List Nat) (d : Nat) :
    (blocks p ws d).sum=raw p (ws.take (d*(p-1))) := by
  induction d with
  | zero => simp [blocks,raw,total]
  | succ d ih =>
    rw [Nat.succ_mul,List.take_add,raw_join,blocks,List.sum_cons,ih,Nat.add_comm]

private theorem counts_take (ws : List Nat) (n i : Nat) : (ws.take n).count i ≤ ws.count i := by
  have e := congrArg (List.count i) (List.take_append_drop n ws)
  rw [List.count_append] at e; omega

private theorem counts_drop (ws : List Nat) (n i : Nat) : (ws.drop n).count i ≤ ws.count i := by
  have e := congrArg (List.count i) (List.take_append_drop n ws)
  rw [List.count_append] at e; omega

theorem blocks_valid {p N : Nat} (hp : 1<p) (ws : List Nat)
    (hd : ∀ i,ws.count i=digit p N i) (d : Nat) (hl : d*(p-1) ≤ ws.length) :
    parts p (blocks p ws d) ∧ ∀ i,digitLoad p i (blocks p ws d)=(ws.take (d*(p-1))).count i := by
  induction d with
  | zero => exact ⟨by simp [parts,blocks],by simp [blocks,digitLoad]⟩
  | succ d ih =>
    rw [Nat.succ_mul] at hl
    obtain ⟨hv,hc⟩ := ih (by omega)
    let seg := (ws.drop (d*(p-1))).take (p-1)
    have sl : seg.length=p-1 := by
      dsimp [seg]; rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
    have hpos : 0<raw p seg := by
      cases h : seg with
      | nil => rw [h] at sl; simp at sl; omega
      | cons k ks => exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.le_add_right ..)
    have hdiv : p-1∣raw p seg := (raw_congr_length hp seg).mpr (by rw [sl]; exact Nat.dvd_refl _)
    have hf : fits p 1 seg := by
      intro i
      have le := Nat.le_trans (counts_take (ws.drop (d*(p-1))) (p-1) i) (counts_drop ws (d*(p-1)) i)
      rw [hd] at le
      have hlt : digit p N i < p := Nat.mod_lt _ (by omega)
      change digit p 0 i + seg.count i < p
      simpa [digit,seg] using (by omega : ((ws.drop (d*(p-1))).take (p-1)).count i<p)
    have hr (i : Nat) : digit p (raw p seg) i=seg.count i := by simpa [digit] using raw_digits hp 1 seg hf i
    constructor
    · intro k h
      change k∈raw p seg::blocks p ws d at h
      exact (List.mem_cons.mp h).elim (fun e => e ▸ ⟨hpos,hdiv⟩) (hv k)
    · intro i
      change digit p (raw p seg) i + digitLoad p i (blocks p ws d) = _
      rw [hr,hc,Nat.succ_mul,List.take_add,List.count_append,Nat.add_comm]

theorem full_bound {p N : Nat} (hp : 1<p) (ws : List Nat) (sort : ws.Pairwise (·≤·))
    (hd : ∀ i,ws.count i=digit p N i) (ys : List Nat) (fy : FiniteFeasible p p N ys) :
    ys.length*(p-1)≤ws.length ∧ raw p (ws.take (ys.length*(p-1))) ≤ ys.sum := by
  obtain ⟨zs,hz,hl,hc⟩ := all_coins hp ys fy.1
  have hsub : ∀ i,zs.count i≤ws.count i := fun i => by rw [hc,hd];exact fy.2 i
  obtain ⟨hn,hm⟩ := sorted_prefix_min p hp ws zs sort hsub
  exact ⟨Nat.le_trans hl hn,hz ▸ hm _ hl⟩

private theorem cost_shift (j : Nat) (ks : List Nat) :
    offsetCost (j+1) ks = ks.sum+offsetCost j ks := by
  induction ks generalizing j with
  | nil => rfl
  | cons k ks ih =>
    change ((j+1)+1)*k+offsetCost ((j+1)+1) ks=(k+ks.sum)+((j+1)*k+offsetCost (j+1) ks)
    rw [Nat.succ_mul,ih]
    omega

theorem cost_cons (k : Nat) (ks : List Nat) :
    offsetCost 0 (k::ks)=(k::ks).sum+offsetCost 0 ks := by
  change 1*k+offsetCost 1 ks=(k+ks.sum)+offsetCost 0 ks
  rw [Nat.one_mul,cost_shift 0]; omega

theorem blocks_optimal {p N : Nat} (hp : 1<p) (ws : List Nat) (sort : ws.Pairwise (·≤·))
    (hd : ∀ i,ws.count i=digit p N i) (ys : List Nat) (fy : FiniteFeasible p p N ys) :
    offsetCost 0 (blocks p ws ys.length) ≤ offsetCost 0 ys ∧
    (offsetCost 0 ys=offsetCost 0 (blocks p ws ys.length) → ys=blocks p ws ys.length) := by
  induction ys with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons y ys ih =>
    have ft : FiniteFeasible p p N ys := ⟨fun k hk => fy.1 k (by simp [hk]),fun i => by
      have h := fy.2 i; change digit p y i+digitLoad p i ys≤_ at h; omega⟩
    obtain ⟨hcost,uniq⟩ := ih ft
    let d := ys.length
    let top := raw p ((ws.drop (d*(p-1))).take (p-1))
    let rest := blocks p ws d
    have hsum : (top::rest).sum≤(y::ys).sum := by
      change (blocks p ws (y::ys).length).sum≤_
      rw [blocks_sum]
      exact (full_bound hp ws sort hd (y::ys) fy).2
    change offsetCost 0 (top::rest) ≤ offsetCost 0 (y::ys) ∧
      (offsetCost 0 (y::ys)=offsetCost 0 (top::rest) → y::ys=top::rest)
    change offsetCost 0 rest≤offsetCost 0 ys at hcost
    change (offsetCost 0 ys=offsetCost 0 rest → ys=rest) at uniq
    rw [cost_cons,cost_cons]
    refine ⟨by omega,?_⟩
    intro e
    have ht : ys=rest := uniq (by omega)
    have hh : (top::rest).sum=(y::ys).sum := by omega
    rw [List.sum_cons,List.sum_cons,ht] at hh
    have hy : y=top := by omega
    rw [hy,ht]

/-- The prime-field finite minimum principle, proved from the sorted
base-p digits and elementary arithmetic. -/
theorem finite_minimum {p : Nat} (hp : 1<p) : FiniteUniqueMinimum p p := by
  intro N d nonempty
  obtain ⟨xs,_,hc⟩ := digit_list hp N
  let ws := xs.mergeSort (fun x y => decide (x≤y))
  have sorted : ws.Pairwise (·≤·) := by
    simpa [ws] using (List.sorted_mergeSort (le := fun x y : Nat => decide (x≤y))
      (fun a b c => by simp only [decide_eq_true_eq]; exact Nat.le_trans)
      (fun a b => by simp; omega) xs)
  have hd (i : Nat) : ws.count i=digit p N i := ((List.mergeSort_perm xs _).count_eq i).trans (hc i)
  obtain ⟨ys,hl,hy⟩ := nonempty
  have size : d*(p-1)≤ws.length := hl ▸ (full_bound hp ws sorted hd ys hy).1
  obtain ⟨pos,cnt⟩ := blocks_valid hp ws hd d size
  refine ⟨blocks p ws d,blocks_len ..,⟨pos,?_⟩,?_⟩
  · intro i; rw [cnt,←hd]; exact counts_take .. 
  · intro zs hzs hz
    simpa only [hzs] using blocks_optimal hp ws sorted hd zs hz

/-- Unconditional strict growth for the genuine power sums over any prime
field, specified by its alphabet of p elements and the domain laws. -/
theorem degree_growth_prime {K : Type u} [CutoffRing K] (A : Alphabet K) {p : Nat}
    (hp : MZV.FieldMoments.PrimeBase p) (size : A.elems.length=p)
    (hOne : (1:K)≠0) (hd : DomainLaw K) : DegreeGrowth A hOne hd :=
  degree_growth_of_carlitz_sheats A (f := 1) hp (by simpa using size)
    (by rw [size]; exact hp.1) hOne hd (by rw [size]; exact finite_minimum hp.1)

end MZV.PrimeGrowth
