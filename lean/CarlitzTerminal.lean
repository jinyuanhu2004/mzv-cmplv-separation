import SameIndex

namespace MZV.Carlitz

open CutoffRing Thakur

variable {K : Type u} [CutoffRing K]

/-- Order along the least strict chain with all degrees shifted by s. -/
def stairOrder (q s : Nat) (u : List Nat) : Nat :=
  minChainOrder (fun a d => ellDegree q (d+s) * a) u

private theorem stair_snoc (q s : Nat) (u : List Nat) (a : Nat) :
    stairOrder q s (u ++ [a]) = stairOrder q (s+1) u + ellDegree q s * a := by
  induction u with
  | nil => simp [stairOrder, minChainOrder]
  | cons b u ih =>
    change ellDegree q ((u ++ [a]).length+s)*b + stairOrder q s (u++[a]) =
      (ellDegree q (u.length+(s+1))*b + stairOrder q (s+1) u) + _
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, ih]
    rw [show u.length+1+s = u.length+(s+1) by omega, Nat.add_assoc]

private theorem stair_mono (hq : 0 < q) (s : Nat) (u : List Nat) :
    stairOrder q s u ≤ stairOrder q (s+1) u := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons a u ih =>
    apply Nat.add_le_add _ ih
    exact Nat.mul_le_mul_right a (Nat.le_of_lt (ellDegree_lt hq (by omega)))

private theorem shifted_order (hq : 0 < q) (hOne : (1 : K) ≠ 0)
    (hd : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (s D : Nat) (w : List Nat) (hp : ∀ a ∈ w, 0 < a) (hw : w.length ≤ D) :
    HasXOrder (cutoff (fun d => degreeFactor (K := K) q (d+s)) D w) (stairOrder q s w) := by
  exact (cutoff_sequence_profile_with (fun d => degreeFactor q (d+s)) (fun a d => ellDegree q (d+s)*a) hOne hd w (fun a _ d => degreeFactor_order hOne hd _ _ _)
    (fun a ha b d hbd => Nat.mul_lt_mul_of_pos_right (ellDegree_lt hq (by omega)) (hp a ha))).after D hw

private theorem snoc_pos {u : List Nat} (hp : ∀ t ∈ u, 0 < t) {a : Nat} (ha : 0 < a) :
    ∀ t ∈ u ++ [a], 0 < t := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hp t h
  · simpa only [List.mem_singleton.mp h] using ha

private theorem snoc_stable (hq : 0 < q) (hOne : (1 : K) ≠ 0)
    (hd : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (u : List Nat) (hp : ∀ t ∈ u, 0 < t) {a n D : Nat} (ha : 0 < a) (hn : n < D+1) :
    (li (K := K) q (u++[a])).coeff n =
      (cutoff (fun d => degreeFactor q (d+1)) D u).coeff n +
      (cutoff (fun d => degreeFactor q (d+1)) D (u++[a])).coeff n := by
  have heq : (cutoff (degreeFactor q) (D+1) (u++[a])).coeff n = (li (K := K) q (u++[a])).coeff n := by
    cases u with
    | nil => exact li_coefficient_stable hq hOne hd [] ha hn
    | cons b u => exact li_coefficient_stable hq hOne hd (u++[a]) (hp b (by simp)) hn
  rw [← heq, cutoff_split_last_zero _ a (degreeFactor_zero q a) D u]
  rfl

theorem eq_one_of_fixed {c x : K} (hd : ∀ a b : K, a ≠ 0 → b ≠ 0 → a*b ≠ 0)
    (hx : x ≠ 0) (he : x = c*x) : c = 1 := by
  have sub_add (a b : K) : a-b+b = a := by
    rw [sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg, add_zero]
  have cancel {a b z : K} (h : a+z=b+z) : a=b := by
    simpa only [add_assoc, add_neg, add_zero] using congrArg (fun t : K => t + -z) h
  have hzero : (c-1)*x = 0 := by
    apply cancel (z := (1:K)*x)
    rw [← add_mul, sub_add, zero_add, mul_comm (1:K), mul_one, ← he]
  by_cases hc : c-1 = 0
  · simpa only [hc, zero_add] using (sub_add c 1).symm
  · exact False.elim (hd _ _ hc hx hzero)

/-- Proportional strict unit values with a common prefix have equal terminal
letters and scalar one. The common prefix has arbitrary length. -/
theorem snoc_separation {q : Nat} (hq : 0 < q) (hOne : (1 : K) ≠ 0)
    (hd : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (u : List Nat) (hp : ∀ t ∈ u, 0 < t) {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    {c : K} (h : li q (u++[a]) = scale c (li q (u++[b]))) : a=b ∧ c=1 := by
  let i := stairOrder q 1 u
  let j (t : Nat) := stairOrder q 1 (u++[t])
  let D := max (u.length+1) (max i (max (j a) (j b)))
  let F (w : List Nat) := cutoff (fun d => degreeFactor (K := K) q (d+1)) D w
  have hD : u.length+1 ≤ D := Nat.le_max_left .. 
  have hi : i ≤ D := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hj : max (j a) (j b) ≤ D := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have hu : HasXOrder (F u) i := shifted_order hq hOne hd 1 D u hp (by omega)
  have ht (t : Nat) (ht : 0 < t) : HasXOrder (F (u++[t])) (j t) :=
    shifted_order hq hOne hd 1 D _ (snoc_pos hp ht) (by simpa using hD)
  have jval (t : Nat) : j t = stairOrder q 2 u + q*t := by
    simp [j, stair_snoc, ellDegree]
  have gap (t : Nat) (ht : 0 < t) : i < j t := by
    have hm : stairOrder q 1 u ≤ stairOrder q 2 u := stair_mono hq 1 u
    have hqt := Nat.mul_pos hq ht
    rw [jval]
    dsimp only [i]
    omega
  have rel (n : Nat) (hn : n ≤ D) :
      (F u).coeff n + (F (u++[a])).coeff n =
      c*((F u).coeff n + (F (u++[b])).coeff n) := by
    have hr := congrArg (fun t : Series K => t.coeff n) h
    change (li q (u++[a])).coeff n = c*(li q (u++[b])).coeff n at hr
    rw [snoc_stable hq hOne hd u hp ha (by omega : n < D+1),
      snoc_stable hq hOne hd u hp hb (by omega : n < D+1)] at hr
    exact hr
  have hc : c=1 := by
    apply eq_one_of_fixed hd hu.2
    simpa only [(ht a ha).1 i (gap a ha), (ht b hb).1 i (gap b hb), add_zero] using rel i hi
  have eqCoeff (n : Nat) (hn : n ≤ D) : (F (u++[a])).coeff n = (F (u++[b])).coeff n := by
    have hr := rel n hn
    rw [hc, mul_comm (1:K), mul_one] at hr
    have hc' := congrArg (fun t : K => -(F u).coeff n + t) hr
    simpa only [← add_assoc, add_comm (-(F u).coeff n) ((F u).coeff n), add_neg, zero_add] using hc'
  have ja : j a ≤ D := Nat.le_trans (Nat.le_max_left ..) hj
  have jb : j b ≤ D := Nat.le_trans (Nat.le_max_right ..) hj
  have he : j a = j b := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro hl
      exact (ht b hb).2 ((eqCoeff (j b) jb).symm.trans ((ht a ha).1 _ hl))
    · apply Nat.le_of_not_gt
      intro hl
      exact (ht a ha).2 ((eqCoeff (j a) ja).trans ((ht b hb).1 _ hl))
  rw [jval, jval] at he
  exact ⟨Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he), hc⟩


theorem order_eq_of_scaled {f g : Series K} {c : K} {i j : Nat}
    (hd : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (hc : c ≠ 0)
    (hi : HasXOrder f i) (hj : HasXOrder g j) (h : f = scale c g) : i=j := by
  have coeff (n : Nat) : f.coeff n = c*g.coeff n := congrArg (fun t : Series K => t.coeff n) h
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hl
    exact hd _ _ hc hj.2 ((coeff j).symm.trans (hi.1 _ hl))
  · apply Nat.le_of_not_gt
    intro hl
    apply hi.2
    rw [coeff i, hj.1 _ hl, mul_zero]

private theorem pair_order (q a b : Nat) :
    minChainOrder (fun s d => ellDegree q d*s) [a,b] = q*a := by
  simp [minChainOrder,ellDegree]

/-- Complete constant-scalar separation of two depth-two Carlitz values. -/
theorem double_separation {q : Nat} (hq : 0<q) (hOne : (1:K) ≠ 0)
    (hd : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    {a b A B : Nat} (ha : 0<a) (hb : 0<b) (hA : 0<A) (hB : 0<B)
    {c : K} (hc : c≠0) (h : li q [a,b] = scale c (li q [A,B])) :
    a=A ∧ b=B ∧ c=1 := by
  have pos2 {x y : Nat} (hx : 0<x) (hy : 0<y) (t : Nat) (ht : t∈[x,y]) : 0<t := by
    simp at ht; rcases ht with rfl|rfl <;> assumption
  have he := order_eq_of_scaled hd hc (li_hasXOrder hq hOne hd _ (pos2 ha hb))
    (li_hasXOrder hq hOne hd _ (pos2 hA hB)) h
  rw [pair_order, pair_order] at he
  have hh := Nat.eq_of_mul_eq_mul_left hq he
  subst A
  exact ⟨rfl, snoc_separation hq hOne hd [a] (by simpa using ha) hb hB h⟩

/-- Complete constant-scalar separation for two singleton Carlitz values. -/
theorem singleton_separation {q : Nat} (hq : 0<q) (hOne : (1:K) ≠ 0)
    (hd : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    {a b : Nat} (ha : 0<a) (hb : 0<b) {c : K}
    (h : li q [a] = scale c (li q [b])) : a=b ∧ c=1 :=
  snoc_separation hq hOne hd [] (by simp) ha hb h

end MZV.Carlitz
