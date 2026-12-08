import WordCuts

namespace MZV.CoactionSupport

open WordCuts

/-- The deconcatenation of `v ++ w` starting at the cut immediately after `v`.
This includes its two endpoints when `w` is nonempty. -/
def deconcat {X : Type u} [Add X] (tensor : Word → Word → X) (v : Word) : Word → X
  | [] => tensor v []
  | a :: w => tensor v (a::w) + deconcat tensor (v++[a]) w

/-- Algebraic data used to observe a single weight component. A pure tensor
has the weight of its prefix and vanishes precisely for a hidden suffix. -/
structure Grading (X : Type u) [Zero X] [Add X] (hidden : Word → Prop) where
  tensor : Word → Word → X
  proj : Nat → X → X
  proj_add : ∀ k x y, proj k (x+y) = proj k x + proj k y
  own : ∀ v t, proj v.sum (tensor v t) = tensor v t
  other : ∀ k v t, k ≠ v.sum → proj k (tensor v t) = 0
  tensor_zero : ∀ v t, tensor v t = 0 ↔ hidden t
  zero_add : ∀ x : X, 0+x=x
  add_zero : ∀ x : X, x+0=x

variable {X : Type u} [Zero X] [Add X] {hidden : Word → Prop}

private theorem sum_snoc (v : Word) (a : Nat) : (v++[a]).sum = v.sum+a := by
  induction v with
  | nil => simp
  | cons b v ih => simp [ih,Nat.add_assoc]

theorem below (G : Grading X hidden) (v w : Word) (k : Nat) (hk : k < v.sum) :
    G.proj k (deconcat G.tensor v w) = 0 := by
  induction w generalizing v with
  | nil => exact G.other k v [] (by omega)
  | cons a w ih =>
    rw [deconcat,G.proj_add,G.other k v (a::w) (by omega),G.zero_add]
    exact ih _ (by rw [sum_snoc]; omega)

/-- Projection of the entire finite cut sum detects the unique cut at that
weight. Positivity prevents different prefix lengths from sharing a weight. -/
theorem projected_support (G : Grading X hidden) (v w : Word) (pos : Positive w) (k : Nat) :
    G.proj (v.sum+k) (deconcat G.tensor v w) ≠ 0 ↔ visible hidden w k := by
  induction w generalizing v k with
  | nil =>
    by_cases hz : k=0
    · subst k
      simp [deconcat,visible,atWeight,G.own,G.tensor_zero]
    · rw [deconcat,G.other (v.sum+k) v [] (by omega)]
      simp [visible,atWeight,hz]
  | cons a w ih =>
    have ha := pos a (List.mem_cons_self ..)
    have pw : Positive w := fun b hb => pos b (List.mem_cons_of_mem a hb)
    have hs : (v++[a]).sum=v.sum+a := sum_snoc v a
    rw [deconcat,G.proj_add]
    by_cases hz : k=0
    · subst k
      rw [Nat.add_zero,G.own,below G (v++[a]) w v.sum (by omega),G.add_zero]
      simp [visible,at_zero,G.tensor_zero]
    · rw [G.other (v.sum+k) v (a::w) (by omega),G.zero_add]
      by_cases hk : a≤k
      · rw [show v.sum+k=(v++[a]).sum+(k-a) by omega, ih _ pw]
        simp [visible,atWeight,hz,hk]
      · rw [below G (v++[a]) w (v.sum+k) (by omega)]
        simp [visible,atWeight,hz,hk]

/-- The projected supports of proportional evaluated words coincide. The
coaction on their evaluations is the finite deconcatenation sum, the
nonzero scalar commutes with projections, and its action reflects zero. -/
theorem visible_iff_of_proportional (G : Grading X hidden) {V : Type v}
    (eval : Word → V) (coact : V → X) (scaleV : V → V) (scaleX : X → X)
    (linear : ∀ x, coact (scaleV x) = scaleX (coact x))
    (graded : ∀ k x, G.proj k (scaleX x) = scaleX (G.proj k x))
    (regular : ∀ x, scaleX x = 0 ↔ x = 0)
    (expand : ∀ w, Positive w → coact (eval w) = deconcat G.tensor [] w)
    {I J : Word} (pi : Positive I) (pj : Positive J)
    (relation : eval I = scaleV (eval J)) (k : Nat) :
    visible hidden I k ↔ visible hidden J k := by
  have e : deconcat G.tensor [] I = scaleX (deconcat G.tensor [] J) := by
    rw [←expand I pi, ←expand J pj, relation, linear]
  have hi := projected_support G [] I pi k
  have hj := projected_support G [] J pj k
  simp only [List.sum_nil,Nat.zero_add] at hi hj
  rw [←hi,←hj,e,graded]
  exact not_congr (regular _)

private theorem terminal_cut (w : Word) (pos : Positive w) : atWeight w w.sum = some [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := pos a (List.mem_cons_self ..)
    have pw : Positive w := fun b hb => pos b (List.mem_cons_of_mem a hb)
    rw [List.sum_cons, atWeight, if_neg (by omega), if_pos (by omega)]
    rw [show a+w.sum-a=w.sum by omega]
    exact ih pw

private theorem past_end (w : Word) (k : Nat) (h : w.sum < k) : atWeight w k = none := by
  induction w generalizing k with
  | nil => simp only [List.sum_nil] at h; simp [atWeight,Nat.ne_of_gt h]
  | cons a w ih =>
    simp only [List.sum_cons] at h
    rw [atWeight, if_neg (by omega), if_pos (by omega)]
    exact ih _ (by omega)

/-- The rightmost visible component is the total weight, since the suffix at
the terminal cut is empty. Thus the weight grading follows from support. -/
theorem weight_eq_of_visible {hidden : Word → Prop} (unit : ¬hidden [])
    {I J : Word} (pi : Positive I) (pj : Positive J)
    (support : ∀ k, visible hidden I k ↔ visible hidden J k) : I.sum=J.sum := by
  have bound {A B : Word} (pa : Positive A)
      (incl : ∀ k, visible hidden A k → visible hidden B k) : A.sum ≤ B.sum := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,h,_⟩ := incl A.sum ⟨[], terminal_cut A pa, unit⟩
    rw [past_end B _ (by omega)] at h
    contradiction
  exact Nat.le_antisymm (bound pi (fun k => (support k).mp))
    (bound pj (fun k => (support k).mpr))

/-- Use the algebraic coaction expansion in the first-unequal-cut induction.
The scalar type may be the group of units of the coefficient field.
Only a left inverse on values is needed for reversing a proportionality. -/
theorem separation_from_coaction (G : Grading X hidden) {V : Type v} {S : Type s}
    (eval : Word → V) (coact : V → X) (scaleV : S → V → V) (scaleX : S → X → X)
    (inv : S → S) (undo : ∀ c x, scaleV (inv c) (scaleV c x) = x)
    (linear : ∀ c x, coact (scaleV c x) = scaleX c (coact x))
    (graded : ∀ c k x, G.proj k (scaleX c x) = scaleX c (G.proj k x))
    (regular : ∀ c x, scaleX c x = 0 ↔ x = 0)
    (expand : ∀ w, Positive w → coact (eval w) = deconcat G.tensor [] w)
    (unit : ¬ hidden [])
    (suffix : ∀ {w v t}, hidden w → w=v++t → t≠[] → hidden t)
    (residual : ∀ u a b E F, Positive u → 0<a → a<b → Positive E → Positive F →
      (a::E).sum=(b::F).sum → E≠[] → hidden E → (F≠[] → hidden F) →
      ∀ c, eval (u++a::E) ≠ scaleV c (eval (u++b::F)))
    {I J : Word} (pi : Positive I) (pj : Positive J) (c : S)
    (r : eval I = scaleV c (eval J)) : I=J := by
  let R (A B : Word) := Positive A ∧ Positive B ∧ ∃ t, eval A = scaleV t (eval B)
  have sameSupport {A B : Word} (pa : Positive A) (pb : Positive B) (t : S)
      (ht : eval A = scaleV t (eval B)) := visible_iff_of_proportional G eval coact
    (scaleV t) (scaleX t) (linear t) (graded t) (regular t) expand pa pb ht
  apply WordCuts.separation_from_cuts (R:=R) (hidden:=hidden) _ _ _ suffix _ pi pj
    ⟨pi,pj,c,r⟩
  · rintro A B ⟨pa,pb,t,ht⟩
    exact ⟨pb,pa,inv t, by rw [ht,undo]⟩
  · rintro A B ⟨pa,pb,t,ht⟩
    exact weight_eq_of_visible unit pa pb (sameSupport pa pb t ht)
  · rintro A B ⟨pa,pb,t,ht⟩
    exact sameSupport pa pb t ht
  · rintro u a b E F pu ha hab pe pf hw he hiddenE hiddenF ⟨_,_,t,ht⟩
    exact residual u a b E F pu ha hab pe pf hw he hiddenE hiddenF t ht

end MZV.CoactionSupport
