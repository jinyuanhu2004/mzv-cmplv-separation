import Std

namespace MZV

/-- Degrees read from the innermost prefix position outwards. A starting
bound of `r + 1` makes the innermost prefix degree strictly greater than `r`. -/
def strictDegreeChainFrom (lower : Nat) : List Nat → Prop
  | [] => True
  | d :: tail => lower ≤ d ∧ strictDegreeChainFrom (d + 1) tail

def minDegreeChain (lower : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => lower :: minDegreeChain (lower + 1) n

/-- Componentwise comparison of degree chains of the same length. -/
inductive DegreeChainLE : List Nat → List Nat → Prop where
  | nil : DegreeChainLE [] []
  | cons {x y : Nat} {xs ys : List Nat} :
      x ≤ y → DegreeChainLE xs ys → DegreeChainLE (x :: xs) (y :: ys)

theorem minDegreeChain_length (lower n : Nat) : (minDegreeChain lower n).length = n := by
  induction n generalizing lower with
  | zero => rfl
  | succ n ih => simp [minDegreeChain, ih]

theorem minDegreeChain_strict (lower n : Nat) :
    strictDegreeChainFrom lower (minDegreeChain lower n) := by
  induction n generalizing lower with
  | zero => trivial
  | succ n ih => exact ⟨Nat.le_refl lower, ih (lower + 1)⟩

private theorem strictDegreeChainFrom_mono {lower upper : Nat} {degrees : List Nat}
    (h : lower ≤ upper) (hChain : strictDegreeChainFrom upper degrees) :
    strictDegreeChainFrom lower degrees := by
  cases degrees with
  | nil => trivial
  | cons d tail => exact ⟨Nat.le_trans h hChain.1, hChain.2⟩

theorem minDegreeChain_le (lower n : Nat) (degrees : List Nat)
    (hLen : degrees.length = n) (hChain : strictDegreeChainFrom lower degrees) :
    DegreeChainLE (minDegreeChain lower n) degrees := by
  induction n generalizing lower degrees with
  | zero =>
    have hEmpty : degrees = [] := List.length_eq_zero_iff.mp hLen
    subst degrees
    exact .nil
  | succ n ih =>
    cases degrees with
    | nil => simp at hLen
    | cons d tail =>
      exact .cons hChain.1 (ih (lower + 1) tail (by simpa using hLen)
        (strictDegreeChainFrom_mono (Nat.succ_le_succ hChain.1) hChain.2))

/-- Sum of the power-sum valuations along a degree chain, with weights in the
same innermost-to-outermost order as the degrees. -/
def prefixChainValuation (v : Nat → Nat → Int) : List Nat → List Nat → Int
  | w :: weights, d :: degrees => v d w + prefixChainValuation v weights degrees
  | _, _ => 0

private theorem prefixChainValuation_compare (v : Nat → Nat → Int)
    (hIncreasing : ∀ w x y, x < y → v x w < v y w)
    {weights xs ys : List Nat} (h : DegreeChainLE xs ys) (hLen : xs.length = weights.length) :
    prefixChainValuation v weights xs ≤ prefixChainValuation v weights ys ∧
      (xs ≠ ys → prefixChainValuation v weights xs < prefixChainValuation v weights ys) := by
  induction h generalizing weights with
  | nil => exact ⟨Int.le_refl _, fun h => False.elim (h rfl)⟩
  | @cons x y xs ys hxy hTail ih =>
    cases weights with
    | nil => simp at hLen
    | cons w weights =>
      obtain ⟨hLe, hLt⟩ := ih (weights := weights) (by simpa using hLen)
      simp only [prefixChainValuation]
      by_cases hHead : x = y
      · subst y
        refine ⟨by omega, ?_⟩
        intro hNe
        have hTailNe : xs ≠ ys := fun hEq => hNe (congrArg (List.cons x) hEq)
        have hTailLt := hLt hTailNe
        omega
      · have hHeadLt := hIncreasing w x y (by omega)
        exact ⟨by omega, fun _ => by omega⟩

/-- Adding the same residual valuation to each admissible chain preserves
the strict minimum at the componentwise smallest chain. -/
theorem prefixChainValuation_min (v : Nat → Nat → Int) (residual : Int)
    (hIncreasing : ∀ w x y, x < y → v x w < v y w)
    (r : Nat) (weights degrees : List Nat)
    (hLen : degrees.length = weights.length)
    (hChain : strictDegreeChainFrom (r + 1) degrees)
    (hOther : degrees ≠ minDegreeChain (r + 1) weights.length) :
    residual + prefixChainValuation v weights (minDegreeChain (r + 1) weights.length) <
      residual + prefixChainValuation v weights degrees := by
  have hLE := minDegreeChain_le (r + 1) weights.length degrees hLen hChain
  have hLt := (prefixChainValuation_compare v hIncreasing hLE
    (minDegreeChain_length (r + 1) weights.length)).2 (Ne.symm hOther)
  omega

/-- An additive valuation threshold contains zero and is preserved by
translation by any term above the threshold. A sum with a unique term at or
below the threshold therefore lies outside it. -/
theorem unique_least_term_survives {R : Type u} [Zero R] [Add R]
    (Above : R → Prop) (hZero : Above 0)
    (hComm : ∀ x y : R, x + y = y + x)
    (hTranslate : ∀ x y : R, Above x → (Above (x + y) ↔ Above y))
    (before after : List R) (pivot : R)
    (hBefore : ∀ x ∈ before, Above x) (hAfter : ∀ x ∈ after, Above x)
    (hPivot : ¬ Above pivot) :
    ¬ Above ((before ++ pivot :: after).foldr (· + ·) 0) := by
  have hAfterSum : Above (after.foldr (· + ·) 0) := by
    induction after with
    | nil => exact hZero
    | cons a tail ih =>
      have hA := hAfter a (by simp)
      have hTail := ih (fun x hx => hAfter x (by simp [hx]))
      exact (hTranslate _ _ hA).mpr hTail
  induction before with
  | nil =>
    change ¬ Above (pivot + after.foldr (· + ·) 0)
    rw [hComm]
    exact fun h => hPivot ((hTranslate _ _ hAfterSum).mp h)
  | cons a tail ih =>
    have hA := hBefore a (by simp)
    have hTail := ih (fun x hx => hBefore x (by simp [hx]))
    exact fun h => hTail ((hTranslate _ _ hA).mp h)

/-- A finite prefix sum containing the smallest degree chain once is nonzero
when its terms have the stated power-sum and residual valuations. -/
theorem finite_prefix_sum_ne_zero {R : Type u} [Zero R] [Add R]
    (Above : R → Prop) (hZero : Above 0)
    (hComm : ∀ x y : R, x + y = y + x)
    (hTranslate : ∀ x y : R, Above x → (Above (x + y) ↔ Above y))
    (v : Nat → Nat → Int) (residual : Int)
    (hIncreasing : ∀ w x y, x < y → v x w < v y w)
    (r : Nat) (weights : List Nat) (term : List Nat → R)
    (before after : List (List Nat))
    (hCompetitor : ∀ degrees ∈ before ++ after,
      degrees.length = weights.length ∧ strictDegreeChainFrom (r + 1) degrees ∧
        degrees ≠ minDegreeChain (r + 1) weights.length)
    (hThreshold : ∀ degrees, degrees.length = weights.length →
      strictDegreeChainFrom (r + 1) degrees →
      (Above (term degrees) ↔
        residual + prefixChainValuation v weights (minDegreeChain (r + 1) weights.length) <
          residual + prefixChainValuation v weights degrees)) :
    (((before ++ minDegreeChain (r + 1) weights.length :: after).map term).foldr (· + ·) 0) ≠ 0 := by
  let least := minDegreeChain (r + 1) weights.length
  have hHigh (degrees : List Nat) (hMem : degrees ∈ before ++ after) : Above (term degrees) := by
    obtain ⟨hLen, hChain, hOther⟩ := hCompetitor degrees hMem
    exact (hThreshold degrees hLen hChain).mpr
      (prefixChainValuation_min v residual hIncreasing r weights degrees hLen hChain hOther)
  have hPivot : ¬ Above (term least) := by
    intro hAbove
    have hLen := minDegreeChain_length (r + 1) weights.length
    have hChain := minDegreeChain_strict (r + 1) weights.length
    exact (Int.lt_irrefl _) ((hThreshold least hLen hChain).mp hAbove)
  have hBefore : ∀ x ∈ before.map term, Above x := by
    intro x hx
    obtain ⟨degrees, hMem, rfl⟩ := List.mem_map.mp hx
    exact hHigh degrees (List.mem_append_left _ hMem)
  have hAfter : ∀ x ∈ after.map term, Above x := by
    intro x hx
    obtain ⟨degrees, hMem, rfl⟩ := List.mem_map.mp hx
    exact hHigh degrees (List.mem_append_right _ hMem)
  have hNotAbove := unique_least_term_survives Above hZero hComm hTranslate
    (before.map term) (after.map term) (term least) hBefore hAfter hPivot
  intro hSum
  apply hNotAbove
  have hSum' : ((before.map term ++ term least :: after.map term).foldr (· + ·) 0) = 0 := by
    simpa only [List.map_append, List.map_cons] using hSum
  rw [hSum']
  exact hZero

end MZV
