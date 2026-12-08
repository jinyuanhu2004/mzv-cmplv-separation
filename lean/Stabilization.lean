import Cutoffs

namespace MZV

section Coefficients

variable {R : Type u} {C : Type v}
variable [Zero R] [OfNat R 1] [Add R] [Mul R]

/-- An increment whose coefficient vanishes leaves that coefficient unchanged. -/
theorem cutoff_coefficient_step [Zero C] [Add C]
    (coeff : Nat → R → C) (S : Nat → Nat → R) (n d a : Nat) (tail : List Nat)
    (hAdd : ∀ x y, coeff n (x + y) = coeff n x + coeff n y)
    (hZero : ∀ x : C, x + 0 = x)
    (hInvisible : coeff n (S d a * cutoff S d tail) = 0) :
    coeff n (cutoff S (d + 1) (a :: tail)) = coeff n (cutoff S d (a :: tail)) := by
  rw [cutoff_succ_cons, hAdd, hInvisible, hZero]

/-- If all increments after degree `n` preserve its coefficient, any two
cutoffs above that degree give the same coefficient. -/
theorem cutoff_coefficient_stable (coeff : Nat → R → C) (S : Nat → Nat → R)
    (word : List Nat) {n M N : Nat} (hBound : n < M) (hOrder : M ≤ N)
    (hStep : ∀ d, n < d → coeff n (cutoff S (d + 1) word) = coeff n (cutoff S d word)) :
    coeff n (cutoff S N word) = coeff n (cutoff S M word) := by
  induction N with
  | zero => omega
  | succ d ih =>
    by_cases h : M = d + 1
    · subst M
      rfl
    · have hMd : M ≤ d := by omega
      exact (hStep d (by omega)).trans (ih hMd)

/-- The coefficient function read from the first cutoff above each degree. -/
def cutoffLimitCoefficients (coeff : Nat → R → C) (S : Nat → Nat → R)
    (word : List Nat) (n : Nat) : C :=
  coeff n (cutoff S (n + 1) word)

/-- Equal sufficiently large cutoffs give equal limiting coefficient functions
when both sequences stabilize in each degree. -/
theorem cutoffLimitCoefficients_eq (coeff : Nat → R → C) (S : Nat → Nat → R)
    (left right : List Nat) (bound : Nat)
    (hLeft : ∀ n d, n < d →
      coeff n (cutoff S (d + 1) left) = coeff n (cutoff S d left))
    (hRight : ∀ n d, n < d →
      coeff n (cutoff S (d + 1) right) = coeff n (cutoff S d right))
    (hEq : ∀ N, bound ≤ N → cutoff S N left = cutoff S N right) :
    cutoffLimitCoefficients coeff S left = cutoffLimitCoefficients coeff S right := by
  funext n
  let N := max bound (n + 1)
  have hOrder : n + 1 ≤ N := Nat.le_max_right bound (n + 1)
  have hBound : n < n + 1 := Nat.lt_succ_self n
  calc
    coeff n (cutoff S (n + 1) left) = coeff n (cutoff S N left) :=
      (cutoff_coefficient_stable coeff S left hBound hOrder (hLeft n)).symm
    _ = coeff n (cutoff S N right) :=
      congrArg (coeff n) (hEq N (Nat.le_max_left bound (n + 1)))
    _ = coeff n (cutoff S (n + 1) right) :=
      cutoff_coefficient_stable coeff S right hBound hOrder (hRight n)

end Coefficients

end MZV
