import Std

namespace MZV

/-- The terms of a finite sum, indexed from zero to n - 1. -/
def mixedDegreeSum {A : Type} (zero : A) (add : A → A → A) (n : Nat)
    (term : Nat → A) : A :=
  (List.range n).foldr (fun i sum => add (term i) sum) zero

private theorem mixedDegreeSum_bounded {A : Type} (zero : A) (add : A → A → A)
    (below : A → Nat → Prop) (n k : Nat) (term : Nat → A)
    (hzero : below zero k)
    (hadd : ∀ x y, below x k → below y k → below (add x y) k)
    (hterm : ∀ i, i < n → below (term i) k) :
    below (mixedDegreeSum zero add n term) k := by
  unfold mixedDegreeSum
  generalize hs : List.range n = indices
  have hi : ∀ i ∈ indices, below (term i) k := by
    intro i hmem
    rw [← hs] at hmem
    exact hterm i (List.mem_range.mp hmem)
  clear hs hterm
  induction indices with
  | nil => exact hzero
  | cons i indices ih =>
    exact hadd _ _ (hi i (by simp)) (ih (fun j hj => hi j (by simp [hj])))

/-- Degree induction for the reversed congruence in §3.
Interpret "below x k" as "x = 0 or degθ(x) < k".
Here c contains the coefficients of the reversal and a contains the
coefficients of its multiplier with constant coefficient one. The given
recurrence solves the coefficient equation for c j at each positive j < B.
The hypotheses express bounds for the multiplier, the constant coefficient
of the reversal, and the elementary degree rules for rational functions. -/
theorem mixed_reversed_coefficients {A : Type} (zero : A)
    (add sub mul : A → A → A) (below : A → Nat → Prop)
    (c a : Nat → A) (q B : Nat) (hq : 1 < q)
    (hzero : ∀ k, below zero k)
    (hmono : ∀ x k l, k ≤ l → below x k → below x l)
    (hadd : ∀ x y k, below x k → below y k → below (add x y) k)
    (hsub : ∀ x y k, below x k → below y k → below (sub x y) k)
    (hmul : ∀ x y k l, below x (k + 1) → below y (l + 1) →
      below (mul x y) (k + l + 1))
    (hconstant : below (c 0) 1)
    (hmultiplier : ∀ i, 0 < i → i < B → below (a i) (i + 1))
    (hrecurrence : ∀ j, 0 < j → j < B →
      c j = sub (if j % q = 0 then c (j / q) else zero)
        (mixedDegreeSum zero add j (fun i => mul (a (j - i)) (c i)))) :
    ∀ j, j < B → below (c j) (j + 1) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    by_cases h : j = 0
    · simpa [h] using hconstant
    have hjpos : 0 < j := by omega
    rw [hrecurrence j hjpos hj]
    apply hsub
    · by_cases hdiv : j % q = 0
      · rw [if_pos hdiv]
        have hlt : j / q < j := Nat.div_lt_self hjpos hq
        exact hmono _ _ _ (by omega) (ih _ hlt (by omega))
      · rw [if_neg hdiv]
        exact hzero _
    · apply mixedDegreeSum_bounded zero add below j (j + 1)
      · exact hzero _
      · exact fun x y => hadd x y _
      · intro i hi
        have hm := hmul (a (j - i)) (c i) (j - i) i
          (hmultiplier (j - i) (by omega) (by omega)) (ih i hi (by omega))
        have hindex : j - i + i + 1 = j + 1 := by omega
        simpa only [hindex] using hm

/-- The term with reversal index j > 0 has degree at most
j + q(m - j), strictly below the monic term's degree qm. -/
theorem mixed_evaluation_exponent (q m j : Nat) (hq : 1 < q)
    (hj : 0 < j) (hjm : j ≤ m) :
    j + q * (m - j) < q * m := by
  have hleft : 1 * j < q * j := Nat.mul_lt_mul_of_pos_right hq hj
  rw [Nat.one_mul] at hleft
  have hsplit : q * (m - j) + q * j = q * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjm]
  omega

/-- Noncancellation at θ^q for a monic polynomial with reversal coefficients c.
"shift n x" denotes θ^n times x. The top term has exponent qm, and the finite
sum is the contribution from reversal indices 1 through m. The additive
cancellation hypothesis expresses invariance of the degree under negation. -/
theorem mixed_evaluation_nonzero {A : Type} (zero : A)
    (add : A → A → A) (shift : Nat → A → A)
    (below : A → Nat → Prop) (c : Nat → A)
    (q m : Nat) (hq : 1 < q)
    (hzero : ∀ k, below zero k)
    (hmono : ∀ x k l, k ≤ l → below x k → below x l)
    (hadd : ∀ x y k, below x k → below y k → below (add x y) k)
    (hcancel : ∀ x y k, add x y = zero → below y k → below x k)
    (hshift : ∀ x k n, below x k → below (shift n x) (k + n))
    (htop : ¬ below (shift (q * m) (c 0)) (q * m))
    (hcoeff : ∀ j, 0 < j → j ≤ m → below (c j) (j + 1)) :
    add (shift (q * m) (c 0))
      (mixedDegreeSum zero add m (fun i => shift (q * (m - (i + 1))) (c (i + 1)))) ≠
      zero := by
  have htail := mixedDegreeSum_bounded zero add below m (q * m)
    (fun i => shift (q * (m - (i + 1))) (c (i + 1)))
    (hzero _) (fun x y => hadd x y _)
  have hterms : ∀ i, i < m →
      below (shift (q * (m - (i + 1))) (c (i + 1))) (q * m) := by
    intro i hi
    have hexp := mixed_evaluation_exponent q m (i + 1) hq (by omega) (by omega)
    exact hmono _ _ _ (by omega) (hshift _ _ _ (hcoeff _ (by omega) (by omega)))
  intro heq
  exact htop (hcancel _ _ _ heq (htail hterms))

end MZV

