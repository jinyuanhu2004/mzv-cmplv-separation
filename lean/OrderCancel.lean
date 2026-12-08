import OrderProduct
import SeriesRing

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

theorem exists_hasXOrder {f : Series K} (hne : f ≠ 0) : ∃ i, HasXOrder f i := by
  classical
  have hcoeff : ∃ n, f.coeff n ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hne
    apply Series.ext
    funext n
    exact Classical.byContradiction (fun hn => h ⟨n, hn⟩)
  obtain ⟨n, hn⟩ := hcoeff
  revert hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hm : ∃ m, m < n ∧ f.coeff m ≠ 0
    · obtain ⟨m, hmn, hm⟩ := hm
      exact ih m hmn hm
    · exact ⟨n, fun m hmn => Classical.byContradiction (fun hz => hm ⟨m, hmn, hz⟩), hn⟩

private theorem hasXOrder_unique {f : Series K} {i j : Nat}
    (hi : HasXOrder f i) (hj : HasXOrder f j) : i = j := by
  by_cases hlt : i < j
  · exact False.elim (hi.2 (hj.1 i hlt))
  by_cases hgt : j < i
  · exact False.elim (hj.2 (hi.1 j hgt))
  omega

/-- The order of the product determines the order of the missing factor. -/
theorem hasXOrder_of_mul_right
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    {f g : Series K} {j k : Nat}
    (hProduct : HasXOrder (f * g) (j + k)) (hg : HasXOrder g k) : HasXOrder f j := by
  have hne : f ≠ 0 := by
    intro h
    apply hProduct.2
    rw [h, zero_mul]
    rfl
  obtain ⟨i, hi⟩ := exists_hasXOrder hne
  have hOrders := hasXOrder_unique (hasXOrder_mul hDomain hi hg) hProduct
  simpa only [show i = j by omega] using hi

/-- Compute the exact residual cutoff order using the cross-multiplied identity. -/
theorem hasXOrder_of_cross_mul
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    {f d u n : Series K} {j k a b : Nat}
    (hEq : f * d = u * n) (hOrders : j + k = a + b)
    (hd : HasXOrder d k) (hu : HasXOrder u a) (hn : HasXOrder n b) :
    HasXOrder f j := by
  have hProduct := hasXOrder_mul hDomain hu hn
  rw [← hEq, ← hOrders] at hProduct
  exact hasXOrder_of_mul_right hDomain hProduct hd

end MZV.Thakur

