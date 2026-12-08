import LimitOrder

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

private theorem sumBelow_all_zero (n : Nat) (f : Fin n → K) (h : ∀ i, f i = 0) :
    sumBelow n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, h, ih _ (fun i => h i.succ), add_zero]

private theorem sumBelow_one_term (n : Nat) (f : Fin n → K) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 0) :
    sumBelow n f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      rw [sumBelow, sumBelow_all_zero n _ (fun j => h j.succ (Fin.succ_ne_zero j)), add_zero]
    · intro h
      rw [sumBelow, h 0 (Ne.symm (Fin.succ_ne_zero j)), zero_add]
      exact ih _ j (fun k hk => h k.succ (fun heq => hk (Fin.succ_inj.mp heq)))

/-- For a convolution product, coefficients below the sum of the two
orders vanish and the coefficient at that sum is the product of the
first nonzero coefficients. -/
theorem mul_coeff_at_orders {f g : Series K} {v k : Nat}
    (hf : HasXOrder f v) (hg : HasXOrder g k) :
    (∀ n < v + k, (f * g).coeff n = 0) ∧
      (f * g).coeff (v + k) = f.coeff v * g.coeff k := by
  constructor
  · intro n hn
    apply sumBelow_all_zero
    intro i
    have hi : i.val ≤ n := by omega
    by_cases hl : i.val < v
    · rw [hf.1 _ hl, zero_mul]
    · rw [hg.1 _ (by omega), mul_zero]
  · let i : Fin (v + k + 1) := ⟨v, by omega⟩
    have hOnly : ∀ j : Fin (v + k + 1), j ≠ i →
        f.coeff j.val * g.coeff (v + k - j.val) = 0 := by
      intro j hj
      have hjv : j.val ≠ v := fun h => hj (Fin.ext h)
      by_cases hl : j.val < v
      · rw [hf.1 _ hl, zero_mul]
      · rw [hg.1 _ (by omega), mul_zero]
    change sumBelow (v + k + 1) (fun j => f.coeff j.val * g.coeff (v + k - j.val)) = _
    rw [sumBelow_one_term _ _ i hOnly]
    change f.coeff v * g.coeff (v + k - v) = f.coeff v * g.coeff k
    rw [Nat.add_sub_cancel_left]

/-- Over a coefficient domain the orders of two nonzero factors add. -/
theorem hasXOrder_mul (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    {f g : Series K} {v k : Nat} (hf : HasXOrder f v) (hg : HasXOrder g k) :
    HasXOrder (f * g) (v + k) := by
  obtain ⟨hLow, hLead⟩ := mul_coeff_at_orders hf hg
  exact ⟨hLow, fun hZero => hDomain _ _ hf.2 hg.2 (hLead.symm.trans hZero)⟩

/-- A summand whose coefficients through the leading degree vanish
does not change that leading degree. -/
theorem hasXOrder_add_of_zero_through {f g : Series K} {k : Nat}
    (hf : HasXOrder f k) (hg : ∀ n ≤ k, g.coeff n = 0) : HasXOrder (f + g) k := by
  have hCoeff (n : Nat) (hn : n ≤ k) : (f + g).coeff n = f.coeff n := by
    change f.coeff n + g.coeff n = f.coeff n
    rw [hg n hn, add_zero]
  exact ⟨fun n hn => (hCoeff n (Nat.le_of_lt hn)).trans (hf.1 n hn),
    fun h => hf.2 ((hCoeff k (Nat.le_refl _)).symm.trans h)⟩

end MZV.Thakur
