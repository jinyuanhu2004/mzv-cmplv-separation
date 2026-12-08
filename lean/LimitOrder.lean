import ThakurSeries

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

/-- A nonempty index with a positive first weight. This is the condition
needed for the head power sum to force coefficient stabilization. -/
def HasPositiveHead : List Nat → Prop
  | [] => False
  | a :: _ => 0 < a

/-- A common prefix of positive weights preserves the head condition. -/
theorem HasPositiveHead.prefix {word : List Nat} (hWord : HasPositiveHead word)
    (p : List Nat) (hP : ∀ a ∈ p, 0 < a) : HasPositiveHead (p ++ word) := by
  cases p with
  | nil => exact hWord
  | cons a tail => exact hP a (by simp)

def scaledDifference (c : K) (f g : Series K) : Series K :=
  ⟨fun n => f.coeff n - c * g.coeff n⟩

def HasXOrder (f : Series K) (k : Nat) : Prop :=
  (∀ n < k, f.coeff n = 0) ∧ f.coeff k ≠ 0

private theorem cutoff_coeff_eq_zeta (A : Alphabet K) (word : List Nat)
    (hWord : HasPositiveHead word) {n D : Nat} (hD : n < D) :
    (cutoff (powerSum A) D word).coeff n = (zeta A word).coeff n := by
  cases word with
  | nil => exact False.elim hWord
  | cons a tail => exact zeta_coefficient_stable A tail hWord hD

theorem cutoff_scaledDifference_coeff_eq (A : Alphabet K) (c : K)
    (I J : List Nat) (hI : HasPositiveHead I) (hJ : HasPositiveHead J)
    {n D : Nat} (hD : n < D) :
    (scaledDifference c (cutoff (powerSum A) D I) (cutoff (powerSum A) D J)).coeff n =
      (scaledDifference c (zeta A I) (zeta A J)).coeff n := by
  change (cutoff (powerSum A) D I).coeff n - c * (cutoff (powerSum A) D J).coeff n =
    (zeta A I).coeff n - c * (zeta A J).coeff n
  rw [cutoff_coeff_eq_zeta A I hI hD, cutoff_coeff_eq_zeta A J hJ hD]

/-- One cutoff bound above the candidate order determines the exact order
of the difference of zeta values. -/
theorem cutoff_hasXOrder_iff (A : Alphabet K) (c : K) (I J : List Nat)
    (hI : HasPositiveHead I) (hJ : HasPositiveHead J) {k D : Nat} (hD : k < D) :
    HasXOrder (scaledDifference c (cutoff (powerSum A) D I) (cutoff (powerSum A) D J)) k ↔
      HasXOrder (scaledDifference c (zeta A I) (zeta A J)) k := by
  have hCoeff (n : Nat) (hn : n ≤ k) := cutoff_scaledDifference_coeff_eq A c I J hI hJ
    (Nat.lt_of_le_of_lt hn hD)
  constructor
  · rintro ⟨hLow, hK⟩
    exact ⟨fun n hn => (hCoeff n (Nat.le_of_lt hn)).symm.trans (hLow n hn),
      fun h => hK ((hCoeff k (Nat.le_refl _)).trans h)⟩
  · rintro ⟨hLow, hK⟩
    exact ⟨fun n hn => (hCoeff n (Nat.le_of_lt hn)).trans (hLow n hn),
      fun h => hK ((hCoeff k (Nat.le_refl _)).symm.trans h)⟩

private theorem sub_eq_zero_of_eq {x y : K} (h : x = y) : x - y = 0 := by
  rw [h, sub_eq_add_neg, add_neg]

private theorem eq_of_sub_eq_zero {x y : K} (h : x - y = 0) : x = y := by
  have hCancel : x - y + y = x := by
    rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]
  rw [h, zero_add] at hCancel
  exact hCancel.symm

/-- Nonproportionality is detected exactly by a single nonzero cutoff
coefficient at a degree below its cutoff bound. -/
theorem zeta_ne_scale_iff_cutoff_witness (A : Alphabet K) (c : K) (I J : List Nat)
    (hI : HasPositiveHead I) (hJ : HasPositiveHead J) :
    zeta A I ≠ scale c (zeta A J) ↔
      ∃ n D, n < D ∧
        (scaledDifference c (cutoff (powerSum A) D I) (cutoff (powerSum A) D J)).coeff n ≠ 0 := by
  constructor
  · intro hNe
    classical
    by_cases h : ∃ n, (scaledDifference c (zeta A I) (zeta A J)).coeff n ≠ 0
    · obtain ⟨n, hn⟩ := h
      refine ⟨n, n + 1, Nat.lt_succ_self n, ?_⟩
      rw [cutoff_scaledDifference_coeff_eq A c I J hI hJ (Nat.lt_succ_self n)]
      exact hn
    · exfalso
      apply hNe
      apply Series.ext
      funext n
      have hn : (scaledDifference c (zeta A I) (zeta A J)).coeff n = 0 := by
        by_cases hZero : (scaledDifference c (zeta A I) (zeta A J)).coeff n = 0
        · exact hZero
        · exact False.elim (h ⟨n, hZero⟩)
      exact eq_of_sub_eq_zero hn
  · rintro ⟨n, D, hD, hNe⟩ h
    apply hNe
    rw [cutoff_scaledDifference_coeff_eq A c I J hI hJ hD]
    exact sub_eq_zero_of_eq (congrArg (fun f : Series K => f.coeff n) h)

theorem zeta_ne_scale_of_eventual_cutoff_order (A : Alphabet K) (c : K)
    (I J : List Nat) (hI : HasPositiveHead I) (hJ : HasPositiveHead J) (k : Nat)
    (hOrder : ∃ D₀, ∀ D, D₀ ≤ D →
      HasXOrder (scaledDifference c (cutoff (powerSum A) D I) (cutoff (powerSum A) D J)) k) :
    zeta A I ≠ scale c (zeta A J) := by
  obtain ⟨D₀, hD₀⟩ := hOrder
  let D := max D₀ (k + 1)
  have hD : k < D := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right _ _)
  exact (zeta_ne_scale_iff_cutoff_witness A c I J hI hJ).mpr
    ⟨k, D, hD, (hD₀ D (Nat.le_max_left _ _)).2⟩

/-- The single-cutoff witness applies after any common positive prefix. -/
theorem prefixed_zeta_ne_scale_of_cutoff_witness (A : Alphabet K) (c : K)
    (p I J : List Nat) (hP : ∀ a ∈ p, 0 < a)
    (hI : HasPositiveHead I) (hJ : HasPositiveHead J)
    {n D : Nat} (hD : n < D)
    (hWitness :
      (scaledDifference c (cutoff (powerSum A) D (p ++ I))
        (cutoff (powerSum A) D (p ++ J))).coeff n ≠ 0) :
    zeta A (p ++ I) ≠ scale c (zeta A (p ++ J)) :=
  (zeta_ne_scale_iff_cutoff_witness A c (p ++ I) (p ++ J)
    (hI.prefix p hP) (hJ.prefix p hP)).mpr ⟨n, D, hD, hWitness⟩

end MZV.Thakur
