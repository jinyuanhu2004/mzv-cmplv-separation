import Canonical

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

/-- Common part of the two canonical tails after their respective first entries. -/
def canonicalGeometricTail (q B r : Nat) : List Nat :=
  (List.range (r - 1)).map (fun j => (q - 1) * q^j * B)

/-- External reduction data in one orientation, including the two finite
identities required by the canonical-tail argument. -/
structure CanonicalReductionWitness (A : Alphabet K) (q : Nat) (I J : List Nat) where
  common : List Nat
  B : Nat
  h : Nat
  H : Nat
  t : Nat
  r : Nat
  depth : 2 ≤ r
  hPositive : 0 < h
  hLtH : h < H
  hBound : q * H ≤ B
  tPositive : 0 < t
  headBound : t + H < B
  qScaling : ∃ j k : Nat, 0 < j ∧ 0 < k ∧ B = h * q^j ∧ B = H * q^k
  left : I = common ++ (t+h) :: (B-h) :: canonicalGeometricTail q B r
  right : J = common ++ (t+H) :: (B-H) :: canonicalGeometricTail q B r
  hComplement : ∀ d, powerSum A d (B-h) * cutoff (powerSum A) (d+1) [t+h] =
    powerSum A d (B-H) * cutoff (powerSum A) (d+1) [t+H]
  hCompare : ∀ D, (canonicalGeometricTail q B r).length + 2 ≤ D →
    (cutoff (powerSum A) D [t+H] * cutoff (powerSum A) D ((B-H) :: canonicalGeometricTail q B r)) *
      (unitBin (B*q^(r-1)-H) * unitBin (B*q^(D-1)-h)) =
    (cutoff (powerSum A) D [t+h] * cutoff (powerSum A) D ((B-h) :: canonicalGeometricTail q B r)) *
      (unitBin (B*q^(D-1)-H) * unitBin (B*q^(r-1)-h))

/-- For a distinct proportional pair over the larger field, the external
reduction must supply scalar one and an oriented canonical witness. -/
def LargerFieldReduction (A : Alphabet K) (q : Nat) : Prop :=
  ∀ (I J : List Nat) (c : K), I ≠ [] → J ≠ [] →
    (∀ a ∈ I, 0 < a) → (∀ a ∈ J, 0 < a) → I ≠ J → c ≠ 0 →
    zeta A I = scale c (zeta A J) →
    c = 1 ∧ (Nonempty (CanonicalReductionWitness A q I J) ∨
      Nonempty (CanonicalReductionWitness A q J I))

/-- The minimal-chain coefficient of every positive nonempty word survives
in the completed series. -/
theorem zeta_minChainOrder_coeff_ne_zero (A : Alphabet K)
    (v : Nat → Nat → Nat) (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (w : List Nat) (hNonempty : w ≠ []) (hPos : ∀ a ∈ w, 0 < a)
    (hv : ∀ a, 0 < a → ∀ d, HasXOrder (powerSum A d a) (v a d))
    (hInc : ∀ a, 0 < a → ∀ d e, d < e → v a d < v a e) :
    (zeta A w).coeff (minChainOrder v w) ≠ 0 := by
  cases w with
  | nil => exact False.elim (hNonempty rfl)
  | cons a tail =>
    let k := minChainOrder v (a :: tail)
    let D := max (a :: tail).length (k + 1)
    have hD : k < D := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    have hCutoff := cutoff_exact_order A v hOne hDomain (a :: tail)
      (fun u hu => hv u (hPos u hu)) (fun u hu => hInc u (hPos u hu))
      D (Nat.le_max_left _ _)
    rw [← zeta_coefficient_stable A tail (hPos a (List.mem_cons_self ..)) hD]
    exact hCutoff.2

private theorem scale_one' (f : Series K) : scale 1 f = f := by
  apply Series.ext
  funext n
  change (1 : K) * f.coeff n = f.coeff n
  rw [mul_comm, mul_one]

private theorem near_cancel {x y b : K} (h : x + b = y + b) : x = y := by
  simpa only [add_assoc, add_neg, add_zero] using congrArg (fun a : K => a + -b) h

private theorem sub_then_add (x y : K) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]

/-- A nonzero coefficient rules out any scalar other than one when the
same word occurs on both sides. -/
theorem scalar_eq_one_of_self_scale (A : Alphabet K) (w : List Nat) (c : K) (n : Nat)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (hn : (zeta A w).coeff n ≠ 0) (h : zeta A w = scale c (zeta A w)) : c = 1 := by
  let x := (zeta A w).coeff n
  have hx : x = c*x := congrArg (fun f : Series K => f.coeff n) h
  have hcx : c*x = (1:K)*x := by rw [mul_comm (1:K), mul_one, ← hx]
  have hZero : (c-1)*x = 0 := by
    apply near_cancel (b := (1:K)*x)
    rw [← add_mul, sub_then_add, zero_add, hcx]
  by_cases hC : c - 1 = 0
  · have hCancel := sub_then_add c (1:K)
    rw [hC, zero_add] at hCancel
    exact hCancel.symm
  · exact False.elim (hDomain _ _ hC hn hZero)

/-- Conditional two-term separation for the actual strict Thakur series.
The binary theorem, positive power-sum order data, and the larger-field
reduction are explicit hypotheses. -/
theorem twoTermSeparation_of_reductions (A : Alphabet K)
    (hCard : 2 ≤ A.elems.length) (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (v : Nat → Nat → Nat)
    (hv : ∀ a, 0 < a → ∀ d, HasXOrder (powerSum A d a) (v a d))
    (hInc : ∀ a, 0 < a → ∀ d e, d < e → v a d < v a e)
    (hBinary : A.elems.length = 2 → TwoTermSeparation A)
    (hLarger : 2 < A.elems.length → LargerFieldReduction A A.elems.length) :
    TwoTermSeparation A := by
  by_cases hTwo : A.elems.length = 2
  · exact hBinary hTwo
  have hQ : 2 < A.elems.length := by omega
  have exclude {I J : List Nat} (w : CanonicalReductionWitness A A.elems.length I J)
      (hPos : ∀ a ∈ I, 0 < a) : zeta A I ≠ zeta A J := by
    have hPos' : ∀ a ∈ w.common ++ (w.t+w.h) :: (w.B-w.h) ::
        canonicalGeometricTail A.elems.length w.B w.r, 0 < a := by
      rw [← w.left]
      exact hPos
    have hHB : w.H < w.B := by have hb := w.headBound; omega
    have hV : w.H < w.B*A.elems.length^(w.r-1) :=
      Nat.lt_of_lt_of_le hHB (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    have hL (D : Nat) (hD : (canonicalGeometricTail A.elems.length w.B w.r).length+2 ≤ D) :
        w.B*A.elems.length^(w.r-1) < w.B*A.elems.length^(D-1) := by
      simp only [canonicalGeometricTail, List.length_map, List.length_range] at hD
      have hr := w.depth
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_of_lt (by omega) (by omega)) (by omega)
    have hSep := canonical_tail_separation A hOne hDomain (w.t+w.h) (w.t+w.H)
      (w.B-w.h) (w.B-w.H) w.h w.H (w.B*A.elems.length^(w.r-1))
      (canonicalGeometricTail A.elems.length w.B w.r) w.common
      (fun D => w.B*A.elems.length^(D-1)) w.hLtH hV
      (by have := w.tPositive; omega) (by have := w.tPositive; omega)
      (fun u hu => hPos' u (List.mem_append_left _ hu)) v
      (fun u hu => hv u (hPos' u hu)) (fun u hu => hInc u (hPos' u hu))
      hL w.hComplement w.hCompare
    intro hRel
    exact hSep ((congrArg (zeta A) w.left).symm.trans (hRel.trans (congrArg (zeta A) w.right)))
  intro I J c hI hJ hPosI hPosJ hc hRel
  by_cases hEq : I = J
  · subst J
    have hn := zeta_minChainOrder_coeff_ne_zero A v hOne hDomain I hI hPosI hv hInc
    exact ⟨rfl, scalar_eq_one_of_self_scale A I c _ hDomain hn hRel⟩
  · obtain ⟨hScale, hWitness⟩ := hLarger hQ I J c hI hJ hPosI hPosJ hEq hc hRel
    rw [hScale, scale_one'] at hRel
    rcases hWitness with hLeft | hRight
    · obtain ⟨w⟩ := hLeft
      exact False.elim (exclude w hPosI hRel)
    · obtain ⟨w⟩ := hRight
      exact False.elim (exclude w hPosJ hRel.symm)

end MZV.Thakur