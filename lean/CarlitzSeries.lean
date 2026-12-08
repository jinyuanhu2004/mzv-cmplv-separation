import OrderProduct
import SeriesRing

/-! Concrete strict Carlitz multiple polylogarithms at the unit point.
With x = θ⁻¹, the j-th factor of 1/ℓ_d is
−x^(q^j)/(1−x^(q^j−1)), for j = 1,…,d. -/

namespace MZV.Carlitz

open Thakur CutoffRing

variable {K : Type u} [CutoffRing K]

/-- Coefficients of 1−x^(Q−1) in positive degrees, for Q ≥ 2. -/
def nodeDenominator (Q : Nat) : List K :=
  List.replicate (Q - 2) 0 ++ [-1]

/-- Reciprocal of θ−θ^Q expanded in x = θ⁻¹, for Q ≥ 2. -/
def nodeInverse (Q : Nat) : Series K :=
  ⟨fun n => if Q ≤ n then -(inverseCoeff (nodeDenominator Q) (n-Q)) else 0⟩

/-- Product over the d factors of 1/ℓ_d. -/
def invEll (q : Nat) : Nat → Series K
  | 0 => 1
  | d+1 => nodeInverse (q^(d+1)) * invEll q d

def ellDegree (q : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => q^(d+1) + ellDegree q d

def degreeFactor (q d a : Nat) : Series K := seriesPow (invEll q d) a

/-- The strict degree-chain sum Li_I(1,…,1). -/
def li (q : Nat) (I : List Nat) : Series K :=
  ⟨cutoffLimitCoefficients (fun n f => f.coeff n) (degreeFactor q) I⟩

theorem one_order (hOne : (1 : K) ≠ 0) : HasXOrder (1 : Series K) 0 :=
  ⟨by omega, hOne⟩

theorem nodeInverse_order (hOne : (1 : K) ≠ 0) (Q : Nat) :
    HasXOrder (nodeInverse (K := K) Q) Q := by
  refine ⟨fun n hn => ?_, ?_⟩
  · simp [nodeInverse, Nat.not_le_of_gt hn]
  · simp only [nodeInverse, Nat.le_refl, if_true, Nat.sub_self, inverseCoeff.eq_1]
    intro h
    have hz := add_neg (1 : K)
    rw [h, add_zero] at hz
    exact hOne hz

theorem invEll_order (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (q d : Nat) :
    HasXOrder (invEll (K := K) q d) (ellDegree q d) := by
  induction d with
  | zero => exact one_order hOne
  | succ d ih => exact hasXOrder_mul hDomain (nodeInverse_order hOne _) ih

theorem pow_order (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    {f : Series K} {v : Nat} (hf : HasXOrder f v) (a : Nat) :
    HasXOrder (seriesPow f a) (v*a) := by
  induction a with
  | zero => exact one_order hOne
  | succ a ih =>
    rw [seriesPow, Nat.mul_succ, Nat.add_comm]
    exact hasXOrder_mul hDomain hf ih

theorem degreeFactor_order (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (q d a : Nat) :
    HasXOrder (degreeFactor (K := K) q d a) (ellDegree q d*a) :=
  pow_order hOne hDomain (invEll_order hOne hDomain q d) a

theorem ellDegree_step {q : Nat} (hq : 0 < q) (d : Nat) :
    ellDegree q d < ellDegree q (d+1) := by
  have hp : 0 < q^(d+1) := Nat.pow_pos hq
  rw [ellDegree]
  omega

theorem ellDegree_lt {q i j : Nat} (hq : 0 < q) (hij : i < j) :
    ellDegree q i < ellDegree q j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst i; exact ellDegree_step hq j
    · exact Nat.lt_trans (ih (by omega)) (ellDegree_step hq j)

theorem degree_le_ellDegree {q : Nat} (hq : 0 < q) (d : Nat) :
    d ≤ ellDegree q d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (ellDegree_step hq d))

theorem degreeFactor_zero (q a : Nat) : degreeFactor (K := K) q 0 a = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change 1 * degreeFactor q 0 a = _
    rw [ih, mul_one]

private theorem sumBelow_zero' (n : Nat) (f : Fin n → K) (h : ∀ i, f i = 0) :
    sumBelow n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, h, ih _ (fun i => h i.succ), add_zero]

/-- The series c x^k. -/
def monomial (k : Nat) (c : K) : Series K := ⟨fun n => if n=k then c else 0⟩

private theorem sumBelow_pick (n i : Nat) (f : Nat → K) :
    sumBelow n (fun j => if j.val=i then f j.val else 0) =
      if i < n then f i else 0 := by
  induction n generalizing i f with
  | zero => simp [sumBelow]
  | succ n ih =>
    cases i with
    | zero =>
      rw [sumBelow]
      change f 0 + sumBelow n (fun j => if j.val+1=0 then f (j.val+1) else 0) = _
      rw [sumBelow_zero' _ _ (by intro j; simp), add_zero, if_pos (by omega)]
    | succ i =>
      rw [sumBelow]
      change 0 + sumBelow n (fun j => if j.val+1=i+1 then f (j.val+1) else 0) = _
      simp only [Nat.add_right_cancel_iff, zero_add, Nat.succ_lt_succ_iff]
      exact ih i (fun j => f (j+1))

theorem monomial_mul_coeff (k : Nat) (c : K) (f : Series K) (n : Nat) :
    (monomial k c * f).coeff n = if k ≤ n then c * f.coeff (n-k) else 0 := by
  change sumBelow (n+1) (fun j => (if j.val=k then c else 0) * f.coeff (n-j.val)) = _
  have h (j : Fin (n+1)) :
      (if j.val=k then c else 0) * f.coeff (n-j.val) =
      if j.val=k then c * f.coeff (n-j.val) else 0 := by
    split <;> simp [*, zero_mul]
  simp only [h]
  simpa only [Nat.lt_succ_iff] using sumBelow_pick (n+1) k (fun j => c * f.coeff (n-j))

private theorem neg_one_mul (z : K) : (-1:K)*z = -z := by
  have hz : (1:K)*z = z := by rw [mul_comm, mul_one]
  have e : (-1:K)*z + (1:K)*z = 0 := by
    rw [← add_mul]
    -- After factoring, the parenthesized coefficient is −1+1.
    rw [add_comm (-1:K) 1, add_neg, zero_mul]
  rw [hz] at e
  have hh := congrArg (fun u : K => u + -z) e
  simpa only [add_assoc, add_neg, add_zero, zero_add] using hh

theorem nodeInverse_factored (Q : Nat) : nodeInverse (K := K) Q =
    monomial Q (-1) * ⟨inverseCoeff (nodeDenominator Q)⟩ := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change (if Q ≤ n then -(inverseCoeff (nodeDenominator Q) (n-Q)) else 0) = _
  split <;> simp [*, neg_one_mul]

theorem nodeDenominator_eq {Q : Nat} (hQ : 2 ≤ Q) :
    denominator (nodeDenominator (K := K) Q) = 1 + monomial (Q-1) (-1) := by
  apply Series.ext
  funext n
  cases n with
  | zero =>
    change (1:K) = 1 + (if 0=Q-1 then -1 else 0)
    rw [if_neg (by omega), add_zero]
  | succ j =>
    change ((List.replicate (Q-2) (0:K) ++ [-1])[j]?).getD 0 =
      0 + (if j+1=Q-1 then -1 else 0)
    rw [zero_add]
    by_cases hl : j < Q-2
    · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_replicate_of_lt hl,
        if_neg (by omega)]
      rfl
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hl), List.length_replicate]
      by_cases he : j=Q-2
      · rw [if_pos (by omega), show j-(Q-2)=0 by omega]
        rfl
      · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)]
        rfl

/-- Exact rational identity (1−x^(Q−1))/(θ−θ^Q) = −x^Q. -/
theorem nodeInverse_identity {Q : Nat} (hQ : 2 ≤ Q) :
    (1 + monomial (Q-1) (-1:K)) * nodeInverse Q = monomial Q (-1) := by
  rw [← nodeDenominator_eq hQ, nodeInverse_factored, ← mul_assoc, mul_comm (denominator _),
    mul_assoc, denominator_mul_inverse, mul_one]

theorem mul_coeff_zero_of_left {f g : Series K} {n : Nat}
    (h : ∀ i ≤ n, f.coeff i = 0) : (f*g).coeff n = 0 := by
  apply sumBelow_zero'
  intro i
  rw [h i.val (by omega), zero_mul]

theorem li_coefficient_stable {q : Nat} (hq : 0 < q) (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    {a n D : Nat} (tail : List Nat) (ha : 0 < a) (hD : n < D) :
    (cutoff (degreeFactor q) D (a :: tail)).coeff n = (li (K := K) q (a :: tail)).coeff n := by
  apply cutoff_coefficient_stable (fun j f => f.coeff j) (degreeFactor q) (a :: tail)
    (Nat.lt_succ_self n) (by omega)
  intro d hd
  apply cutoff_coefficient_step (fun j f => f.coeff j) (degreeFactor q) n d a tail
    (fun _ _ => rfl) add_zero
  apply mul_coeff_zero_of_left
  intro i hi
  apply (degreeFactor_order hOne hDomain q d a).1
  have h := Nat.le_trans (degree_le_ellDegree hq d)
    (Nat.le_mul_of_pos_right (ellDegree q d) ha)
  omega

/-- The only monic of degree zero is 1. -/
theorem powerSum_zero (A : Alphabet K) (a : Nat) : powerSum A 0 a = 1 := by
  have hd : denominator ([] : List K) = 1 := by
    apply Series.ext
    funext n
    cases n <;> rfl
  have hi := denominator_mul_inverse ([] : List K)
  rw [hd, mul_comm, mul_one] at hi
  have hp : seriesPow (1 : Series K) a = 1 := degreeFactor_zero 0 a
  change reciprocalPower ([] : List K) a + 0 = 1
  rw [add_zero]
  apply Series.ext
  funext n
  change (if 0*a ≤ n then (seriesPow ⟨inverseCoeff ([] : List K)⟩ a).coeff (n - 0*a)
    else 0) = _
  simp only [Nat.zero_mul, Nat.zero_le, if_true, Nat.sub_zero, hi, hp]
private theorem degreeSum_congr' {R : Type u} [Zero R] [Add R] {f g : Nat → R}
    (h : ∀ d, f d = g d) (n : Nat) : degreeSum f n = degreeSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degreeSum, degreeSum, ih, h n]

theorem cutoff_congr_of_letterwise {R : Type u} [CutoffRing R]
    (F G : Nat → Nat → R) (I : List Nat)
    (h : ∀ a ∈ I, ∀ d, F d a = G d a) (D : Nat) : cutoff F D I = cutoff G D I := by
  induction I generalizing D with
  | nil => rfl
  | cons a tail ih =>
    apply degreeSum_congr'
    intro d
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- The local equalities S_d(a) = ℓ_d^(-a) for the letters of I imply the
actual strict MZV/CMPLV equality coefficient by coefficient. -/
theorem zeta_eq_li_of_degreeFactors (A : Alphabet K) (q : Nat) (I : List Nat)
    (h : ∀ a ∈ I, ∀ d, powerSum A d a = degreeFactor q d a) :
    zeta A I = li q I := by
  apply Series.ext
  funext n
  change (cutoff (powerSum A) (n+1) I).coeff n = (cutoff (degreeFactor q) (n+1) I).coeff n
  exact congrArg (fun f : Series K => f.coeff n)
    (cutoff_congr_of_letterwise (powerSum A) (degreeFactor q) I h (n+1))

end MZV.Carlitz
