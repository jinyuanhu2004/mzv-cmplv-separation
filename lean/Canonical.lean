import PrefixPropagation
import OrderCancel

/-!
# Separation from the two finite canonical-tail identities

In the manuscript write x = 1/θ, E_h = (b,tail), E_H = (b',tail),
v = degθ T, L = degθ X_D, and U_j = 1-x^j.
Its equality of complementary head factors is the hypothesis hComplement.
After taking the ratio of its two canonical cutoff factorizations, the
common factor cancels and clearing denominators gives hCompare below.
The polynomial lifting and Carlitz factorization supplying these two
hypotheses are outside this module.
-/

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

private theorem plus_neg_zero : -(0:K) = 0 := by
  have h := add_neg (0:K)
  rwa [zero_add] at h

private theorem sub_zero' (a : K) : a-0=a := by
  rw [sub_eq_add_neg, plus_neg_zero, add_zero]

private theorem sub_self' {R : Type v} [CutoffRing R] (a : R) : a-a=0 := by
  rw [sub_eq_add_neg, add_neg]

private theorem zero_sub_nonzero {a : K} (ha : a ≠ 0) : (0:K)-a ≠ 0 := by
  intro h
  rw [sub_eq_add_neg, zero_add] at h
  have hn := add_neg a
  rw [h, add_zero] at hn
  exact ha hn

/-- The binomial 1-x^j in the uniformizer x = 1/θ. -/
def unitBin (j : Nat) : Series K :=
  ⟨fun n => (if n = 0 then 1 else 0) - (if n = j then 1 else 0)⟩

private theorem bin_low {j n : Nat} (h : n < j) :
    (unitBin j : Series K).coeff n = (1:Series K).coeff n := by
  change _ - (if n = j then 1 else 0) = _
  rw [if_neg (by omega : n ≠ j), sub_zero']
  rfl

private theorem bin_unit (hOne : (1:K) ≠ 0) {j : Nat} (hj : 0 < j) :
    HasXOrder (unitBin j : Series K) 0 := by
  refine ⟨fun n hn => by omega, ?_⟩
  rw [bin_low hj]
  exact hOne

private theorem sumBelow_ext (d : Nat) (f g : Fin d → K) (h : ∀ i, f i = g i) :
    sumBelow d f = sumBelow d g := congrArg (sumBelow d) (funext h)

private theorem mul_bin_low (f : Series K) {n j : Nat} (hn : n < j) :
    (f * unitBin j).coeff n = f.coeff n := by
  have hc : (f * unitBin j).coeff n = (f * (1 : Series K)).coeff n := by
    change sumBelow (n+1) (fun i => f.coeff i.val * (unitBin j : Series K).coeff (n-i.val)) =
      sumBelow (n+1) (fun i => f.coeff i.val * (1:Series K).coeff (n-i.val))
    apply sumBelow_ext
    intro i
    rw [bin_low (show n-i.val < j by omega)]
  rwa [mul_one] at hc

/-- At x^(v-H) only the first of the four binomials differs from one.
This computes the correction order directly in the ordinary power series ring. -/
theorem canonical_correction_order (hOne : (1:K) ≠ 0) {h H v L : Nat}
    (hh : h < H) (hH : H < v) (hL : v < L) :
    HasXOrder ((unitBin (v-H) * unitBin (L-h) : Series K) -
      unitBin (L-H) * unitBin (v-h)) (v-H) := by
  have reduce (n : Nat) (hn : n ≤ v-H) :
      ((unitBin (v-H) * unitBin (L-h) : Series K) -
        unitBin (L-H) * unitBin (v-h)).coeff n =
      (unitBin (v-H) : Series K).coeff n - (1 : Series K).coeff n := by
    change (_ * _ : Series K).coeff n - (_ * _ : Series K).coeff n = _
    rw [mul_bin_low _ (by omega : n < L-h), mul_bin_low _ (by omega : n < v-h),
      bin_low (by omega : n < L-H)]
  constructor
  · intro n hn
    rw [reduce n (by omega), bin_low hn, sub_self']
  · rw [reduce _ (Nat.le_refl _)]
    have hpos : v-H ≠ 0 := by omega
    change ((if v-H = 0 then (1:K) else 0) - (if v-H = v-H then 1 else 0)) -
      (if v-H = 0 then 1 else 0) ≠ 0
    simp only [if_neg hpos, if_pos rfl, sub_zero']
    exact zero_sub_nonzero hOne

private theorem cancel_add_r {R : Type v} [CutoffRing R] {a b c : R} (h : a+c=b+c) :
    a=b := by
  simpa only [add_assoc, add_neg, add_zero] using congrArg (fun x : R => x + -c) h

private theorem sub_plus' {R : Type v} [CutoffRing R] (a b : R) : a-b+b=a := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-b), add_neg, add_zero]

private theorem sub_mul' {R : Type v} [CutoffRing R] (a b c : R) :
    (a-b)*c = a*c-b*c := by
  apply cancel_add_r (c := b*c)
  rw [← add_mul, sub_plus', sub_plus']

private theorem cross_difference {R : Type v} [CutoffRing R] (P P' den num : R)
    (hc : P'*den = P*num) : (P-P')*den = P*(den-num) := by
  rw [sub_mul', hc, mul_comm P (den-num), sub_mul', mul_comm den P, mul_comm num P]

/-- Cancel a series of finite order in a product over a coefficient domain. -/
private theorem series_cancel_factor (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    {d : Series K} {k : Nat} (hd : HasXOrder d k) (x y : Series K)
    (h : x*d = y*d) : x=y := by
  by_cases he : x-y=0
  · have hh := sub_plus' x y
    rw [he, zero_add] at hh
    exact hh.symm
  · obtain ⟨j,hj⟩ := exists_hasXOrder he
    have hn := (hasXOrder_mul hDomain hj hd).2
    rw [sub_mul', h, sub_self'] at hn
    exact False.elim (hn rfl)

/-- A common denominator d and common numerator t encode the same rational
factor for both tails. Together with the head-factor identity, the two
individual tail identities imply the comparison used below. -/
theorem canonical_compare_of_tail_factors
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (A₀ A₁ E₀ E₁ S₀ S₁ d t V₀ V₁ X₀ X₁ : Series K) {k : Nat}
    (hd : HasXOrder d k) (hHeads : S₀*A₀ = S₁*A₁)
    (h₀ : d*E₀*V₀ = t*S₀*X₀) (h₁ : d*E₁*V₁ = t*S₁*X₁) :
    (A₁*E₁)*(V₁*X₀) = (A₀*E₀)*(X₁*V₀) := by
  letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
  apply series_cancel_factor hDomain hd
  calc
    _ = (d*E₁*V₁)*(A₁*X₀) := by ac_rfl
    _ = (t*S₁*X₁)*(A₁*X₀) := by rw [h₁]
    _ = ((S₁*A₁)*t)*(X₁*X₀) := by ac_rfl
    _ = ((S₀*A₀)*t)*(X₁*X₀) := by rw [hHeads]
    _ = (t*S₀*X₀)*(A₀*X₁) := by ac_rfl
    _ = (d*E₀*V₀)*(A₀*X₁) := by rw [h₀]
    _ = _ := by ac_rfl

/-- The finite identities are enough to separate the two actual MZVs after
every common positive prefix. No order of a residual, prefixed cutoff,
individual zeta value, or difference of infinite sums is assumed. -/
theorem canonical_tail_separation (A : Alphabet K) (hOne : (1:K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (a a' b b' h H v : Nat) (tail p : List Nat) (L : Nat → Nat)
    (hh : h < H) (hvH : H < v)
    (ha : 0 < a) (ha' : 0 < a') (hp : ∀ u ∈ p, 0 < u)
    (ord : Nat → Nat → Nat)
    (hOrd : ∀ u ∈ p ++ a::b::tail, ∀ d, HasXOrder (powerSum A d u) (ord u d))
    (hInc : ∀ u ∈ p ++ a::b::tail, ∀ d e, d < e → ord u d < ord u e)
    (hL : ∀ D, tail.length+2 ≤ D → v < L D)
    (hComplement : ∀ d, powerSum A d b * cutoff (powerSum A) (d+1) [a] =
      powerSum A d b' * cutoff (powerSum A) (d+1) [a'])
    (hCompare : ∀ D, tail.length+2 ≤ D →
      (cutoff (powerSum A) D [a'] * cutoff (powerSum A) D (b'::tail)) *
        (unitBin (v-H) * unitBin (L D-h)) =
      (cutoff (powerSum A) D [a] * cutoff (powerSum A) D (b::tail)) *
        (unitBin (L D-H) * unitBin (v-h))) :
    zeta A (p ++ a::b::tail) ≠ zeta A (p ++ a'::b'::tail) := by
  let k := minChainOrder ord [a] + minChainOrder ord (b::tail)
  have profile : CutoffProfile A (a::b::tail) (a'::b'::tail) (tail.length+2) (k+(v-H)) := by
    constructor
    · intro D hD
      unfold cutoffDifference
      rw [cutoff_eq_zero_of_lt_length _ _ _ (by simpa using hD),
        cutoff_eq_zero_of_lt_length _ _ _ (by simpa using hD), sub_self']
    · intro D hD
      have inA (u : Nat) (hu : u ∈ [a]) : u ∈ p ++ a::b::tail := by
        simp only [List.mem_singleton] at hu
        simp [hu]
      have inE (u : Nat) (hu : u ∈ b::tail) : u ∈ p ++ a::b::tail := by
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
      have oA := cutoff_exact_order A ord hOne hDomain [a]
        (fun u hu => hOrd u (inA u hu)) (fun u hu => hInc u (inA u hu)) D (by simp; omega)
      have oE := cutoff_exact_order A ord hOne hDomain (b::tail)
        (fun u hu => hOrd u (inE u hu)) (fun u hu => hInc u (inE u hu)) D (by simp; omega)
      have oDen := hasXOrder_mul hDomain
        (bin_unit hOne (by omega : 0 < v-H)) (bin_unit hOne (by have := hL D hD; omega : 0 < L D-h))
      have oNum := canonical_correction_order hOne hh hvH (hL D hD)
      apply hasXOrder_of_cross_mul hDomain _ (by rfl : (k+(v-H))+0 = k+(v-H))
        oDen (hasXOrder_mul hDomain oA oE) oNum
      unfold cutoffDifference
      rw [thakur_cutoff_difference _ _ _ _ _ _ _ (fun d _ => hComplement d)]
      exact cross_difference _ _ _ _ (hCompare D hD)
  exact zeta_ne_after_every_prefix profile ha ha' p hp hDomain ord
    (fun u hu => hOrd u (List.mem_append_left _ hu))
    (fun u hu => hInc u (List.mem_append_left _ hu))

end MZV.Thakur