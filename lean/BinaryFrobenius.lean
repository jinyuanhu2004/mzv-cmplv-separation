import BinaryMixed
import OrderCancel

/-! Frobenius on the concrete binary degree sums and their completed values. -/

namespace MZV.Carlitz.Binary

open Thakur CutoffRing MZV.Thakur.Binary

abbrev BinarySeries := Series (Fin 2)

private theorem characteristic_two (f : BinarySeries) : f+f=0 := by
  apply Series.ext
  funext n
  exact (by decide : ∀ c : Fin 2, c+c=0) (f.coeff n)

private theorem square_add (f g : BinarySeries) :
    (f+g)*(f+g) = f*f + g*g := by
  rw [add_mul, mul_add, mul_add, mul_comm g f, add_assoc, ← add_assoc (f*g),
      characteristic_two, zero_add]

private theorem square_mul (f g : BinarySeries) : (f*g)*(f*g) = (f*f)*(g*g) := by
  rw [mul_assoc, ← mul_assoc g f, mul_comm g f, mul_assoc, ← mul_assoc]

theorem square_injective {f g : BinarySeries} (h : f*f=g*g) : f=g := by
  have hz : (f+g)*(f+g)=0 := by rw [square_add, h, characteristic_two]
  have he : f+g=0 := by
    apply Classical.byContradiction
    intro hneq
    obtain ⟨i, hi⟩ := exists_hasXOrder hneq
    have ho := hasXOrder_mul (K := Fin 2) (by decide) hi hi
    rw [hz] at ho
    exact ho.2 rfl
  have e := congrArg (fun a => a+g) he
  simpa only [add_assoc, characteristic_two, add_zero, zero_add] using e

private theorem pow_double (f : BinarySeries) (s : Nat) :
    seriesPow f (2*s) = seriesPow f s * seriesPow f s := by
  induction s with
  | zero => exact (mul_one _).symm
  | succ s ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega, seriesPow, seriesPow, ih, seriesPow, square_mul, mul_assoc]

private theorem monomial_one_mul {K : Type u} [CutoffRing K] (k : Nat) (f : Series K) (n : Nat) :
    (monomial k (1:K) * f).coeff n = if k ≤ n then f.coeff (n-k) else 0 := by
  rw [monomial_mul_coeff, mul_comm (1:K), mul_one]

private theorem monomial_double (k : Nat) :
    monomial k (1:Fin 2) * monomial k 1 = monomial (2*k) 1 := by
  apply Series.ext
  funext n
  rw [monomial_one_mul]
  change (if k ≤ n then (if n-k=k then (1:Fin 2) else 0) else 0) = if n=2*k then 1 else 0
  by_cases hn : n=2*k
  · subst n
    rw [if_pos (by omega), if_pos (by omega), if_pos rfl]
  · rw [if_neg hn]
    by_cases h : k ≤ n
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h]

private theorem reciprocal_as_product (a : List (Fin 2)) (s : Nat) :
    reciprocalPower a s = monomial (a.length*s) 1 * seriesPow ⟨inverseCoeff a⟩ s := by
  apply Series.ext
  funext n
  exact (monomial_one_mul _ _ _).symm

theorem reciprocal_double (a : List (Fin 2)) (s : Nat) :
    reciprocalPower a (2*s) = reciprocalPower a s * reciprocalPower a s := by
  rw [reciprocal_as_product, reciprocal_as_product, square_mul, monomial_double, pow_double]
  rw [Nat.mul_left_comm]

private theorem sum_square (l : List BinarySeries) :
    seriesSum (l.map (fun f => f*f)) = seriesSum l * seriesSum l := by
  induction l with
  | nil => exact (mul_zero (0:BinarySeries)).symm
  | cons h l ih => exact (congrArg (fun g => h*h+g) ih).trans (square_add h (seriesSum l)).symm

theorem powerSum_double (A : Alphabet (Fin 2)) (d s : Nat) :
    powerSum A d (2*s) = powerSum A d s * powerSum A d s := by
  unfold powerSum
  rw [← sum_square, List.map_map]
  simp only [Function.comp_def, reciprocal_double]

theorem degreeFactor_double (q d s : Nat) :
    degreeFactor (K := Fin 2) q d (2*s) = degreeFactor q d s * degreeFactor q d s :=
  pow_double _ _

private theorem cutoff_double (F : Nat → Nat → BinarySeries)
    (hF : ∀ d s, F d (2*s)=F d s * F d s) (D s : Nat) :
    cutoff F D [2*s] = cutoff F D [s] * cutoff F D [s] := by
  induction D with
  | zero => exact (mul_zero (0:BinarySeries)).symm
  | succ D ih =>
    rw [cutoff_succ_cons, cutoff_succ_cons]
    change cutoff F D [2*s] + F D (2*s)*1 = (cutoff F D [s] + F D s*1) * (cutoff F D [s] + F D s*1)
    rw [mul_one, mul_one, square_add, ih, hF]

private theorem square_congr_through {f g : BinarySeries} {n : Nat}
    (h : ∀ i ≤ n, f.coeff i = g.coeff i) : (f*f).coeff n = (g*g).coeff n := by
  change sumBelow _ _ = sumBelow _ _
  apply congrArg (sumBelow (n+1))
  funext i
  change f.coeff i.val * f.coeff (n-i.val) = _
  rw [h i.val (by omega), h _ (by omega)]

theorem zeta_double (A : Alphabet (Fin 2)) {s : Nat} (hs : 0 < s) :
    zeta A [2*s] = zeta A [s] * zeta A [s] := by
  apply Series.ext
  funext n
  change (cutoff (powerSum A) (n+1) [2*s]).coeff n = _
  rw [cutoff_double _ (powerSum_double A)]
  apply square_congr_through
  intro i hi
  exact zeta_coefficient_stable A [] hs (by omega)

theorem li_double {q s : Nat} (hq : 0 < q) (hs : 0 < s) :
    li (K := Fin 2) q [2*s] = li q [s] * li q [s] := by
  apply Series.ext
  funext n
  change (cutoff (degreeFactor q) (n+1) [2*s]).coeff n = _
  rw [cutoff_double _ (degreeFactor_double q)]
  apply square_congr_through
  intro i hi
  exact li_coefficient_stable hq (by decide) (by decide) [] hs (by omega)

private theorem scale_one_two (f : BinarySeries) : scale 1 f = f := by
  apply Series.ext
  funext n
  change (1:Fin 2) * f.coeff n = _
  rw [mul_comm, mul_one]

/-- All powers of two can be canceled simultaneously from singleton weights. -/
theorem zeta_common_frobenius (A : Alphabet (Fin 2)) (e : Nat) {s t : Nat}
    (hs : 0 < s) (ht : 0 < t) :
    zeta A [2^e*s] = zeta A [2^e*t] ↔ zeta A [s] = zeta A [t] := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc, zeta_double A (Nat.mul_pos (Nat.pow_pos (by decide)) hs),
      zeta_double A (Nat.mul_pos (Nat.pow_pos (by decide)) ht)]
    exact ⟨fun h => ih.mp (square_injective h), fun h => congrArg (fun f => f*f) (ih.mpr h)⟩

/-- Binary MZV singleton separation for any two weights with equal
2-adic valuations. -/
theorem zeta_singletons_same_two_part (e j k : Nat) (c : Fin 2)
    (he : zeta alphabet [2^e*(2*j+1)] = scale c (zeta alphabet [2^e*(2*k+1)])) :
    j=k ∧ c=1 := by
  have hc := proportional_singletons_scalar alphabet _ _ c he
  subst c
  rw [scale_one_two] at he
  obtain h := (zeta_common_frobenius alphabet e (by omega) (by omega)).mp he
  exact odd_zeta_singletons 1 (by simpa only [scale_one_two] using h)

/-- The two evaluations at the same binary singleton disagree for every
positive weight whose odd part exceeds one. -/
theorem mixed_impure_singleton (e k : Nat) (hk : 0 < k) (c : Fin 2) :
    zeta alphabet [2^e*(2*k+1)] ≠ scale c (li 2 [2^e*(2*k+1)]) := by
  have mixed (l : Nat) : zeta alphabet [2^l*(2*k+1)] ≠ li 2 [2^l*(2*k+1)] := by
    induction l with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul]
      simpa only [scale_one_two] using odd_singleton_not_proportional k hk 1
    | succ l ih =>
      rw [Nat.pow_succ', Nat.mul_assoc]
      have pos : 0 < 2^l*(2*k+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      rw [zeta_double alphabet pos, li_double (by decide) pos]
      exact fun h => ih (square_injective h)
  intro he
  have hconst := congrArg (fun f : BinarySeries => f.coeff 0) he
  change (zeta alphabet [_]).coeff 0 = c*(li 2 [_]).coeff 0 at hconst
  have lconst (s : Nat) : (li (K := Fin 2) 2 [s]).coeff 0 = 1 := by
    change (0 + degreeFactor 2 0 s * (1:BinarySeries)).coeff 0 = 1
    rw [degreeFactor_zero, mul_one, zero_add]
    rfl
  rw [singleton_constant, lconst, mul_one] at hconst
  rw [← hconst, scale_one_two] at he
  exact mixed e he

end MZV.Carlitz.Binary
