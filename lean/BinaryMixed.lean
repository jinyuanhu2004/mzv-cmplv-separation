import CarlitzSeries
import BinaryField

/-! An unconditional mixed separation family in characteristic two.
For odd s ≥ 3 the coefficient at x^(s+1) is 1 in ζ(s) and 0 in Li(s).
The only positive degree that contributes on the zeta side is degree one. -/

namespace MZV.Carlitz.Binary

open Thakur CutoffRing
open MZV.Thakur.Binary

private theorem pow_constant (f : Series (Fin 2)) (h : f.coeff 0 = 1) (s : Nat) :
    (seriesPow f s).coeff 0 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [seriesPow, mul_constant, h, ih, mul_one]

private theorem pow_first_succ (f : Series (Fin 2)) (h : f.coeff 0 = 1) (s : Nat) :
    (seriesPow f (s+1)).coeff 1 = (seriesPow f s).coeff 1 + f.coeff 1 := by
  change f.coeff 0 * (seriesPow f s).coeff 1 +
    (f.coeff 1 * (seriesPow f s).coeff 0 + 0) = _
  rw [h, pow_constant f h s, mul_one, add_zero, mul_comm 1, mul_one]

private theorem odd_power_first (f : Series (Fin 2)) (h : f.coeff 0 = 1) (k : Nat) :
    (seriesPow f (2*k+1)).coeff 1 = f.coeff 1 := by
  induction k with
  | zero =>
    change (seriesPow f (0+1)).coeff 1 = _
    rw [pow_first_succ f h]
    exact zero_add _
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,
      pow_first_succ f h, pow_first_succ f h, ih, add_assoc]
    have hchar : ∀ x : Fin 2, x+x=0 := by decide
    rw [hchar, add_zero]

private theorem reciprocal_first (a : Fin 2) (k : Nat) :
    (reciprocalPower [a] (2*k+1)).coeff (2*k+1+1) = a := by
  let f : Series (Fin 2) := ⟨inverseCoeff [a]⟩
  have hf : f.coeff 0 = 1 := inverseCoeff.eq_1 _
  have he : (fun b : Fin 2 => inverseCoeff [b] 1) a = a := by
    change inverseCoeff [a] (0+1) = a
    rw [inverseCoeff]
    change -(a * inverseCoeff [a] 0 + 0) = a
    rw [inverseCoeff.eq_1, mul_one, add_zero]
    exact (by decide : ∀ b : Fin 2, -b = b) a
  change (if 1*(2*k+1) ≤ 2*k+1+1 then (seriesPow f (2*k+1)).coeff (2*k+1+1-1*(2*k+1)) else 0) = a
  rw [Nat.one_mul, if_pos (by omega), show 2*k+1+1-(2*k+1)=1 by omega, odd_power_first f hf]
  exact he

theorem one_degree_odd_first (k : Nat) :
    (powerSum alphabet 1 (2*k+1)).coeff (2*k+1+1) = 1 := by
  change (reciprocalPower [(0:Fin 2)] (2*k+1)).coeff (2*k+1+1) +
    ((reciprocalPower [(1:Fin 2)] (2*k+1)).coeff (2*k+1+1) + 0) = _
  rw [reciprocal_first, reciprocal_first, add_zero, zero_add]

private theorem singleton_coeff_truncate {K : Type u} [CutoffRing K] (F : Nat → Nat → Series K)
    (s n B D : Nat) (hD : B ≤ D) (h : ∀ d, B ≤ d → (F d s).coeff n = 0) :
    (cutoff F D [s]).coeff n = (cutoff F B [s]).coeff n := by
  induction D with
  | zero =>
    have e : B = 0 := by omega
    rw [e]
  | succ d ih =>
    by_cases hb : B=d+1
    · rw [hb]
    · rw [cutoff_succ_cons]
      change (cutoff F d [s]).coeff n + (F d s * 1).coeff n = _
      rw [mul_one, h d (by omega), add_zero, ih (by omega)]

theorem zeta_odd_first (k : Nat) (hk : 0 < k) :
    (zeta alphabet [2*k+1]).coeff (2*k+1+1) = 1 := by
  let s := 2*k+1
  change (cutoff (powerSum alphabet) (s+1+1) [s]).coeff (s+1) = _
  rw [singleton_coeff_truncate _ s (s+1) 2 (s+1+1) (by omega) (by
    intro d hd
    apply powerSum_low
    have hlt := Nat.mul_le_mul_right s hd
    dsimp [s] at *
    omega)]
  rw [cutoff_succ_cons, cutoff_succ_cons]
  change (0 + powerSum alphabet 0 s * 1 + powerSum alphabet 1 s * 1).coeff (s+1) = _
  rw [powerSum_zero, mul_one, zero_add, mul_one]
  change (if s+1=0 then (1:Fin 2) else 0) + (powerSum alphabet 1 s).coeff (s+1) = _
  rw [if_neg (by omega), zero_add]
  exact one_degree_odd_first k

private theorem reciprocal_top_one (a b : Fin 2) :
    (reciprocalPower [a,b] 1).coeff 2 = 1 := by
  change (seriesPow ⟨inverseCoeff [a,b]⟩ 1).coeff 0 = 1
  rw [seriesPow, mul_constant, seriesPow]
  change inverseCoeff [a,b] 0 * 1 = 1
  rw [inverseCoeff.eq_1, mul_one]

private theorem weight_one_at_two : (zeta alphabet [1]).coeff 2 = 1 := by
  change (cutoff (powerSum alphabet) 3 [1]).coeff 2 = 1
  rw [cutoff_succ_cons, cutoff_succ_cons, cutoff_succ_cons]
  change (((0 + powerSum alphabet 0 1 * 1) + powerSum alphabet 1 1 * 1) +
    powerSum alphabet 2 1 * 1).coeff 2 = _
  rw [powerSum_zero, mul_one, zero_add, mul_one, mul_one]
  change 0 + (powerSum alphabet 1 1).coeff 2 +
    ((reciprocalPower [(0:Fin 2),0] 1).coeff 2 + ((reciprocalPower [(0:Fin 2),1] 1).coeff 2 +
      ((reciprocalPower [(1:Fin 2),0] 1).coeff 2 + ((reciprocalPower [(1:Fin 2),1] 1).coeff 2 + 0)))) = 1
  rw [one_degree_odd_first 0, reciprocal_top_one, reciprocal_top_one, reciprocal_top_one,
    reciprocal_top_one]
  decide

theorem zeta_odd_at_succ (k : Nat) : (zeta alphabet [2*k+1]).coeff (2*k+1+1) = 1 := by
  cases k with
  | zero => exact weight_one_at_two
  | succ k => exact zeta_odd_first _ (Nat.zero_lt_succ _)

theorem li_at_first {s : Nat} (hs : 1 < s) :
    (li (K := Fin 2) 2 [s]).coeff (s+1) = 0 := by
  change (cutoff (degreeFactor 2) (s+1+1) [s]).coeff (s+1) = 0
  rw [singleton_coeff_truncate _ s (s+1) 1 (s+1+1) (by omega) (by
    intro d hd
    apply (degreeFactor_order (K := Fin 2) (by decide) (by decide) 2 d s).1
    have hdeg : 2 ≤ ellDegree 2 d := by
      by_cases he : d=1
      · subst d; decide
      · exact Nat.le_of_lt (ellDegree_lt (i := 1) (q := 2) (by decide) (by omega))
    have hm := Nat.mul_le_mul_right s hdeg
    omega)]
  rw [cutoff_succ_cons]
  change (0 + degreeFactor 2 0 s * (1 : Series (Fin 2))).coeff (s+1) = 0
  rw [degreeFactor_zero, mul_one, zero_add]
  rfl

/-- For every odd s ≥ 3 over F₂, the two actual series disagree even after
multiplication by an arbitrary scalar. -/
theorem odd_singleton_not_proportional (k : Nat) (hk : 0 < k) (c : Fin 2) :
    zeta alphabet [2*k+1] ≠ scale c (li 2 [2*k+1]) := by
  intro he
  have e := congrArg (fun f : Series (Fin 2) => f.coeff (2*k+1+1)) he
  change (zeta alphabet [2*k+1]).coeff (2*k+1+1) =
    c*(li 2 [2*k+1]).coeff (2*k+1+1) at e
  rw [zeta_odd_first k hk, li_at_first (by omega), mul_zero] at e
  exact (by decide : (1:Fin 2) ≠ 0) e

theorem zeta_singleton_low {s n : Nat} (hn : 0 < n) (hlt : n < s) :
    (zeta alphabet [s]).coeff n = 0 := by
  change (cutoff (powerSum alphabet) (n+1) [s]).coeff n = 0
  rw [singleton_coeff_truncate _ s n 1 (n+1) (by omega) (by
    intro d hd
    apply powerSum_low
    have h := Nat.mul_le_mul_right s hd
    simpa only [Nat.one_mul] using Nat.lt_of_lt_of_le hlt (by simpa only [Nat.one_mul] using h))]
  rw [cutoff_succ_cons]
  change (0 + powerSum alphabet 0 s * (1 : Series (Fin 2))).coeff n = 0
  rw [powerSum_zero, mul_one, zero_add]
  change (if n=0 then (1:Fin 2) else 0) = 0
  rw [if_neg (by omega)]

/-- Different positive odd singleton weights give distinct ζ values over F₂.
The coefficient detecting a pair depends only on the smaller weight. -/
theorem odd_zeta_singletons {j k : Nat} (c : Fin 2)
    (he : zeta alphabet [2*j+1] = scale c (zeta alphabet [2*k+1])) :
    j=k ∧ c=1 := by
  have h1 := proportional_singletons_scalar alphabet _ _ c he
  subst c
  refine ⟨?_, rfl⟩
  have hzero : (1:Fin 2) ≠ 0 := by decide
  have hh (n) : (zeta alphabet [2*j+1]).coeff n = (zeta alphabet [2*k+1]).coeff n := by
    have e := congrArg (fun f : Series (Fin 2) => f.coeff n) he
    change _ = (1:Fin 2) * _ at e
    simpa only [mul_comm (1:Fin 2), mul_one] using e
  by_cases h : j<k
  · have e := hh (2*j+1+1)
    rw [zeta_odd_at_succ j, zeta_singleton_low (by omega) (by omega)] at e
    contradiction
  by_cases h' : k<j
  · have e := hh (2*k+1+1)
    rw [zeta_singleton_low (by omega) (by omega), zeta_odd_at_succ k] at e
    exact False.elim (hzero e.symm)
  omega

end MZV.Carlitz.Binary
