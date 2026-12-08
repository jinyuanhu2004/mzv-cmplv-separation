import BinaryFrobenius

/-! Unrestricted singleton separation for actual Thakur zeta series over F₂. -/

namespace MZV.Carlitz.Binary.Singleton

open Thakur CutoffRing MZV.Thakur.Binary

private abbrev S := BinarySeries
private abbrev X (n : Nat) : S := monomial n 1
private abbrev U : S := 1 + X 1
private abbrev J : S := ⟨inverseCoeff [(1 : Fin 2)]⟩

private theorem agree_mul {f g u v : S} (N : Nat)
    (h : ∀ n < N, f.coeff n = g.coeff n) (h' : ∀ n < N, u.coeff n = v.coeff n)
    (n : Nat) (hn : n < N) : (f*u).coeff n = (g*v).coeff n := by
  change sumBelow (n+1) (fun i => f.coeff i.val * u.coeff (n-i.val)) =
    sumBelow (n+1) (fun i => g.coeff i.val * v.coeff (n-i.val))
  apply congrArg (sumBelow (n+1))
  funext i
  change f.coeff i.val * u.coeff (n-i.val) = _
  rw [h i.val (by omega), h' _ (by omega)]

private theorem agree_pow {f g : S} (N : Nat) (h : ∀ n < N, f.coeff n = g.coeff n) (a : Nat) :
    ∀ n < N, (seriesPow f a).coeff n = (seriesPow g a).coeff n := by
  induction a with
  | zero => exact fun _ _ => rfl
  | succ a ih => exact agree_mul N h ih

private theorem char_two (z : S) : z+z = 0 := by
  apply Series.ext
  funext n
  exact (by decide : ∀ c : Fin 2, c+c=0) (z.coeff n)

private theorem square_of_add (f g : S) : (f+g)*(f+g) = f*f + g*g := by
  rw [add_mul, mul_add, mul_add, mul_comm g f, add_assoc, ← add_assoc (f*g), char_two, zero_add]

private theorem square_of_mul (f g : S) : (f*g)*(f*g) = (f*f)*(g*g) := by
  rw [mul_assoc, ← mul_assoc g f, mul_comm g f, mul_assoc, ← mul_assoc]

private theorem xmul (k : Nat) (f : S) (n : Nat) :
    (X k*f).coeff n = if k ≤ n then f.coeff (n-k) else 0 := by
  rw [monomial_mul_coeff, mul_comm (1:Fin 2), mul_one]

private theorem decompose (f : S) :
    f = monomial 0 (f.coeff 0) + X 1 * ⟨fun n => f.coeff (n+1)⟩ := by
  apply Series.ext
  funext n
  change _ = (monomial 0 (f.coeff 0)).coeff n + (X 1 * _).coeff n
  rw [xmul]
  cases n with
  | zero => exact (add_zero _).symm
  | succ n =>
    change _ = 0 + (if 1≤n+1 then f.coeff (n+1-1+1) else 0)
    rw [if_pos (by omega), zero_add, show n+1-1+1=n+1 by omega]

private theorem x_squared : X 1 * X 1 = X 2 := by
  apply Series.ext
  funext n
  rw [xmul]
  change (if 1≤n then (if n-1=1 then (1:Fin 2) else 0) else 0) = if n=2 then 1 else 0
  cases n with
  | zero => rfl
  | succ n =>
    rw [if_pos (by omega), show n+1-1=n by omega]
    by_cases h : n=1
    · subst n; rfl
    · rw [if_neg h, if_neg (by omega)]

private theorem square_odd (f : S) (n : Nat) : (f*f).coeff (2*n+1) = 0 := by
  induction n generalizing f with
  | zero =>
    change f.coeff 0 * f.coeff 1 + (f.coeff 1 * f.coeff 0 + 0) = 0
    rw [add_zero, mul_comm (f.coeff 1)]
    exact (by decide : ∀ c : Fin 2, c+c=0) _
  | succ n ih =>
    let g : S := ⟨fun i => f.coeff (i+1)⟩
    calc (f*f).coeff (2*(n+1)+1) =
          ((monomial 0 (f.coeff 0) + X 1*g)*(monomial 0 (f.coeff 0) + X 1*g)).coeff
            (2*(n+1)+1) := congrArg (fun a : S => (a*a).coeff _) (decompose f)
      _ = 0 := by
        rw [square_of_add, square_of_mul, x_squared]
        change (monomial 0 (f.coeff 0) * monomial 0 (f.coeff 0)).coeff _ + (X 2 * (g*g)).coeff _ = _
        rw [monomial_mul_coeff, xmul, if_pos (by omega), if_pos (by omega), Nat.sub_zero,
          show 2*(n+1)+1-2=2*n+1 by omega, ih g, add_zero]
        change f.coeff 0 * (if 2*(n+1)+1=0 then f.coeff 0 else 0) = 0
        rw [if_neg (by omega), mul_zero]

private theorem mul_unit (f : S) (n : Nat) :
    (U*f).coeff n = f.coeff n + (if 1≤n then f.coeff (n-1) else 0) := by
  change ((1+X 1)*f).coeff n = _
  rw [add_mul, mul_comm (1:S), mul_one]
  change _ + (X 1*f).coeff n = _
  rw [xmul]

private theorem denom_one : denominator [(1:Fin 2)] = U := by
  apply Series.ext
  funext n
  cases n with
  | zero => exact (add_zero _).symm
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => rfl

private theorem unit_inverse : U*J=1 := by
  rw [← denom_one]
  exact denominator_mul_inverse _

private theorem power_double (f : S) (s : Nat) : seriesPow f (2*s) = seriesPow f s*seriesPow f s := by
  induction s with
  | zero => exact (mul_one _).symm
  | succ s ih =>
    rw [show 2*(s+1)=2*s+1+1 by omega, seriesPow, seriesPow, ih, seriesPow, square_of_mul, mul_assoc]

private theorem inverse_odd_pair (k i : Nat) :
    (seriesPow J (2*k+1)).coeff (2*i+1) = (seriesPow J (2*k+1)).coeff (2*i) := by
  let g := seriesPow J (k+1)
  have hw : U*(g*g) = seriesPow J (2*k+1) := by
    unfold g
    rw [← power_double, show 2*(k+1)=(2*k+1)+1 by omega, seriesPow, ← mul_assoc, unit_inverse,
      mul_comm (1:S), mul_one]
  rw [← hw, mul_unit, mul_unit, square_odd, zero_add, if_pos (by omega),
    show 2*i+1-1=2*i by omega]
  cases i with
  | zero => exact (add_zero _).symm
  | succ i =>
    rw [if_pos (by omega), show 2*(i+1)-1=2*i+1 by omega, square_odd, add_zero]

private theorem inverse_pair_pow (s : Nat) : seriesPow U s * seriesPow J s = 1 := by
  induction s with
  | zero => exact mul_one _
  | succ s ih =>
    rw [seriesPow, seriesPow, mul_assoc, ← mul_assoc (seriesPow U s) J, mul_comm (seriesPow U s) J,
      mul_assoc J, ih, mul_one, unit_inverse]

private theorem unit_top (s : Nat) :
    (seriesPow U s).coeff s = 1 ∧ ∀ n, s<n → (seriesPow U s).coeff n = 0 := by
  induction s with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    change (if n=0 then (1:Fin 2) else 0)=0
    rw [if_neg (by omega)]
  | succ s ih =>
    constructor
    · rw [seriesPow, mul_unit, ih.2 _ (by omega), if_pos (by omega), zero_add,
        show s+1-1=s by omega, ih.1]
    · intro n hn
      rw [seriesPow, mul_unit, if_pos (by omega), ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

private theorem inv_same_front (a b c : Fin 2) (n : Nat) (hn : n < 2) :
    inverseCoeff [a,b] n = inverseCoeff [a,c] n := by
  cases n with
  | zero => rw [inverseCoeff.eq_1, inverseCoeff.eq_1]
  | succ n =>
    have e : n=0 := by omega
    subst n
    rw [inverseCoeff, inverseCoeff]
    change -(a*inverseCoeff [a,b] 0+0) = -(a*inverseCoeff [a,c] 0+0)
    rw [inverseCoeff.eq_1, inverseCoeff.eq_1]

private theorem equal_pair (a b c : Fin 2) (s n : Nat) (hn : n ≤ 2*s+1) :
    (reciprocalPower [a,b] s).coeff n = (reciprocalPower [a,c] s).coeff n := by
  change (if 2*s ≤ n then (seriesPow ⟨inverseCoeff [a,b]⟩ s).coeff (n-2*s) else 0) =
    if 2*s ≤ n then (seriesPow ⟨inverseCoeff [a,c]⟩ s).coeff (n-2*s) else 0
  split
  · exact agree_pow 2 (f := ⟨inverseCoeff [a,b]⟩) (g := ⟨inverseCoeff [a,c]⟩)
      (inv_same_front a b c) s _ (by omega)
  · rfl

private theorem degree_two_vanish (s n : Nat) (hn : n ≤ 2*s+1) :
    (powerSum alphabet 2 s).coeff n = 0 := by
  change (reciprocalPower [(0:Fin 2),0] s).coeff n + ((reciprocalPower [(0:Fin 2),1] s).coeff n +
      ((reciprocalPower [(1:Fin 2),0] s).coeff n + ((reciprocalPower [(1:Fin 2),1] s).coeff n + 0))) = 0
  rw [equal_pair 0 1 0 s n hn, equal_pair 1 1 0 s n hn, add_zero]
  have hc : ∀ x : Fin 2, x+x=0 := by decide
  rw [hc, add_zero, hc]

private theorem degree_three_at_three : (powerSum alphabet 3 1).coeff 3 = 0 := by
  have h (a b c : Fin 2) : (reciprocalPower [a,b,c] 1).coeff 3 = 1 := by
    change (seriesPow ⟨inverseCoeff [a,b,c]⟩ 1).coeff 0 = 1
    rw [seriesPow, mul_constant]
    change inverseCoeff [a,b,c] 0 * 1 = 1
    rw [inverseCoeff.eq_1, mul_one]
  change (reciprocalPower [(0:Fin 2),0,0] 1).coeff 3 + ((reciprocalPower [(0:Fin 2),0,1] 1).coeff 3 +
    ((reciprocalPower [(0:Fin 2),1,0] 1).coeff 3 + ((reciprocalPower [(0:Fin 2),1,1] 1).coeff 3 +
    ((reciprocalPower [(1:Fin 2),0,0] 1).coeff 3 + ((reciprocalPower [(1:Fin 2),0,1] 1).coeff 3 +
    ((reciprocalPower [(1:Fin 2),1,0] 1).coeff 3 + ((reciprocalPower [(1:Fin 2),1,1] 1).coeff 3 + 0))))))) = 0
  simp only [h]
  decide

theorem higher_degrees_vanish (s n d : Nat) (hs : 0 < s) (hn : n ≤ 2*s+1)
    (hd : 2 ≤ d) : (powerSum alphabet d s).coeff n = 0 := by
  by_cases he : d=2
  · subst d; exact degree_two_vanish s n hn
  by_cases hlt : n < d*s
  · exact powerSum_low _ _ _ _ hlt
  have h3 : 3 ≤ d := by omega
  have hm := Nat.mul_le_mul_right s h3
  have hs1 : s=1 := by omega
  subst s
  rw [Nat.mul_one] at hlt
  have hdn : d=3 := by omega
  have hnn : n=3 := by omega
  subst d
  subst n
  exact degree_three_at_three

private theorem small_coefficient (s n : Nat) (hs : 0 < s) (hn : n ≤ 2*s+1) (hn' : 0 < n) :
    (zeta alphabet [s]).coeff n = (powerSum alphabet 1 s).coeff n := by
  have cut (D : Nat) (hD : 2 ≤ D) :
      (cutoff (powerSum alphabet) D [s]).coeff n = (powerSum alphabet 1 s).coeff n := by
    induction D with
    | zero => omega
    | succ D ih =>
      by_cases h : D=1
      · subst D
        rw [cutoff_succ_cons, cutoff_succ_cons]
        change (0 + powerSum alphabet 0 s * 1 + powerSum alphabet 1 s * 1).coeff n = _
        rw [powerSum_zero, mul_one, zero_add, mul_one]
        change (if n=0 then (1:Fin 2) else 0) + _ = _
        rw [if_neg (by omega), zero_add]
      · rw [cutoff_succ_cons]
        change (cutoff (powerSum alphabet) D [s]).coeff n + (powerSum alphabet D s*1).coeff n = _
        rw [mul_one, higher_degrees_vanish s n D hs hn (by omega), add_zero, ih (by omega)]
  exact cut (n+1) (by omega)

private theorem zero_inverse : (⟨inverseCoeff [(0:Fin 2)]⟩ : S) = 1 := by
  have hd : denominator [(0:Fin 2)] = 1 := by
    apply Series.ext
    funext n
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  have h := denominator_mul_inverse [(0:Fin 2)]
  rwa [hd, mul_comm, mul_one] at h

private theorem unit_pow (s : Nat) : seriesPow (1:S) s = 1 := degreeFactor_zero 2 s

private theorem normalized_degree_one (s j : Nat) (hj : 0 < j) :
    (powerSum alphabet 1 s).coeff (s+j) = (seriesPow J s).coeff j := by
  change (reciprocalPower [(0:Fin 2)] s).coeff (s+j) +
    ((reciprocalPower [(1:Fin 2)] s).coeff (s+j) + 0) = _
  rw [add_zero]
  change (if 1*s ≤ s+j then (seriesPow ⟨inverseCoeff [(0:Fin 2)]⟩ s).coeff (s+j-1*s) else 0) +
    (if 1*s ≤ s+j then (seriesPow J s).coeff (s+j-1*s) else 0) = _
  rw [Nat.one_mul, if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, zero_inverse, unit_pow]
  change (if j=0 then (1:Fin 2) else 0) + _ = _
  rw [if_neg (by omega), zero_add]

private theorem inverse_constant (s : Nat) : (seriesPow J s).coeff 0 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [seriesPow, mul_constant, ih, mul_one]; exact inverseCoeff.eq_1 _

/-- Every ζ(s) of positive odd weight in characteristic two has an odd
coefficient and hence cannot be a square of a formal power series. -/
theorem odd_zeta_not_square (k : Nat) (g : BinarySeries) :
    zeta alphabet [2*k+1] ≠ g*g := by
  intro he
  let s := 2*k+1
  have hs : 0 < s := by dsimp [s]; omega
  have hEven (i : Nat) (hi : 0 < i) (hib : 2*i ≤ s+1) :
      (seriesPow J s).coeff (2*i) = 0 := by
    rw [← normalized_degree_one s (2*i) (by omega), ← small_coefficient s (s+2*i) hs (by omega) (by omega)]
    change (zeta alphabet [2*k+1]).coeff (s+2*i) = _
    rw [he, show s+2*i=2*(k+i)+1 by dsimp [s]; omega, square_odd]
  have hu (j : Nat) (hj : j < s+2) : (seriesPow J s).coeff j = U.coeff j := by
    by_cases h0 : j=0
    · subst j
      rw [inverse_constant]
      exact (add_zero _).symm
    by_cases h1 : j=1
    · subst j
      rw [show 1=2*0+1 by decide, inverse_odd_pair k 0, inverse_constant]
      rfl
    have hz : (seriesPow J s).coeff j = 0 := by
      by_cases h : j%2=0
      · have h' : j=2*(j/2) := by omega
        exact h' ▸ hEven (j/2) (by omega) (by omega)
      · have h' : j=2*(j/2)+1 := by omega
        have hz := inverse_odd_pair k (j/2)
        change (seriesPow J s).coeff _ = _ at hz
        rw [← h'] at hz
        exact hz.trans (hEven (j/2) (by omega) (by omega))
    rw [hz]
    change 0 = (if j=0 then (1:Fin 2) else 0) + (if j=1 then 1 else 0)
    rw [if_neg h0, if_neg h1, zero_add]
  have e := agree_mul (s+2) (f := seriesPow U s) (g := seriesPow U s)
    (fun _ _ => rfl) hu (s+1) (by omega)
  rw [inverse_pair_pow, mul_comm (seriesPow U s) U] at e
  change (0:Fin 2) = (seriesPow U (s+1)).coeff (s+1) at e
  rw [(unit_top _).1] at e
  exact (by decide : (0:Fin 2) ≠ 1) e

private theorem scale_one (f : BinarySeries) : scale 1 f = f := by
  apply Series.ext
  funext n
  change (1:Fin 2)*f.coeff n = _
  rw [mul_comm, mul_one]

private theorem weights_eq (s t : Nat) (hs : 0 < s) (ht : 0 < t)
    (h : zeta alphabet [s] = zeta alphabet [t]) : s=t := by
  by_cases se : s%2=0
  · have es : s=2*(s/2) := by omega
    have ss := zeta_double alphabet (s := s/2) (by omega)
    rw [← es] at ss
    by_cases te : t%2=0
    · have et : t=2*(t/2) := by omega
      have tt := zeta_double alphabet (s := t/2) (by omega)
      rw [← et] at tt
      rw [ss, tt] at h
      have he := weights_eq (s/2) (t/2) (by omega) (by omega) (square_injective h)
      omega
    · have et : t=2*(t/2)+1 := by omega
      rw [ss, et] at h
      exact False.elim (odd_zeta_not_square _ _ h.symm)
  · have es : s=2*(s/2)+1 := by omega
    by_cases te : t%2=0
    · have et : t=2*(t/2) := by omega
      have tt := zeta_double alphabet (s := t/2) (by omega)
      rw [← et] at tt
      rw [es, tt] at h
      exact False.elim (odd_zeta_not_square _ _ h)
    · have et : t=2*(t/2)+1 := by omega
      have h' : zeta alphabet [2*(s/2)+1] = scale 1 (zeta alphabet [2*(t/2)+1]) := by
        rw [scale_one, ← es, ← et]; exact h
      have he := (odd_zeta_singletons 1 h').1
      omega
termination_by s
decreasing_by omega

/-- Full binary singleton theorem, with no valuation, weight-grading, purity,
or coaction assumptions. All operations refer to the concrete finite field. -/
theorem proportional_iff (s t : Nat) (hs : 0 < s) (ht : 0 < t) (c : Fin 2) :
    zeta alphabet [s] = scale c (zeta alphabet [t]) ↔ s=t ∧ c=1 := by
  constructor
  · intro h
    have hc := proportional_singletons_scalar alphabet _ _ c h
    subst c
    rw [scale_one] at h
    exact ⟨weights_eq s t hs ht h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (scale_one _).symm

end MZV.Carlitz.Binary.Singleton
