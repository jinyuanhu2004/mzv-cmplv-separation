import Std

namespace MZV

private theorem not_dvd_pow_sub_one {p q i : Nat} (hp : 1 < p) (hq : 1 < q) (hpq : p ∣ q)
    (hi : 0 < i) : ¬p ∣ q ^ i - 1 := by
  have hpow : 1 ≤ q ^ i := Nat.pow_pos (by omega)
  have hdiv : p ∣ q ^ i := by
    have h : q ∣ q ^ i :=
      by simpa only [Nat.pow_one] using Nat.pow_dvd_pow q (show 1 ≤ i by omega)
    exact Nat.dvd_trans hpq h
  intro hs
  have hone : p ∣ 1 := (Nat.dvd_sub_iff_right hpow hdiv).mp hs
  exact (Nat.ne_of_gt hp) (Nat.eq_one_of_dvd_one hone)

private theorem no_extra_p_power {p a b v w : Nat} (hp : 0 < p)
    (ha : ¬p ∣ a) (h : a * p ^ v = b * p ^ w) (hv : v < w) : False := by
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p (show v + 1 ≤ w by omega)
  rw [Nat.pow_succ] at hk
  have heq : a * p ^ v = (p * (b * k)) * p ^ v := by
    rw [h, hk]
    ac_rfl
  have hc := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp) heq
  exact ha ⟨b * k, hc⟩

/-- Removing the powers of the common divisor, the remaining factors (q^i-1)
are strictly increasing with (i). -/
theorem twoNode_first_degree_injective {p q i j v w : Nat} (hp : 1 < p)
    (hq : 1 < q) (hpq : p ∣ q) (hi : 0 < i) (hj : 0 < j)
    (heq : (q ^ i - 1) * p ^ v = (q ^ j - 1) * p ^ w) :
    i = j ∧ v = w := by
  have hvw : v = w := by
    by_cases hlt : v < w
    · exact False.elim (no_extra_p_power (by omega) (not_dvd_pow_sub_one hp hq hpq hi) heq hlt)
    by_cases hgt : w < v
    · exact False.elim (no_extra_p_power (by omega) (not_dvd_pow_sub_one hp hq hpq hj) heq.symm hgt)
    omega
  subst w
  have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < p)) heq
  have hiPos : 0 < q ^ i := Nat.pow_pos (by omega)
  have hjPos : 0 < q ^ j := Nat.pow_pos (by omega)
  have hqEq : q ^ i = q ^ j := by omega
  exact ⟨Nat.le_antisymm
    ((Nat.pow_le_pow_iff_right hq).mp (Nat.le_of_eq hqEq))
    ((Nat.pow_le_pow_iff_right hq).mp (Nat.le_of_eq hqEq.symm)), rfl⟩

/-- The exponent at (i=2) after collecting the numerator, denominator
and the singleton cutoff factor. -/
theorem twoNode_net_exponent {q Q d r₁ : Nat} (hq : 1 ≤ q) :
    q * Q - r₁ - ((q - 1) * Q + d) = Q - (d + r₁) := by
  have h := congrArg (fun n : Nat => n * Q) (show q - 1 + 1 = q by omega)
  simp only [Nat.add_mul, Nat.one_mul] at h
  omega

/-- If (D) does not divide (d+r_1), any power of (p) dividing the
net exponent gives a first degree strictly below ((q-1)Q).
Here (Q=qD) and (D=p^m). -/
theorem twoNode_first_degree_bound {p q Q D m a v : Nat}
    (hp : 1 < p) (hq : 1 < q) (hQ : Q = q * D) (hD : D = p ^ m)
    (ha : a ≤ Q) (hnot : ¬D ∣ a) (hv : p ^ v ∣ Q - a) :
    (q ^ 2 - 1) * p ^ v < (q - 1) * Q := by
  have hDQ : D ∣ Q := hQ ▸ Nat.dvd_mul_left D q
  have hlt : v < m := by
    by_cases h : v < m
    · exact h
    have hDv : D ∣ p ^ v := hD ▸ Nat.pow_dvd_pow p (by omega)
    have hDs : D ∣ Q - a := Nat.dvd_trans hDv hv
    exact False.elim (hnot ((Nat.dvd_sub_iff_right ha hDQ).mp hDs))
  have hpv : p * p ^ v ≤ D := by
    rw [hD, Nat.mul_comm]
    exact (Nat.pow_lt_pow_iff_pow_mul_le_pow hp).mp (Nat.pow_lt_pow_of_lt hp hlt)
  have hfactor : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h := congrArg (fun n : Nat => n * (q + 1)) (show q - 1 + 1 = q by omega)
    change (q - 1 + 1) * (q + 1) = q * (q + 1) at h
    rw [Nat.add_mul, Nat.one_mul, show q * (q + 1) = q ^ 2 + q by
      simp [Nat.mul_add, Nat.pow_two]] at h
    omega
  have hsmall : q + 1 < p * q :=
    Nat.lt_of_lt_of_le (show q + 1 < 2 * q by omega)
      (Nat.mul_le_mul_right q hp)
  calc
    (q ^ 2 - 1) * p ^ v = (q - 1) * ((q + 1) * p ^ v) := by
      rw [hfactor, Nat.mul_assoc]
    _ < (q - 1) * ((p * q) * p ^ v) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos (by omega)))
        (by omega)
    _ = (q - 1) * (q * (p * p ^ v)) := by ac_rfl
    _ ≤ (q - 1) * Q := by
      rw [hQ]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpv)

/-- The (i=2) comparison forces the extension weight to vanish. The
comparison hypothesis states that the first degree is past the singleton
cutoff weight (c=(q-1)Q+d). -/
theorem twoNode_visibility {p q Q D m d r₁ h V L v : Nat}
    (hp : 1 < p) (hq : 1 < q) (hQ : Q = q * D) (hD : D = p ^ m)
    (hd : 0 < d) (hV : d + V < h) (hL : L = h - d - V)
    (hr : r₁ ≤ L) (hh : h ≤ D) (hv : p ^ v ∣ Q - (d + r₁))
    (hcompare : (q - 1) * Q + d < (q ^ 2 - 1) * p ^ v) :
    d + r₁ = D ∧ V = 0 ∧ h = Q / q ∧ h - d = L := by
  have hDQ : D ≤ Q := by
    rw [hQ]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hupper : d + r₁ ≤ D := by omega
  have hdiv : D ∣ d + r₁ := by
    by_cases hdivides : D ∣ d + r₁
    · exact hdivides
    have hbound := twoNode_first_degree_bound hp hq hQ hD
      (Nat.le_trans hupper hDQ) hdivides hv
    omega
  obtain ⟨k, hk⟩ := hdiv
  have hkPos : 0 < k := by
    cases k with
    | zero => rw [Nat.mul_zero] at hk; omega
    | succ k => omega
  have hge : D ≤ d + r₁ := hk ▸ Nat.le_mul_of_pos_right D hkPos
  have hDdiv : Q / q = D := Nat.div_eq_of_eq_mul_right (by omega) hQ
  exact ⟨by omega, by omega, by omega, by omega⟩


namespace TwoNodeSeries

variable {R : Type u} [OfNat R 0] [OfNat R 1] [Add R] [Mul R]

/-- A series with constant coefficient one and first positive nonzero
coefficient in degree \(n\). -/
structure HasFirst (a : Nat → R) (n : Nat) : Prop where
  positive : 0 < n
  constant : a 0 = 1
  below : ∀ k, 0 < k → k < n → a k = 0
  nonzero : a n ≠ 0

private def coefficientSum (term : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => term n + coefficientSum term n

/-- Coefficients of the Cauchy product. -/
def mul (a b : Nat → R) (n : Nat) : R :=
  coefficientSum (fun i => a i * b (n - i)) (n + 1)

/-- A finite product of coefficient functions. -/
def prod : List (Nat → R) → Nat → R
  | [] => fun n => if n = 0 then 1 else 0
  | [a] => a
  | a :: b :: tail => mul a (prod (b :: tail))

variable (zeroAdd : ∀ a : R, 0 + a = a) (addZero : ∀ a : R, a + 0 = a)
variable (zeroMul : ∀ a : R, 0 * a = 0)
variable (oneMul : ∀ a : R, 1 * a = a) (mulOne : ∀ a : R, a * 1 = a)

include zeroAdd addZero zeroMul oneMul mulOne

private theorem coeff_eq_add {a b : Nat → R} {n : Nat}
    (hn : 0 < n) (ha : a 0 = 1) (hb : b 0 = 1)
    (hbelow : ∀ k, 0 < k → k < n → a k = 0) :
    mul a b n = a n + b n := by
  have hsum (k : Nat) (hk : k ≤ n) (hkPos : 0 < k) :
      coefficientSum (fun i => a i * b (n - i)) k = b n := by
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [coefficientSum, ha, oneMul, addZero]
      | succ k =>
        rw [coefficientSum, hbelow (k + 1) (by omega) (by omega),
          zeroMul, zeroAdd]
        exact ih (by omega) (by omega)
  simp only [mul, coefficientSum, Nat.sub_self, hb, mulOne]
  rw [hsum n (Nat.le_refl n) hn]

private theorem mul_hasFirst {a b : Nat → R} {i j : Nat}
    (ha : HasFirst a i) (hb : HasFirst b j) (hne : i ≠ j) :
    HasFirst (mul a b) (min i j) := by
  have hpos : 0 < min i j := Nat.lt_min.mpr ⟨ha.positive, hb.positive⟩
  have coeff (n : Nat) (hn : 0 < n) (hn' : n ≤ min i j) :
      mul a b n = a n + b n :=
    coeff_eq_add zeroAdd addZero zeroMul oneMul mulOne hn ha.constant hb.constant
      (fun k hk hkn => ha.below k hk
        (Nat.lt_of_lt_of_le hkn (Nat.le_trans hn' (Nat.min_le_left i j))))
  refine ⟨hpos, ?_, ?_, ?_⟩
  · simp [mul, coefficientSum, ha.constant, hb.constant, oneMul, addZero]
  · intro n hn hn'
    rw [coeff n hn (Nat.le_of_lt hn'),
      ha.below n hn (Nat.lt_of_lt_of_le hn' (Nat.min_le_left i j)),
      hb.below n hn (Nat.lt_of_lt_of_le hn' (Nat.min_le_right i j)), zeroAdd]
  · rw [coeff _ hpos (Nat.le_refl _)]
    by_cases hlt : i < j
    · rw [Nat.min_eq_left (Nat.le_of_lt hlt), hb.below i ha.positive hlt, addZero]
      exact ha.nonzero
    · have hgt : j < i := by omega
      rw [Nat.min_eq_right (Nat.le_of_lt hgt), ha.below j hb.positive hgt, zeroAdd]
      exact hb.nonzero

private theorem prod_hasFirst (fs : List (Nat × (Nat → R))) (hne : fs ≠ [])
    (hfirst : ∀ f ∈ fs, HasFirst f.2 f.1)
    (hdistinct : fs.Pairwise (fun a b => a.1 ≠ b.1)) :
    ∃ n, (∃ f ∈ fs, f.1 = n) ∧ (∀ f ∈ fs, n ≤ f.1) ∧
      HasFirst (prod (fs.map Prod.snd)) n := by
  induction fs with
  | nil => exact False.elim (hne rfl)
  | cons f fs ih =>
    have hf := hfirst f List.mem_cons_self
    cases fs with
    | nil =>
      exact ⟨f.1, ⟨f, List.mem_cons_self, rfl⟩, by simp, hf⟩
    | cons g gs =>
      obtain ⟨nd, nTail⟩ := List.pairwise_cons.mp hdistinct
      obtain ⟨n, ⟨b, hb, hbn⟩, hleast, htail⟩ :=
        ih (by simp) (fun a ha => hfirst a (List.mem_cons_of_mem _ ha)) nTail
      have hfne : f.1 ≠ n := hbn ▸ nd b hb
      refine ⟨min f.1 n, ?_, ?_, mul_hasFirst zeroAdd addZero zeroMul oneMul mulOne hf htail hfne⟩
      · by_cases hle : f.1 ≤ n
        · exact ⟨f, List.mem_cons_self, (Nat.min_eq_left hle).symm⟩
        · exact ⟨b, List.mem_cons_of_mem _ hb,
            hbn.trans (Nat.min_eq_right (by omega)).symm⟩
      · intro a ha
        rcases List.mem_cons.mp ha with hEq | hRest
        · simpa only [hEq] using Nat.min_le_left f.1 n
        · exact Nat.le_trans (Nat.min_le_right f.1 n) (hleast a hRest)

/-- If the first positive degrees of the factors are distinct and the product
has zero coefficients through degree \(c\), each first degree exceeds \(c\). -/
theorem factor_comparison (fs : List (Nat × (Nat → R))) (c : Nat)
    (hfirst : ∀ f ∈ fs, HasFirst f.2 f.1)
    (hdistinct : fs.Pairwise (fun a b => a.1 ≠ b.1))
    (hvanish : ∀ k, 0 < k → k ≤ c → prod (fs.map Prod.snd) k = 0) :
    ∀ f ∈ fs, c < f.1 := by
  intro f hf
  obtain ⟨n, _, hleast, hn⟩ := prod_hasFirst zeroAdd addZero zeroMul oneMul mulOne
    fs (by intro he; simp [he] at hf) hfirst hdistinct
  have hnc : c < n := by
    by_cases hc : n ≤ c
    · exact False.elim (hn.nonzero (hvanish n hn.positive hc))
    omega
  exact Nat.lt_of_lt_of_le hnc (hleast f hf)


/-- The visibility conclusion from the collected series product. Each entry
\((i,v,A)\) records an index, a \(p\)-valuation, and the series coefficients
of a factor. The singleton cutoff identity supplies product vanishing through
degree \(c=(q-1)Q+d\). -/
theorem visibility_from_product {p q Q D m d r₁ h V L v : Nat}
    (hp : 1 < p) (hq : 1 < q) (hpq : p ∣ q) (hQ : Q = q * D) (hD : D = p ^ m)
    (hd : 0 < d) (hV : d + V < h) (hL : L = h - d - V)
    (hr : r₁ ≤ L) (hh : h ≤ D)
    (hv : p ^ v ∣ q * Q - r₁ - ((q - 1) * Q + d))
    (fs : List (Nat × Nat × (Nat → R)))
    (hindex : ∀ f ∈ fs, 0 < f.1)
    (hfirst : ∀ f ∈ fs, HasFirst f.2.2 ((q ^ f.1 - 1) * p ^ f.2.1))
    (hdistinct : fs.Pairwise (fun a b => a.1 ≠ b.1))
    (hvanish : ∀ k, 0 < k → k ≤ (q - 1) * Q + d →
      prod (fs.map (fun f => f.2.2)) k = 0)
    (a : Nat → R) (ha : (2, v, a) ∈ fs) :
    d + r₁ = D ∧ V = 0 ∧ h = Q / q ∧ h - d = L := by
  let factor := fun f : Nat × Nat × (Nat → R) =>
    ((q ^ f.1 - 1) * p ^ f.2.1, f.2.2)
  have hfirst' : ∀ f ∈ fs.map factor, HasFirst f.2 f.1 := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hfirst g hg
  have hdistinct' : (fs.map factor).Pairwise (fun a b => a.1 ≠ b.1) := by
    apply List.pairwise_map.mpr
    clear hfirst' hfirst hvanish ha
    induction fs with
    | nil => exact List.Pairwise.nil
    | cons f tail ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdistinct
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro g hg heq
        exact hhead g hg (twoNode_first_degree_injective hp hq hpq
          (hindex f List.mem_cons_self) (hindex g (List.mem_cons_of_mem _ hg)) heq).1
      · exact ih (fun g hg => hindex g (List.mem_cons_of_mem _ hg)) htail
  have hvanish' : ∀ k, 0 < k → k ≤ (q - 1) * Q + d →
      prod ((fs.map factor).map Prod.snd) k = 0 := by
    simpa only [List.map_map, Function.comp_def, factor] using hvanish
  have hcompare := factor_comparison zeroAdd addZero zeroMul oneMul mulOne
    (fs.map factor) ((q - 1) * Q + d) hfirst' hdistinct' hvanish'
    (factor (2, v, a)) (List.mem_map.mpr ⟨_, ha, rfl⟩)
  rw [twoNode_net_exponent (by omega)] at hv
  exact twoNode_visibility hp hq hQ hD hd hV hL hr hh hv hcompare

end TwoNodeSeries

end MZV
