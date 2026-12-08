import BinarySingletons
import DoubleComparison
import PowerSumProgress

/-! Unconditional separation of binary Thakur double zeta values with
unequal first exponents. Higher degrees are invisible through the first
nonzero coefficient of the difference of the two degree-one sums. -/

namespace MZV.Carlitz.Binary.Doubles

open Thakur CutoffRing MZV.Thakur.Binary

private theorem inverse_pow_constant (a : List (Fin 2)) (s : Nat) :
    (seriesPow ⟨inverseCoeff a⟩ s).coeff 0 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [seriesPow, mul_constant, ih, mul_one]; exact inverseCoeff.eq_1 a

private theorem degree_one_at_weight (s : Nat) : (powerSum alphabet 1 s).coeff s = 0 := by
  change (reciprocalPower [(0:Fin 2)] s).coeff s + ((reciprocalPower [(1:Fin 2)] s).coeff s + 0) = 0
  have h (a : Fin 2) : (reciprocalPower [a] s).coeff s = 1 := by
    change (if 1*s ≤ s then (seriesPow ⟨inverseCoeff [a]⟩ s).coeff (s-1*s) else 0) = 1
    rw [Nat.one_mul, if_pos (Nat.le_refl _), Nat.sub_self, inverse_pow_constant]
  rw [h, h, add_zero]
  decide

private theorem square_low {f : BinarySeries} {B : Nat}
    (h : ∀ i < B, f.coeff i = 0) (n : Nat) (hn : n < 2*B) : (f*f).coeff n = 0 := by
  by_cases hz : f=0
  · rw [hz, mul_zero]; rfl
  obtain ⟨i, hi⟩ := exists_hasXOrder hz
  have hB : B ≤ i := by
    apply Nat.le_of_not_gt
    intro hlt
    exact hi.2 (h i hlt)
  exact (hasXOrder_mul (K := Fin 2) (by decide) hi hi).1 n (by omega)

/-- The integer C is s+2^v₂(s). Its construction uses only coefficient
identities and Frobenius, including when s is a power of two. -/
theorem head_window (s : Nat) (hs : 0 < s) :
    ∃ C, s<C ∧ HasXOrder (powerSum alphabet 1 s) C ∧
      ∀ d, 2≤d → ∀ n, n<2*C → (powerSum alphabet d s).coeff n=0 := by
  by_cases hEven : s%2=0
  · have he : s=2*(s/2) := by omega
    obtain ⟨C, hC, ho, hu⟩ := head_window (s/2) (by omega)
    refine ⟨2*C, by omega, ?_, ?_⟩
    · have hd := powerSum_double alphabet 1 (s/2)
      rw [← he] at hd
      rw [hd, show 2*C=C+C by omega]
      exact hasXOrder_mul (K := Fin 2) (by decide) ho ho
    · intro d dd n hn
      have hd := powerSum_double alphabet d (s/2)
      rw [← he] at hd
      rw [hd]
      exact square_low (hu d dd) n hn
  · have ho : s=2*(s/2)+1 := by omega
    refine ⟨s+1, by omega, ⟨?_, ?_⟩, ?_⟩
    · intro n hn
      by_cases he : n=s
      · subst n; exact degree_one_at_weight s
      · exact powerSum_low _ _ _ _ (by omega)
    · have hh := one_degree_odd_first (s/2)
      rw [← ho] at hh
      rw [hh]
      decide
    · intro d dd n hn
      exact Singleton.higher_degrees_vanish s n d hs (by omega) dd
termination_by s
decreasing_by omega

private theorem binary_scale {c : Fin 2} (hc : c ≠ 0) (f : BinarySeries) : scale c f = f := by
  have u : ∀ c : Fin 2, c ≠ 0 → c=1 := by decide
  rw [u c hc]
  apply Series.ext
  funext n
  change (1:Fin 2)*f.coeff n = _
  rw [mul_comm, mul_one]

private theorem value_ne_sub {f g : BinarySeries} {n : Nat} (h : f.coeff n ≠ g.coeff n) :
    (f-g).coeff n ≠ 0 := by
  change f.coeff n - g.coeff n ≠ 0
  exact (by decide : ∀ a b : Fin 2, a≠b → a-b≠0) _ _ h

private theorem witness_bounded {f g : BinarySeries} {n : Nat} (h : f.coeff n ≠ g.coeff n) :
    ∃ k, k≤n ∧ HasXOrder (f-g) k := by
  have hn := value_ne_sub h
  have hf : f-g ≠ 0 := by intro e; apply hn; rw [e]; rfl
  obtain ⟨k, hk⟩ := exists_hasXOrder hf
  exact ⟨k, Nat.le_of_not_gt (fun he => hn (hk.1 n he)), hk⟩

private theorem unequal_order_packet {f g : BinarySeries} {a b : Nat}
    (hf : HasXOrder f a) (hg : HasXOrder g b) (hne : a≠b) :
    ∃ k, k≤a ∧ k≤b ∧ HasXOrder (f-g) k := by
  by_cases hs : a<b
  · have h : f.coeff a ≠ g.coeff a := by rw [hg.1 _ hs]; exact hf.2
    obtain ⟨k,hk,hord⟩ := witness_bounded h
    exact ⟨k, hk, by omega, hord⟩
  · have h : f.coeff b ≠ g.coeff b := by rw [hf.1 _ (by omega)]; exact Ne.symm hg.2
    obtain ⟨k,hk,hord⟩ := witness_bounded h
    exact ⟨k, by omega, hk, hord⟩

/-- The local bounded degree-one numerator calculation is supplied as an
input here. The remaining estimates are proved for the actual power sums. -/
private theorem packet_for_distinct (a b : Nat) (ha : 0<a) (hb : 0<b)
    (hDiag : ∃ n, n ≤ 2*max a b ∧ (powerSum alphabet 1 a).coeff n ≠ (powerSum alphabet 1 b).coeff n) :
    ∃ k, HasXOrder (powerSum alphabet 1 a - powerSum alphabet 1 b) k ∧
      ∀ d, 2≤d → ∀ i, i≤k → (powerSum alphabet d a).coeff i=0 ∧ (powerSum alphabet d b).coeff i=0 := by
  obtain ⟨A, hA, aO, aH⟩ := head_window a ha
  obtain ⟨B, hB, bO, bH⟩ := head_window b hb
  by_cases h : A=B
  · subst B
    obtain ⟨n, hn, hne⟩ := hDiag
    obtain ⟨k, hk, ho⟩ := witness_bounded hne
    have hAB := Nat.max_lt.mpr ⟨hA,hB⟩
    exact ⟨k, ho, fun d hd i hi => ⟨aH d hd i (by omega), bH d hd i (by omega)⟩⟩
  · obtain ⟨k, hka, hkb, ho⟩ := unequal_order_packet aO bO h
    exact ⟨k, ho, fun d hd i hi => ⟨aH d hd i (by omega), bH d hd i (by omega)⟩⟩

/-- A finite degree-one coefficient survives below both degree-two orders. -/
theorem binary_packet {a b : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (c : Fin 2) (hc : c≠0) :
    ∃ k, HasXOrder (powerSum alphabet 1 a - scale c (powerSum alphabet 1 b)) k ∧
      ∀ d, 2≤d → ∀ i, i≤k →
        (powerSum alphabet d a).coeff i=0 ∧ (powerSum alphabet d b).coeff i=0 := by
  rw [binary_scale hc]
  exact packet_for_distinct a b ha hb (PowerSumDegree.binary_degree_one_witness ha hb hne)

/-- Both binary heads have no higher-degree coefficients through the first
nonzero coefficient of the degree-one difference. -/
theorem head_difference_packet {a b : Nat} (ha : 0<a) (hb : 0<b) (hab : a≠b) :
    ∃ k, HasXOrder (powerSum alphabet 1 a - powerSum alphabet 1 b) k ∧
      ∀ d, 2≤d → ∀ i, i≤k → (powerSum alphabet d a).coeff i=0 ∧ (powerSum alphabet d b).coeff i=0 :=
  packet_for_distinct a b ha hb (PowerSumDegree.binary_degree_one_witness ha hb hab)

private theorem prefixed_of_witness (U : List Nat) (hU : ∀ u ∈ U, 0 < u)
    {a b s t : Nat} (ha : 0<a) (hb : 0<b) (c : Fin 2) (hc : c≠0)
    (hDiag : ∃ n, n ≤ 2*max a b ∧ (powerSum alphabet 1 a).coeff n ≠ (powerSum alphabet 1 b).coeff n)
    (v : Nat → Nat → Nat) (hv : ∀ u ∈ U, ∀ d, HasXOrder (powerSum alphabet d u) (v u d))
    (inc : ∀ u ∈ U, ∀ d e, d<e → v u d<v u e) :
    zeta alphabet (U++[a,s]) ≠ scale c (zeta alphabet (U++[b,t])) := by
  obtain ⟨k, ho, hh⟩ := packet_for_distinct a b ha hb hDiag
  apply double_ne_after_prefix_of_packet alphabet (by decide) U hU ha hb c (k := k) _ hh v hv inc
  rwa [binary_scale hc]

/-- Unequal heads are separated after a common prefix when the individual
degree orders of the prefix factors are strictly increasing. -/
theorem unequal_heads_after_prefix (U : List Nat) (hU : ∀ u ∈ U, 0 < u)
    {a b s t : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) (c : Fin 2) (hc : c≠0)
    (v : Nat → Nat → Nat) (hv : ∀ u ∈ U, ∀ d, HasXOrder (powerSum alphabet d u) (v u d))
    (inc : ∀ u ∈ U, ∀ d e, d<e → v u d<v u e) :
    zeta alphabet (U++[a,s]) ≠ scale c (zeta alphabet (U++[b,t])) :=
  prefixed_of_witness U hU ha hb c hc (PowerSumDegree.binary_degree_one_witness ha hb hne) v hv inc

/-- Binary double Thakur zeta values with distinct positive first weights
are never proportional, regardless of the two terminal exponents. -/
theorem unequal_heads {a b s t : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) (c : Fin 2) (hc : c≠0) :
    zeta alphabet [a,s] ≠ scale c (zeta alphabet [b,t]) :=
  unequal_heads_after_prefix [] (by simp) ha hb hne c hc (fun _ _ => 0) (by simp) (by simp)

end MZV.Carlitz.Binary.Doubles
