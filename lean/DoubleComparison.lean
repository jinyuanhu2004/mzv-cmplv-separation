import CarlitzSeries
import PrefixPropagation

/-! Separation of two Thakur doubles after a common prefix. A degree-one
discrepancy below all higher-degree head coefficients survives the entire
strict chain sum and its passage to the completed series. -/

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

private theorem smul_add (c : K) (x y : Series K) : scale c (x+y) = scale c x+scale c y := by
  apply Series.ext
  funext n
  exact mul_add _ _ _

private theorem smul_zero (c : K) : scale c (0 : Series K) = 0 := by
  apply Series.ext
  funext n
  exact mul_zero c

private theorem sum_scale (c : K) (n : Nat) (f : Fin n → K) :
    sumBelow n (fun i => c*f i) = c*sumBelow n f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih => rw [sumBelow, sumBelow, ih, mul_add]

private theorem smul_product (c : K) (x y : Series K) :
    scale c (x*y) = x*(scale c y) := by
  apply Series.ext
  funext n
  change c*sumBelow (n+1) (fun i => x.coeff i.val * y.coeff (n-i.val)) =
      sumBelow (n+1) (fun i => x.coeff i.val * (c*y.coeff (n-i.val)))
  rw [← sum_scale]
  congr 1
  funext i
  rw [← mul_assoc, mul_comm c (x.coeff i.val), mul_assoc]

private theorem prod_zero_through {x y : Series K} (n : Nat)
    (h : ∀ i, i≤n → x.coeff i=0) : (x*y).coeff n = 0 := by
  have zeroSum (m : Nat) (f : Fin m → K) (hz : ∀ i, f i=0) : sumBelow m f = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [sumBelow, hz, ih _ (fun i => hz i.succ), add_zero]
  apply zeroSum
  intro i
  rw [h i.val (by omega), zero_mul]

def scaledDiff (A : Alphabet K) (c : K) (I J : List Nat) (D : Nat) : Series K :=
  cutoff (powerSum A) D I - scale c (cutoff (powerSum A) D J)

private theorem sub_zero_zero {R : Type u} [CutoffRing R] : (0:R)-0=0 := by
  rw [sub_eq_add_neg, add_neg]

private theorem diff_step (A : Alphabet K) (c : K) (a b : Nat) (I J : List Nat) (D : Nat) :
    scaledDiff A c (a::I) (b::J) (D+1) = scaledDiff A c (a::I) (b::J) D +
    (powerSum A D a*cutoff (powerSum A) D I -
      scale c (powerSum A D b*cutoff (powerSum A) D J)) := by
  unfold scaledDiff
  rw [cutoff_succ_cons, cutoff_succ_cons, smul_add]
  have h (x y z t : Series K) : (x+z)-(y+t)=(x-y)+(z-t) := by
    simpa only [mul_comm (1 : Series K), mul_one] using increment_sub x y 1 z t
  exact h _ _ _ _

private theorem early_double (A : Alphabet K) (c : K) (a b s t D : Nat) (hd : D<2) :
    scaledDiff A c [a,s] [b,t] D = 0 := by
  unfold scaledDiff
  rw [cutoff_eq_zero_of_lt_length _ _ _ (by simpa using hd),
      cutoff_eq_zero_of_lt_length _ _ _ (by simpa using hd), smul_zero, sub_zero_zero]

theorem double_cutoff_two (A : Alphabet K) (a s : Nat) :
    cutoff (powerSum A) 2 [a,s] = powerSum A 1 a := by
  rw [cutoff_succ_cons, cutoff_eq_zero_of_lt_length _ 1 [a,s] (by simp), zero_add]
  change _*(0+powerSum A 0 s*1) = _
  rw [Carlitz.powerSum_zero, mul_one, zero_add, mul_one]

private theorem double_profile (A : Alphabet K) {a b s t k : Nat} (c : K)
    (packet : HasXOrder (powerSum A 1 a - scale c (powerSum A 1 b)) k)
    (high : ∀ d, 2≤d → ∀ i, i≤k → (powerSum A d a).coeff i=0 ∧ (powerSum A d b).coeff i=0) :
    SequenceProfile (scaledDiff A c [a,s] [b,t]) 2 k := by
  refine ⟨fun D hD => early_double A c a b s t D hD, ?_⟩
  intro D hD
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases h : d=1
    · subst d
      change HasXOrder (cutoff (powerSum A) 2 [a,s] - scale c (cutoff (powerSum A) 2 [b,t])) k
      rw [double_cutoff_two, double_cutoff_two]
      exact packet
    · have hd : 2 ≤ d := by omega
      rw [diff_step]
      apply hasXOrder_add_of_zero_through (ih hd)
      intro i hi
      have hs := prod_zero_through (x := powerSum A d a) (y := cutoff (powerSum A) d [s]) i
        (fun j hj => (high d hd j (by omega)).1)
      have ht := prod_zero_through (x := powerSum A d b) (y := cutoff (powerSum A) d [t]) i
        (fun j hj => (high d hd j (by omega)).2)
      change _ - c * (powerSum A d b * cutoff (powerSum A) d [t]).coeff i = 0
      rw [hs, ht, mul_zero, sub_zero_zero]

private theorem scaled_prepend (A : Alphabet K) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {I J : List Nat} {c : K} {b k : Nat} (P : SequenceProfile (scaledDiff A c I J) b k)
    (a : Nat) (v : Nat → Nat) (hv : ∀ d, HasXOrder (powerSum A d a) (v d))
    (hi : ∀ d, b<d → v b<v d) :
    SequenceProfile (scaledDiff A c (a::I) (a::J)) (b+1) (v b+k) := by
  apply P.step A a v hd hv hi
  · change 0-scale c 0 = 0
    rw [smul_zero, sub_zero_zero]
  · intro d
    unfold scaledDiff
    rw [cutoff_succ_cons, cutoff_succ_cons, smul_add, smul_product, increment_sub]

/-- A fixed first discrepancy of scaled cutoffs survives any common prefix
whose degree orders increase strictly. -/
theorem scaled_profile_after_prefix (A : Alphabet K)
    (domain : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (U : List Nat) (posU : ∀ u∈U, 0<u)
    {I J : List Nat} (hI : HasPositiveHead I) (hJ : HasPositiveHead J) (c : K)
    {first k : Nat} (prof : SequenceProfile (scaledDiff A c I J) first k)
    (v : Nat → Nat → Nat) (hv : ∀ u∈U, ∀ d, HasXOrder (powerSum A d u) (v u d))
    (inc : ∀ u∈U, ∀ d e, d<e → v u d<v u e) :
    zeta A (U++I)≠scale c (zeta A (U++J)) := by
  have profiles (T : List Nat) (sub : ∀ u ∈ T, u ∈ U) :
      ∃ b' k', SequenceProfile (scaledDiff A c (T++I) (T++J)) b' k' := by
    induction T with
    | nil => exact ⟨first,k,prof⟩
    | cons u T ih =>
      obtain ⟨d,l,h⟩ := ih (fun u hu => sub u (by simp [hu]))
      have hu := sub u (List.mem_cons_self ..)
      exact ⟨d+1, v u d + l, scaled_prepend A domain h u (v u) (hv u hu) (inc u hu d)⟩
  obtain ⟨d,l,h⟩ := profiles U (fun _ hu => hu)
  exact zeta_ne_scale_of_eventual_cutoff_order A c (U++I) (U++J)
    (hI.prefix U posU)
    (hJ.prefix U posU) l ⟨d,h.after⟩

/-- A scalar different from one is visible already in the constant
coefficients of the first nonempty singleton cutoffs. -/
theorem singleton_scaled_profile (A : Alphabet K) {a b : Nat} (ha : 0<a) (hb : 0<b)
    (c : K) (ne : c≠1) : SequenceProfile (scaledDiff A c [a] [b]) 1 0 := by
  constructor
  · intro d hd
    have e : d=0 := by omega
    subst d
    change (0:Series K)-scale c 0=0
    rw [smul_zero,sub_zero_zero]
  · intro d hd
    refine ⟨by omega,?_⟩
    have first (s : Nat) (hs : 0<s) : (cutoff (powerSum A) d [s]).coeff 0=1 :=
      (zeta_coefficient_stable A [] hs (by omega : 0<d)).trans (singleton_constant A s)
    change (cutoff (powerSum A) d [a]).coeff 0-c*(cutoff (powerSum A) d [b]).coeff 0 ≠ 0
    rw [first a ha,first b hb,mul_one]
    intro eq
    have h : ((1:K)-c)+c=1 := by rw [sub_eq_add_neg,add_assoc,add_comm (-c) c,add_neg,add_zero]
    rw [eq,zero_add] at h
    exact ne h

/-- The nonzero degree-one packet survives all higher outer degrees and any
common positive prefix, for arbitrary terminal entries s and t. -/
theorem double_ne_after_prefix_of_packet (A : Alphabet K)
    (domain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (U : List Nat) (posU : ∀ u ∈ U, 0<u) {a b s t k : Nat}
    (ha : 0<a) (hb : 0<b) (c : K)
    (packet : HasXOrder (powerSum A 1 a - scale c (powerSum A 1 b)) k)
    (high : ∀ d, 2≤d → ∀ i, i≤k → (powerSum A d a).coeff i=0 ∧ (powerSum A d b).coeff i=0)
    (v : Nat → Nat → Nat)
    (hv : ∀ u ∈ U, ∀ d, HasXOrder (powerSum A d u) (v u d))
    (inc : ∀ u ∈ U, ∀ d e, d<e → v u d<v u e) :
    zeta A (U++[a,s]) ≠ scale c (zeta A (U++[b,t])) := by
  exact scaled_profile_after_prefix A domain U posU (I:=[a,s]) (J:=[b,t]) ha hb c
    (double_profile A c packet high) v hv inc

/-- When the two leading degrees already differ, monotonicity proves the local
packet and higher-degree bound directly. -/
theorem double_ne_of_distinct_degree_one_orders (A : Alphabet K)
    (domain : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (U : List Nat) (posU : ∀ u ∈ U, 0<u) {a b s t : Nat} (ha : 0<a) (hb : 0<b)
    {c : K} (hc : c≠0) (v : Nat → Nat → Nat)
    (hv : ∀ u, 0<u → ∀ d, HasXOrder (powerSum A d u) (v u d))
    (inc : ∀ u, 0<u → ∀ d e, d<e → v u d<v u e) (hne : v a 1 ≠ v b 1) :
    zeta A (U++[a,s]) ≠ scale c (zeta A (U++[b,t])) := by
  let k := min (v a 1) (v b 1)
  have ka : k ≤ v a 1 := Nat.min_le_left _ _
  have kb : k ≤ v b 1 := Nat.min_le_right _ _
  have high (d : Nat) (hd : 2≤d) (n : Nat) (hn : n≤k) :
      (powerSum A d a).coeff n=0 ∧ (powerSum A d b).coeff n=0 :=
    ⟨(hv a ha d).1 n (by have := inc a ha 1 d (by omega); omega),
     (hv b hb d).1 n (by have := inc b hb 1 d (by omega); omega)⟩
  have packet : HasXOrder (powerSum A 1 a - scale c (powerSum A 1 b)) k := by
    constructor
    · intro n hn
      change (powerSum A 1 a).coeff n - c*(powerSum A 1 b).coeff n = 0
      rw [(hv a ha 1).1 n (by omega), (hv b hb 1).1 n (by omega), mul_zero, sub_zero_zero]
    · change (powerSum A 1 a).coeff k - c*(powerSum A 1 b).coeff k ≠ 0
      intro eh
      have eqSub (x y : K) (h : x-y=0) : x=y := by
        have h' : x-y+y=x := by
          rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]
        simpa [h, zero_add] using h'.symm
      have eq := eqSub _ _ eh
      by_cases lt : v a 1 < v b 1
      · have hka : k=v a 1 := Nat.min_eq_left (by omega)
        rw [hka, (hv b hb 1).1 _ lt, mul_zero] at eq
        exact (hv a ha 1).2 eq
      · have hkb : k=v b 1 := Nat.min_eq_right (by omega)
        rw [hkb, (hv a ha 1).1 _ (by omega)] at eq
        exact domain _ _ hc (hv b hb 1).2 eq.symm
  exact double_ne_after_prefix_of_packet A domain U posU ha hb c packet high v
    (fun u hu => hv u (posU u hu)) (fun u hu => inc u (posU u hu))

theorem singleton_profile_of_packet (A : Alphabet K) {a b k : Nat}
    (packet : HasXOrder (powerSum A 1 a-powerSum A 1 b) k)
    (high : ∀ d, 2≤d → ∀ i, i≤k → (powerSum A d a).coeff i=0 ∧ (powerSum A d b).coeff i=0) :
    CutoffProfile A [a] [b] 2 k := by
  have atOne (u : Nat) : cutoff (powerSum A) 1 [u]=1 := by
    change 0+powerSum A 0 u * 1 = _
    rw [Carlitz.powerSum_zero,mul_one,zero_add]
  have self_sub (x : Series K) : x-x=0 := by rw [sub_eq_add_neg,add_neg]
  have step (d : Nat) :
      cutoffDifference A [a] [b] (d+1) =
        cutoffDifference A [a] [b] d + (powerSum A d a-powerSum A d b) := by
    unfold cutoffDifference
    rw [cutoff_succ_cons,cutoff_succ_cons]
    change (_ + _ * (1:Series K))-(_ + _ * 1)=_
    rw [mul_one,mul_one]
    simpa only [mul_comm (1:Series K),mul_one] using
      increment_sub (cutoff (powerSum A) d [a]) (cutoff (powerSum A) d [b]) (1:Series K)
        (powerSum A d a) (powerSum A d b)
  have early (d : Nat) (hd : d<2) : cutoffDifference A [a] [b] d=0 := by
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · exact self_sub 0
    · unfold cutoffDifference
      rw [atOne,atOne,self_sub]
  refine ⟨early,?_⟩
  intro D hD
  induction D with
  | zero => omega
  | succ d ih =>
    rw [step]
    by_cases hd : d=1
    · subst d; rw [early 1 (by decide),zero_add]; exact packet
    · apply hasXOrder_add_of_zero_through (ih (by omega))
      intro i hi
      obtain ⟨ha,hb⟩ := high d (by omega) i hi
      change (powerSum A d a).coeff i-(powerSum A d b).coeff i=0
      rw [ha,hb,sub_eq_add_neg,add_neg]

end MZV.Thakur
