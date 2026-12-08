import OrderCancel
import CarlitzSeries
import BinaryField

/-! Nonvanishing of every positive degree power sum by clearing polynomial
denominators in x = 1/θ. The distinguished monic θ^d has denominator 1,
whereas all other normalized reciprocal powers are proper fractions in x. -/

namespace MZV.Thakur
namespace PowerSumDegree

open CutoffRing

variable {K : Type u} [CutoffRing K]

private abbrev Domain (K : Type u) [CutoffRing K] := ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0

private def Top (f : Series K) (d : Nat) : Prop :=
  (∀ n, d < n → f.coeff n = 0) ∧ f.coeff d ≠ 0

private theorem below_one (n : Nat) (f : Fin n → K) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 0) : sumBelow n f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      rw [sumBelow]
      have hz (m : Nat) (g : Fin m → K) (hg : ∀ j, g j=0) : sumBelow m g = 0 := by
        induction m with
        | zero => rfl
        | succ m ih => rw [sumBelow, hg, ih _ (fun j => hg j.succ), add_zero]
      rw [hz _ _ (fun j => h j.succ (Fin.succ_ne_zero j)), add_zero]
    · intro h
      rw [sumBelow, h 0 (Ne.symm (Fin.succ_ne_zero j)), zero_add]
      exact ih _ j (fun k hk => h k.succ (fun heq => hk (Fin.succ_inj.mp heq)))

private theorem below_zero (n : Nat) (f : Fin n → K) (h : ∀ i, f i=0) :
    sumBelow n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, h, ih _ (fun j => h j.succ), add_zero]

private theorem prod_bounded {a b : Series K} {i j n : Nat}
    (ha : ∀ k, i < k → a.coeff k = 0) (hb : ∀ k, j ≤ k → b.coeff k = 0)
    (hn : i+j ≤ n) : (a*b).coeff n = 0 := by
  apply below_zero
  intro m
  by_cases hm : i < m.val
  · rw [ha _ hm, zero_mul]
  · rw [hb _ (by omega), mul_zero]

private theorem top_mul (domain : Domain K) {a b : Series K} {i j : Nat}
    (ha : Top a i) (hb : Top b j) : Top (a*b) (i+j) := by
  constructor
  · intro n hn
    apply prod_bounded (j := j+1) ha.1 (fun k hk => hb.1 k (by omega)) (by omega)
  · let t : Fin (i+j+1) := ⟨i,by omega⟩
    change sumBelow (i+j+1) (fun m => a.coeff m.val * b.coeff (i+j-m.val)) ≠ 0
    have hz (m : Fin (i+j+1)) (hm : m ≠ t) :
        a.coeff m.val * b.coeff (i+j-m.val) = 0 := by
      have hne : m.val ≠ i := fun h => hm (Fin.ext h)
      by_cases h : m.val < i
      · rw [hb.1 _ (by omega), mul_zero]
      · rw [ha.1 _ (by omega), zero_mul]
    rw [below_one _ _ t hz]
    change a.coeff i * b.coeff (i+j-i) ≠ 0
    rw [Nat.add_sub_cancel_left]
    exact domain _ _ ha.2 hb.2

theorem product_top_nonzero (hd : ∀ x y:K,x≠0→y≠0→x*y≠0) {a b : Series K} {i j : Nat}
    (ba : ∀k,i<k→a.coeff k=0) (na : a.coeff i≠0) (bb : ∀k,j<k→b.coeff k=0) (nb : b.coeff j≠0) :
    (a*b).coeff (i+j)≠0 := (top_mul hd ⟨ba,na⟩ ⟨bb,nb⟩).2

private theorem top_one (hOne : (1:K) ≠ 0) : Top (1:Series K) 0 :=
  ⟨fun n hn => by change (if n=0 then 1 else 0) = (0:K); rw [if_neg (by omega)], hOne⟩

private theorem top_pow (hOne : (1:K) ≠ 0) (domain : Domain K) {a : Series K}
    {i : Nat} (h : Top a i) (s : Nat) : Top (seriesPow a s) (i*s) := by
  induction s with
  | zero => simpa only [seriesPow, Nat.mul_zero] using top_one hOne
  | succ s ih => simpa only [seriesPow, Nat.mul_succ, Nat.add_comm] using top_mul domain h ih

private theorem top_of_bounded (a : Series K) (b : Nat)
    (hc : a.coeff 0 ≠ 0) (hb : ∀ n, b < n → a.coeff n = 0) : ∃ i, Top a i := by
  induction b with
  | zero => exact ⟨0,hb,hc⟩
  | succ b ih =>
    by_cases h : a.coeff (b+1) = 0
    · apply ih
      intro n hn
      by_cases he : n=b+1
      · simpa [he] using h
      · exact hb n (by omega)
    · exact ⟨b+1,hb,h⟩

private theorem den_top (hOne : (1:K) ≠ 0) (a : List K) (h : a ≠ List.replicate a.length 0) :
    ∃ i, 0 < i ∧ Top (denominator a) i := by
  have hb (n : Nat) (hn : a.length < n) : (denominator a).coeff n = 0 := by
    cases n with
    | zero => omega
    | succ j =>
      change a[j]?.getD 0 = 0
      rw [List.getElem?_eq_none (by omega)]
      rfl
  obtain ⟨i,hi⟩ := top_of_bounded (denominator a) a.length hOne hb
  refine ⟨i,?_,hi⟩
  cases i with
  | succ => omega
  | zero =>
    exfalso
    apply h
    apply List.ext_getElem
    · simp
    · intro n hn _
      have hc := hi.1 (n+1) (by omega)
      change a[n]?.getD 0 = 0 at hc
      simpa [List.getElem?_eq_getElem hn] using hc

private theorem pow_inverse (a : List K) (s : Nat) :
    seriesPow (denominator a) s * seriesPow (⟨inverseCoeff a⟩ : Series K) s = 1 := by
  induction s with
  | zero => exact mul_one _
  | succ s ih =>
    simp only [seriesPow]
    letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
    calc
      _ = (denominator a * (⟨inverseCoeff a⟩ : Series K)) *
          (seriesPow (denominator a) s * seriesPow (⟨inverseCoeff a⟩ : Series K) s) := by ac_rfl
      _ = 1 := by rw [ih, denominator_mul_inverse, mul_one]

/-- A rational function with numerator degree strictly below its denominator degree. -/
private def Proper (f : Series K) : Prop :=
  ∃ d k, Top d k ∧ ∀ n, k ≤ n → (d*f).coeff n = 0

private theorem proper_zero (hOne : (1:K) ≠ 0) : Proper (0:Series K) :=
  ⟨1,0,top_one hOne,fun _ _ => by rw [mul_zero]; rfl⟩

private theorem proper_inverse (hOne : (1:K) ≠ 0) (domain : Domain K)
    (a : List K) (h : a ≠ List.replicate a.length 0) {s : Nat} (hs : 0 < s) :
    Proper (seriesPow (⟨inverseCoeff a⟩ : Series K) s) := by
  obtain ⟨i,hi,ht⟩ := den_top hOne a h
  refine ⟨_,i*s,top_pow hOne domain ht s,?_⟩
  intro n hn
  rw [pow_inverse]
  change (if n=0 then 1 else 0) = (0:K)
  have hp := Nat.mul_pos hi hs
  rw [if_neg (by omega)]

private theorem proper_add (domain : Domain K) {a b : Series K} (ha : Proper a) (hb : Proper b) :
    Proper (a+b) := by
  obtain ⟨d,i,di,hi⟩ := ha
  obtain ⟨e,j,ej,hj⟩ := hb
  refine ⟨d*e,i+j,top_mul domain di ej,?_⟩
  intro n hn
  rw [mul_add, mul_assoc d e b, mul_comm d e, mul_assoc e d a]
  change (e*(d*a)).coeff n + (d*(e*b)).coeff n = 0
  rw [prod_bounded ej.1 hi (by omega), prod_bounded di.1 hj hn, add_zero]

private theorem one_add_proper_ne_zero {a : Series K} (ha : Proper a) : 1+a ≠ 0 := by
  obtain ⟨d,i,di,hi⟩ := ha
  intro h
  have he := congrArg (fun f : Series K => (d*f).coeff i) h
  change (d*(1+a)).coeff i = (d*0).coeff i at he
  rw [mul_add, mul_one, mul_zero] at he
  change d.coeff i + (d*a).coeff i = 0 at he
  rw [hi i (Nat.le_refl _), add_zero] at he
  exact di.2 he


private def unitPower (a : List K) (s : Nat) : Series K :=
  seriesPow ⟨inverseCoeff a⟩ s

private theorem unitPower_zero_tuple (d s : Nat) :
    unitPower (List.replicate d (0 : K)) s = 1 := by
  have hden : denominator (List.replicate d (0 : K)) = 1 := by
    apply Series.ext
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change ((List.replicate d (0:K))[n]?).getD 0 = 0
      by_cases hn : n < d
      · simp [List.getElem?_replicate, hn]
      · simp [List.getElem?_replicate, hn]
  have hinv := denominator_mul_inverse (List.replicate d (0:K))
  rw [hden, mul_comm, mul_one] at hinv
  unfold unitPower
  rw [hinv]
  induction s with
  | zero => rfl
  | succ s ih => rw [seriesPow, ih, mul_one]

private def normalizedSum (s : Nat) (as : List (List K)) : Series K :=
  seriesSum (as.map (fun a => unitPower a s))

private theorem proper_sum (hOne : (1:K) ≠ 0) (domain : Domain K) {s : Nat} (hs : 0 < s)
    (as : List (List K)) (h : ∀ a ∈ as, a ≠ List.replicate a.length 0) :
    Proper (normalizedSum s as) := by
  induction as with
  | nil => exact proper_zero hOne
  | cons a as ih =>
    exact proper_add domain (proper_inverse hOne domain a (h a (by simp)) hs)
      (ih (fun b hb => h b (by simp [hb])))

private theorem split_sum (hOne : (1:K) ≠ 0) (domain : Domain K) {s d : Nat} (hs : 0 < s)
    (as : List (List K)) (hl : ∀ a ∈ as, a.length = d) (hd : as.Nodup)
    (hm : List.replicate d 0 ∈ as) :
    ∃ f, Proper f ∧ normalizedSum s as = 1+f := by
  induction as with
  | nil => simp at hm
  | cons a as ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp hd
    have lenas (b : List K) (hb : b ∈ as) := hl b (by simp [hb])
    by_cases h : a = List.replicate d 0
    · refine ⟨normalizedSum s as, proper_sum hOne domain hs as ?_, ?_⟩
      · intro b hb he
        rw [lenas b hb, ← h] at he
        exact hn (he ▸ hb)
      · change unitPower a s + _ = _
        rw [h, unitPower_zero_tuple]
        rfl
    · have habs : a ≠ List.replicate a.length 0 := by simpa [hl a (by simp)] using h
      have htail : List.replicate d 0 ∈ as := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
      obtain ⟨f,hf,he⟩ := ih lenas nd htail
      refine ⟨unitPower a s + f, proper_add domain (proper_inverse hOne domain a habs hs) hf, ?_⟩
      change unitPower a s + normalizedSum s as = 1+(unitPower a s + f)
      rw [he, ← add_assoc, add_comm (unitPower a s) 1, add_assoc]

private theorem shifted_sum (s d n : Nat) (as : List (List K)) (hl : ∀ a ∈ as, a.length = d) :
    (seriesSum (as.map (fun a => reciprocalPower a s))).coeff (d*s+n) =
    (normalizedSum s as).coeff n := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change (reciprocalPower a s).coeff (d*s+n) +
      (seriesSum (as.map (fun b => reciprocalPower b s))).coeff (d*s+n) =
      (unitPower a s).coeff n + (normalizedSum s as).coeff n
    rw [ih (fun b hb => hl b (by simp [hb]))]
    simp [reciprocalPower, unitPower, hl a (by simp), Nat.add_sub_cancel_left]

/-- Every positive power sum over monics of a fixed degree is nonzero.
The all-zero coefficient tuple contributes 1 after the common shift; all
other normalized terms have strictly negative degree at x = infinity. -/
theorem powerSum_ne_zero (A : Alphabet K) (hOne : (1:K) ≠ 0)
    (domain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (d : Nat) {s : Nat} (hs : 0 < s) :
    powerSum A d s ≠ 0 := by
  have hlen (a : List K) (ha : a ∈ monics A d) := (mem_monics A d a).mp ha
  have hmem : List.replicate d 0 ∈ monics A d := (mem_monics A d _).mpr (List.length_replicate ..)
  obtain ⟨f,hp,h⟩ := split_sum hOne domain hs (monics A d) hlen (monics_nodup A d) hmem
  intro hz
  apply one_add_proper_ne_zero hp
  rw [← h]
  apply Series.ext
  funext n
  rw [← shifted_sum s d n _ hlen]
  exact congrArg (fun g : Series K => g.coeff (d*s+n)) hz

theorem powerSum_has_order (A : Alphabet K) (hOne : (1:K) ≠ 0)
    (domain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (d : Nat) {s : Nat} (hs : 0 < s) :
    ∃ k, HasXOrder (powerSum A d s) k :=
  exists_hasXOrder (powerSum_ne_zero A hOne domain d hs)


private theorem normalized_product (A : Alphabet K) (d s : Nat) :
    powerSum A d s = Carlitz.monomial (d*s) (1:K) * normalizedSum s (monics A d) := by
  apply Series.ext
  funext n
  rw [Carlitz.monomial_mul_coeff]
  by_cases h : d*s ≤ n
  · rw [if_pos h, mul_comm (1:K), mul_one]
    have hn := shifted_sum s d (n-d*s) (monics A d) (fun a ha => (mem_monics A d a).mp ha)
    rw [Nat.add_sub_of_le h] at hn
    exact hn
  · simpa [h] using powerSum_low A d s n (by omega)

private theorem top_monomial (j : Nat) (c : K) (hc : c≠0) : Top (Carlitz.monomial j c) j := by
  exact ⟨fun n hn => if_neg (by omega), by simpa [Carlitz.monomial] using hc⟩

private theorem top_unique {F : Series K} {i j : Nat} (hi : Top F i) (hj : Top F j) : i=j := by
  have e : ¬i<j := fun h => hj.2 (hi.1 _ h)
  have f : ¬j<i := fun h => hi.2 (hj.1 _ h)
  omega

/-- After clearing denominators, S_d(s) has numerator degree exceeding
the denominator degree by exactly ds, measured as a rational function in x. -/
private theorem numerator_degree (A : Alphabet K) (hOne : (1:K)≠0) (domain : Domain K)
    (d : Nat) {s : Nat} (hs : 0<s) :
    ∃ D k, Top D k ∧ Top (D*powerSum A d s) (k+d*s) := by
  have len (a : List K) (ha : a ∈ monics A d) := (mem_monics A d a).mp ha
  have mem : List.replicate d 0 ∈ monics A d := (mem_monics A d _).mpr (List.length_replicate ..)
  obtain ⟨g,⟨D,k,hd,hg⟩,eq⟩ := split_sum hOne domain hs (monics A d) len (monics_nodup A d) mem
  have hnum : Top (D*normalizedSum s (monics A d)) k := by
    rw [eq, mul_add, mul_one]
    constructor
    · intro n hn
      change D.coeff n + (D*g).coeff n = 0
      rw [hd.1 _ hn, hg _ (by omega), add_zero]
    · change D.coeff k+(D*g).coeff k ≠ 0
      rw [hg _ (Nat.le_refl _), add_zero]
      exact hd.2
  refine ⟨D,k,hd,?_⟩
  rw [normalized_product, ← mul_assoc, mul_comm D (Carlitz.monomial ..), mul_assoc,
    Nat.add_comm k]
  exact top_mul domain (top_monomial _ _ hOne) hnum

/-- Distinct positive weights give nonproportional actual finite monic
power sums in every fixed positive degree, over any coefficient domain.
This proves that the first distinguishing coefficient exists even when the
leading orders coincide. -/
theorem powerSum_projective_weight (A : Alphabet K) (hOne : (1:K)≠0)
    (domain : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {d a b : Nat} (hd : 0<d) (ha : 0<a) (hb : 0<b) {c : K} (hc : c≠0)
    (h : powerSum A d a = scale c (powerSum A d b)) : a=b := by
  obtain ⟨L,i,hL,ha'⟩ := numerator_degree A hOne domain d ha
  obtain ⟨R,j,hR,hb'⟩ := numerator_degree A hOne domain d hb
  let X := powerSum A d a
  let Y := powerSum A d b
  let C := Carlitz.monomial 0 c
  have e : X=C*Y := by
    rw [show X = scale c Y from h]
    apply Series.ext
    funext n
    simp [C, Carlitz.monomial_mul_coeff, scale]
  have h₁ : Top (R*(L*X)) (j+(i+d*a)) := top_mul domain hR ha'
  have h₂ : Top (C*(L*(R*Y))) (0+(i+(j+d*b))) := top_mul domain (top_monomial _ _ hc)
    (top_mul domain hL hb')
  letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
  have he : R*(L*X) = C*(L*(R*Y)) := by rw [e]; ac_rfl
  rw [he] at h₁
  have hk := top_unique h₁ h₂
  exact Nat.eq_of_mul_eq_mul_left hd (by omega)

theorem powerSum_discrepancy_order (A : Alphabet K) (hOne : (1:K)≠0)
    (domain : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {d a b : Nat} (hd : 0<d) (ha : 0<a) (hb : 0<b) (hn : a≠b) {c : K} (hc : c≠0) :
    ∃ k, HasXOrder (powerSum A d a - scale c (powerSum A d b)) k := by
  apply exists_hasXOrder
  intro h
  have cancel {x y : Series K} (hx : x-y=0) : x=y := by
    have hr : x-y+y=x := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]
    simpa [hx,zero_add] using hr.symm
  exact hn (powerSum_projective_weight A hOne domain hd ha hb hc (cancel h))


private abbrev Bin := Series (Fin 2)

private def binDen : Bin := denominator [1]

private theorem binDen_top : Top binDen 1 := by
  constructor
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => rfl
  · decide

private theorem pow_add {F : Series K} (a b : Nat) :
    seriesPow F (a+b) = seriesPow F a * seriesPow F b := by
  induction a with
  | zero => simp only [Nat.zero_add,seriesPow,mul_comm (1:Series K),mul_one]
  | succ a ih =>
    rw [Nat.succ_add, seriesPow, ih, ← mul_assoc]
    rfl

private theorem bin_normalized (s : Nat) :
    normalizedSum s (monics Binary.alphabet 1) = 1 + unitPower ([1] : List (Fin 2)) s := by
  change unitPower ([0] : List (Fin 2)) s + (unitPower [1] s + 0) = _
  rw [add_zero]
  exact congrArg (fun x : Bin => x+unitPower [1] s) (unitPower_zero_tuple 1 s)

private theorem top_add_lower {F G : Series K} {i j : Nat}
    (hf : Top F i) (hg : Top G j) (hji : j<i) : Top (F+G) i := by
  constructor
  · intro n hn
    change F.coeff n+G.coeff n=0
    rw [hf.1 _ hn, hg.1 _ (by omega), add_zero]
  · change F.coeff i + G.coeff i ≠ 0
    rw [hg.1 _ hji, add_zero]
    exact hf.2

private theorem top_cleared_binary {s M : Nat} (hs : 0<s) (hM : s≤M) :
    Top (seriesPow binDen M * powerSum Binary.alphabet 1 s) (M+s) := by
  have h1 : (1:Fin 2)≠0 := by decide
  have dom : Domain (Fin 2) := by decide
  have ht (r : Nat) : Top (seriesPow binDen r) r := by
    simpa using top_pow h1 dom binDen_top r
  have he : seriesPow binDen M * unitPower ([1] : List (Fin 2)) s = seriesPow binDen (M-s) := by
    calc
      _ = (seriesPow binDen (M-s) * seriesPow binDen s) * unitPower [1] s := by
        rw [← pow_add, Nat.sub_add_cancel hM]
      _ = _ := by rw [mul_assoc, show seriesPow binDen s * unitPower [1] s = 1 from pow_inverse [1] s, mul_one]
  rw [normalized_product, bin_normalized, Nat.one_mul, ← mul_assoc,
    mul_comm (seriesPow binDen M) (Carlitz.monomial s 1), mul_assoc, mul_add, mul_one, he,
    Nat.add_comm M s]
  exact top_mul dom (top_monomial _ _ h1) (top_add_lower (ht M) (ht _) (by omega))

/-- Clearing the common unit denominator (1+x)^max(a,b) bounds the first
distinguishing coefficient of the two binary degree-one power sums. -/
theorem binary_degree_one_witness {a b : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) :
    ∃ n, n ≤ 2*max a b ∧ (powerSum Binary.alphabet 1 a).coeff n ≠ (powerSum Binary.alphabet 1 b).coeff n := by
  let M := max a b
  let D := seriesPow binDen M
  have ma : a≤M := Nat.le_max_left .. 
  have mb : b≤M := Nat.le_max_right ..
  have ta := top_cleared_binary ha ma
  have tb := top_cleared_binary hb mb
  apply Classical.byContradiction
  intro hn
  have low (n : Nat) (h : n≤2*M) : (powerSum Binary.alphabet 1 a).coeff n =
      (powerSum Binary.alphabet 1 b).coeff n := Classical.byContradiction (fun ne => hn ⟨n,h,ne⟩)
  have eq : D*powerSum Binary.alphabet 1 a = D*powerSum Binary.alphabet 1 b := by
    apply Series.ext
    funext n
    by_cases h : n≤2*M
    · change sumBelow (K := Fin 2) (n+1) (fun i => D.coeff i.val * (powerSum Binary.alphabet 1 a).coeff (n-i.val)) =
        sumBelow (n+1) (fun i => D.coeff i.val * (powerSum Binary.alphabet 1 b).coeff (n-i.val))
      congr 1
      funext i
      change D.coeff i.val * (powerSum Binary.alphabet 1 a).coeff (n-i.val) =
        D.coeff i.val * (powerSum Binary.alphabet 1 b).coeff (n-i.val)
      rw [low _ (by omega)]
    · exact (ta.1 _ (by omega)).trans (tb.1 _ (by omega)).symm
  change Top (D*powerSum Binary.alphabet 1 a) (M+a) at ta
  rw [eq] at ta
  have hh := top_unique ta tb
  omega

end PowerSumDegree
end MZV.Thakur
