import PacketHigher
import FieldCharacteristic
import PacketCoefficientData

namespace MZV.Joint

open Thakur CutoffRing Packets PacketCoefficients FieldMoments WordCuts
variable {K : Type u} [CutoffRing K]

private theorem size_gt_one {p f : Nat} (hp : 1<p) (hf : 0<f) : 1<p^f := by
  simpa using Nat.pow_lt_pow_of_lt hp hf

theorem finite_field_packet_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K) :
    PacketBound A (degreeOrder A hOne hd) := by
  have hq : 1<A.elems.length := size ▸ size_gt_one hp.1 hf
  have ch := characteristic_of_prime_power A hOne hd hp size
  have D := degree_data A hp.1 hq ch hOne hd
  rw [size] at D
  intro a b ha hb ne eq c hc
  exact packetBound_of_degreeData hp.1 hf D hOne hd ha hb ne eq c hc

theorem finite_field_uniform_packet (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a b : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) (c : K) (hc : c≠0) :
    ∃ k, HasXOrder (powerSum A 1 a-scale c (powerSum A 1 b)) k ∧
      ∀ d, 2≤d → ∀ i, i≤k → (powerSum A d a).coeff i=0 ∧ (powerSum A d b).coeff i=0 := by
  have hq : 1<A.elems.length := size ▸ size_gt_one hp.1 hf
  have ch := characteristic_of_prime_power A hOne hd hp size
  have D := degree_data A hp.1 hq ch hOne hd
  have H : HigherDegreeData A p A.elems.length := fun _ hs _ hh _ hn =>
    two_packets_of_higher A hp.1 hq ch hOne hd hs hh hn
  rw [size] at D H
  exact uniform_packet hp.1 hf D H hOne hd ha hb hne c hc

private theorem scale_one_series (g : Series K) : scale 1 g = g := by
  apply Series.ext
  funext n
  change 1*g.coeff n = g.coeff n
  rw [mul_comm,mul_one]

/-- Two actual depth-one Thakur values are proportional precisely in the trivial case. -/
theorem finite_field_thakur_singletons (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a b : Nat} (ha : 0<a) (hb : 0<b) (c : K) :
    zeta A [a] = scale c (zeta A [b]) ↔ a=b ∧ c=1 := by
  constructor
  · intro h
    have e := proportional_singletons_scalar A a b c h
    subst c
    refine ⟨?_,rfl⟩
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,ord,high⟩ := finite_field_uniform_packet A hp hf size hOne hd ha hb ne 1 hOne
    rw [scale_one_series] at ord h
    have prof := singleton_profile_of_packet A ord high
    exact zeta_ne_after_every_prefix prof ha hb [] (by simp) hd (fun _ _ => 0)
      (by simp) (by simp) h
  · rintro ⟨rfl,rfl⟩
    exact (scale_one_series _).symm

/-- Different leading entries distinguish actual double values without a weight assumption. -/
theorem finite_field_thakur_unequal_heads (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a b s t : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) (c : K) (hc : c≠0) :
    zeta A [a,s] ≠ scale c (zeta A [b,t]) := by
  obtain ⟨k,hk,high⟩ := finite_field_uniform_packet A hp hf size hOne hd ha hb hne c hc
  exact double_ne_after_prefix_of_packet A hd [] (by simp) ha hb c hk high
    (fun _ _ => 0) (by simp) (by simp)

/-- The leading coefficient of every double is the leading coefficient of its
degree-one head factor. Later head factors cannot contribute at this order. -/
theorem finite_field_thakur_double_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a : Nat} (ha : 0<a) (s : Nat) : HasXOrder (zeta A [a,s]) (degreeOrder A hOne hd a 1) := by
  let v := degreeOrder A hOne hd a 1
  have hq : 1<A.elems.length := size ▸ size_gt_one hp.1 hf
  have ch := characteristic_of_prime_power A hOne hd hp size
  have D := degree_data A hp.1 hq ch hOne hd
  have ord := degreeOrder_spec A hOne hd ha 1
  have high (d : Nat) (hh : 2≤d) (i : Nat) (hi : i≤v) : (powerSum A d a).coeff i=0 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨xs,ys,nx,_,fit,lt⟩ := two_packets_of_higher A hp.1 hq ch hOne hd ha hh hn
    exact (Nat.not_lt_of_ge hi) (degree_one_first D ha ord xs ys nx fit lt)
  have cut (d : Nat) (hh : 2≤d) (i : Nat) (hi : i≤v) :
      (cutoff (powerSum A) d [a,s]).coeff i = (powerSum A 1 a).coeff i := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases e : d=1
      · subst d; rw [double_cutoff_two]
      · have hh' : 2≤d := by omega
        rw [cutoff_succ_cons]
        change _ + (powerSum A d a * cutoff (powerSum A) d [s]).coeff i = _
        rw [Carlitz.mul_coeff_zero_of_left (fun j hj => high d hh' j (by omega)),add_zero,ih hh']
  have lead (i : Nat) (hi : i≤v) : (zeta A [a,s]).coeff i = (powerSum A 1 a).coeff i := by
    rw [←zeta_coefficient_stable A (D:=i+2) [s] ha (by omega)]
    exact cut _ (by omega) i hi
  exact ⟨fun i hi => (lead i (Nat.le_of_lt hi)).trans (ord.1 i hi),
    fun e => ord.2 ((lead v (Nat.le_refl _)).symm.trans e)⟩

theorem finite_field_equal_weight_doubles (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a b s t : Nat} (ha : 0<a) (hb : 0<b) (wt : a+s=b+t) (c : K) (hc : c≠0) :
    zeta A [a,s] = scale c (zeta A [b,t]) ↔ a=b ∧ s=t ∧ c=1 := by
  constructor
  · intro rel
    have ab : a=b := Classical.byContradiction (fun ne =>
      finite_field_thakur_unequal_heads A hp hf size hOne hd ha hb ne c hc rel)
    subst b
    have st : s=t := by omega
    subst t
    exact ⟨rfl,rfl,scalar_eq_one_of_self_scale A [a,s] c _ hd
      (finite_field_thakur_double_order A hp hf size hOne hd ha s).2 rel⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact (scale_one_series _).symm

/-- The joint reduction over an actual finite field; the packet input is proved above. -/
theorem joint_separation_over_finite_field (A : Alphabet K) {p f : Nat}
    (hp : PrimeBase p) (hf : 0<f) (size : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : DomainLaw K) (growth : DegreeGrowth A hOne hd)
    (Z : CutData (zeta A)) (long : LongerThakurTails A Z)
    (L : CutData (Carlitz.li (K := K) A.elems.length))
    {Euler : Word → Prop} (bounds : Carlitz.FamilyDegreeBounds p A.elems.length Euler)
    (family_euler : ∀ {i n : Nat} {E : Word}, Carlitz.Family p A.elems.length i n E → Euler E)
    (gauge : Carlitz.ShortestGaugeBounds p A.elems.length Euler L.hidden)
    (chart : CarlitzChart p A.elems.length L) :
    Separation (zeta A) ∧ Separation (Carlitz.li (K := K) A.elems.length) :=
  joint_separation_of_chart_inputs A hp.1 (size ▸ size_gt_one hp.1 hf) size hOne hd growth Z
    (finite_field_packet_bound A hp hf size hOne hd) long L bounds family_euler gauge chart

end MZV.Joint
