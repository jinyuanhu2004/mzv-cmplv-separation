import ThakurFrobeniusRational

namespace MZV.Thakur.FrobeniusDescent
open CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical CarlitzSubspace
open FieldMoments FiniteFieldAverage CarlitzInterpolation Joint WordCuts
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
variable {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "S" => Series K
local notation "q₀" => A.elems.length

include one hd hp size in
private theorem sum_power (j : Nat) (F : Nat→S) (n : Nat) :
    degreeSum (fun i=>powK (F i) (p^j)) n=powK (degreeSum F n) (p^j) := by
  have ch:=characteristic_of_prime_power A one hd hp size
  induction n with
  | zero=>exact (pow_zero_base (Nat.pow_pos (by have:=hp.1;omega))).symm
  | succ n ih=>rw [degreeSum,degreeSum,ih,FieldFrobenius.pow_add_prime_power hp.1
      (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain hd)]

theorem scaled_sum (d : Nat) (w : Word) : (w.map (d*·)).sum=d*w.sum := by
  induction w with
  | nil=>simp
  | cons a w ih=>simp [ih,Nat.mul_add]

include one hd hp size
theorem cutoff_frobenius (w : Word) (n j : Nat) :
    cutoff (powerSum A) n (w.map (p^j*·))=powK (cutoff (powerSum A) n w) (p^j) := by
  induction w generalizing n with
  | nil=>exact (pow_one_base _).symm
  | cons a t ih=>
    induction n with
    | zero=>exact (pow_zero_base (Nat.pow_pos (by have:=hp.1;omega))).symm
    | succ n prev=>
      have pp : powerSum A n (p^j*a)=powK (powerSum A n a) (p^j) := by
        rw [Nat.mul_comm];exact powerSum_scale_prime_power A one hd hp size n a j
      simp only [List.map_cons,cutoff_succ_cons] at prev ⊢
      rw [prev,pp,ih,←pow_mul]
      exact (FieldFrobenius.pow_add_prime_power hp.1
        (FieldFrobenius.series_characteristic (characteristic_of_prime_power A one hd hp size)) (FieldFrobenius.series_domain hd) _ _ _).symm

theorem word_frobenius (w : Word) (pos : Positive w) (j : Nat) :
    zeta A (w.map (p^j*·))=powK (zeta A w) (p^j) := by
  cases w with
  | nil=>exact (pow_one_base _).symm
  | cons a t=>
    apply Series.ext;funext n
    have eq:=congrArg (fun z:S=>z.coeff n) (cutoff_frobenius A one hd hp size (a::t) (n+1) j)
    change (cutoff (powerSum A) (n+1) ((a::t).map (p^j*·))).coeff n=_
    apply eq.trans
    apply close_power (m:=n) _ _ n (Nat.le_refl n)
    exact fun i hi=>zeta_coefficient_stable A t (pos a (by simp)) (by omega)

theorem inclusive_frobenius (P : Word) (n j : Nat) :
    Weak.inclusive A n (P.map (p^j*·))=powK (Weak.inclusive A n P) (p^j) := by
  have d (w : Word) (D : Nat) : Weak.descending A D (w.map (p^j*·))=powK (Weak.descending A D w) (p^j) := by
    induction w generalizing D with
    | nil=>exact (pow_one_base _).symm
    | cons a t ih=>
      simp only [List.map_cons,Weak.descending]
      rw [←sum_power A one hd hp size]
      apply PacketCoefficients.degree_eq
      intro i _;rw [ih,pow_mul,Nat.mul_comm (p^j) a,powerSum_scale_prime_power A one hd hp size]
  simpa only [Weak.inclusive,List.map_reverse] using d P.reverse n

include hq
omit one hd hp [CutoffRing K] in
private theorem even_factor (j w : Nat) : q₀-1∣p^j*w ↔ q₀-1∣w := by
  rw [←Nat.gcd_eq_left_iff_dvd, Nat.gcd_mul_right_right_of_gcd_eq_one (Carlitz.scale_coprime hq size j),Nat.gcd_eq_left_iff_dvd]

omit one hd hp size [CutoffRing K] in
private theorem scaled_exp (j w : Nat) (div : q₀-1∣w) :
    p^j*w/(q₀-1)=(w/(q₀-1))*p^j := by
  obtain ⟨k,rfl⟩:=div
  rw [Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by omega : 0<q₀-1),Nat.mul_div_cancel_left _ (by omega : 0<q₀-1),Nat.mul_comm]

private theorem period_power (w j : Nat) (x : S) :
    (q₀-1∣p^j*w ∧ Geometric.RationalMultiple (powK x (p^j)) (seriesPow (li q₀ [q₀-1]) (p^j*w/(q₀-1)))) ↔
    (q₀-1∣w ∧ Geometric.RationalMultiple x (seriesPow (li q₀ [q₀-1]) (w/(q₀-1)))) := by
  rw [even_factor A size hq]
  by_cases div : q₀-1∣w
  · rw [scaled_exp A hq j w div,series_pow,←pow_iters,series_pow]
    exact and_congr_right (fun _=>multiple_prime_power A one hd hp size hq j)
  · simp [div]

theorem eulerian_frobenius (w : Word) (pos : Positive w) (j : Nat) :
    Weak.Eulerian A (w.map (p^j*·)) ↔ Weak.Eulerian A w := by
  unfold Weak.Eulerian;rw [scaled_sum,word_frobenius A one hd hp size w pos]
  exact period_power A one hd hp size hq w.sum j _

theorem line_frobenius (w j : Nat) (x : S) :
    Jets.PeriodLine q₀ (p^j*w) (powK x (p^j)) ↔ Jets.PeriodLine q₀ w x := by
  unfold Jets.PeriodLine;rw [period_power A one hd hp size hq]
  have eq : powK x (p^j)=0 ↔ x=0 := by
    constructor
    · intro hz;by_cases z : x=0
      · exact z
      · have nz (m : Nat) : powK x m≠0 := by
          induction m with
          | zero=>exact fun h=>one (congrArg (fun y:S=>y.coeff 0) h)
          | succ m ih=>exact FieldFrobenius.series_domain hd _ _ z ih
        exact False.elim (nz _ hz)
    · intro z;rw [z,pow_zero_base (Nat.pow_pos (by have:=hp.1;omega))]
  rw [eq]

private theorem seq_period {B T : Nat→S} {w : Nat} (j : Nat) (eq : ∀n,T n=powK (B n) (p^j))
    {x : S} (conv : Analytic.Weak.Limit B x) :
    (∃z,Analytic.Weak.Limit T z ∧ Jets.PeriodLine q₀ (p^j*w) z) ↔
    (∃z,Analytic.Weak.Limit B z ∧ Jets.PeriodLine q₀ w z) := by
  have cv : Analytic.Weak.Limit T (powK x (p^j)) := by
    intro i;obtain ⟨n,h⟩:=conv i;refine ⟨n,fun m hm=>?_⟩;rw [eq];exact close_power (h m hm) _
  have same {F : Nat→S} {a b : S} (u : Analytic.Weak.Limit F a) (v : Analytic.Weak.Limit F b) : a=b := by
    apply Series.ext;funext n;obtain ⟨M,h⟩:=u n;obtain ⟨L,e⟩:=v n
    exact (h (max M L) (Nat.le_max_left ..) n (Nat.le_refl _)).symm.trans (e _ (Nat.le_max_right ..) _ (Nat.le_refl _))
  constructor
  · rintro ⟨z,lim,per⟩;rw [same lim cv] at per
    exact ⟨x,conv,(line_frobenius A one hd hp size hq _ _ _).mp per⟩
  · rintro ⟨z,lim,per⟩;rw [same lim conv] at per
    exact ⟨_,cv,(line_frobenius A one hd hp size hq _ _ _).mpr per⟩

theorem weak_period_frobenius (P : Word) (pos : Positive P) (j : Nat) :
    (∃x,Analytic.Weak.Limit (fun n=>Weak.inclusive A n (P.map (p^j*·))) x ∧
      Jets.PeriodLine q₀ (P.map (p^j*·)).sum x) ↔
    (∃x,Analytic.Weak.Limit (fun n=>Weak.inclusive A n P) x ∧ Jets.PeriodLine q₀ P.sum x) := by
  rw [scaled_sum]
  exact seq_period A one hd hp size hq j (fun n=>inclusive_frobenius A one hd hp size P n j) (Weak.inclusive_limit A P pos)

theorem mixed_period_frobenius (P E : Word) (a j : Nat) (pp : Positive P) (pt : Positive (a::E)) :
    Weak.MixedPeriod A (P.map (p^j*·)) (p^j*a) (E.map (p^j*·)) ↔ Weak.MixedPeriod A P a E := by
  unfold Weak.MixedPeriod
  rw [scaled_sum,scaled_sum,←Nat.mul_add,←Nat.mul_add]
  apply seq_period A one hd hp size hq j _ (Weak.mixed_limit A P E pp pt)
  intro n;rw [←sum_power A one hd hp size]
  apply PacketCoefficients.degree_eq
  intro i _;rw [inclusive_frobenius A one hd hp size,cutoff_frobenius A one hd hp size,
    Nat.mul_comm (p^j) a,powerSum_scale_prime_power A one hd hp size,pow_mul,pow_mul]

theorem prefixes_descend (P : Word) (pos : Positive P) (j : Nat) (per : Weak.PrefixPeriods A (P.map (p^j*·))) :
    Weak.PrefixPeriods A P := by
  intro U V split nz
  have up : Positive U:=fun a h=>pos a (split ▸ List.mem_append_left _ h)
  apply (weak_period_frobenius A one hd hp size hq U up j).mp
  exact per _ _ (by rw [split,List.map_append]) (by simpa using nz)

theorem prefixes_frobenius (P : Word) (pos : Positive P) (j : Nat) :
    Weak.PrefixPeriods A (P.map (p^j*·)) ↔ Weak.PrefixPeriods A P := by
  refine ⟨prefixes_descend A one hd hp size hq P pos j,?_⟩
  intro per U V split nz
  obtain ⟨u,v,eq,rfl,rfl⟩:=List.map_eq_append_iff.mp split
  have up : Positive u:=fun i hi=>pos i (eq ▸ List.mem_append_left _ hi)
  exact (weak_period_frobenius A one hd hp size hq u up j).mpr (per u v eq (by simpa using nz))

end MZV.Thakur.FrobeniusDescent
