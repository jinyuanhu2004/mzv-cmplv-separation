import CarlitzSubspaceNorm

/-! The one-letter Carlitz interpolation identity on the actual monic
power sums over every finite coefficient field. -/
namespace MZV.CarlitzSubspace

open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage
variable {K : Type u} [CutoffRing K]

def inv (l : List K) : Series K := ⟨inverseCoeff l⟩
def U (A : Alphabet K) (d : Nat) := trace (monics A d) inv

private theorem lookup (l : List K) (n : Nat) :
    (coeffPoly constants (X 1) l).coeff n=l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    change (monomial 0 a).coeff n+(X 1*coeffPoly constants (X 1) l).coeff n=_
    rw [monomial_mul_coeff]
    cases n with
    | zero => exact add_zero a
    | succ n =>
      change 0+(if 1≤n+1 then 1*(coeffPoly constants (X 1) l).coeff (n+1-1) else 0)=_
      simp only [if_pos (by omega : 1≤n+1),Nat.add_sub_cancel,one_mul,zero_add,List.getElem?_cons_succ,ih]

theorem den_at (l : List K) : 1+X 1*coeffPoly constants (X 1) l=denominator l := by
  apply Series.ext; funext n
  change (1:Series K).coeff n+(X 1*coeffPoly constants (X 1) l).coeff n=_
  rw [monomial_mul_coeff]
  cases n with
  | zero => exact add_zero 1
  | succ n =>
    change 0+(if 1≤n+1 then 1*(coeffPoly constants (X 1) l).coeff (n+1-1) else 0)=l[n]?.getD 0
    rw [if_pos (by omega),Nat.add_sub_cancel,one_mul,zero_add,lookup]

theorem cleared (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (F : Frobenius (Series K) A.elems.length) (d : Nat) :
    den A.elems.length d*U A d=deriv A.elems.length (X 1) (X 1) d :=
  partial_fractions A hOne hd F constants _ _ _ _ _ (fun l _ => by rw [den_at]; exact denominator_mul_inverse l)

private theorem monomial_neg (k : Nat) : monomial k (-1:K)= -X (K:=K) k := by
  apply Series.ext; funext n
  change (if n=k then -1 else 0)= -(if n=k then 1 else 0)
  by_cases hn : n=k <;> simp [hn,neg_zero]

private theorem unit_node {q : Nat} (hq : 1<q) (d : Nat) :
    node (K:=K) q (d+1)*inv (nodeDenominator (q^(d+1)))=1 := by
  have hl : 2≤q^(d+1) := Nat.le_trans hq (Nat.le_trans (Nat.le_of_eq (Nat.pow_one q).symm)
    (Nat.pow_le_pow_right (by omega) (show 1≤d+1 by omega)))
  change (1-X (q^(d+1)-1))*_=_
  rw [sub_eq_add_neg,←monomial_neg,←nodeDenominator_eq hl]
  exact denominator_mul_inverse _

theorem unit_den {q : Nat} (F : Frobenius (Series K) q) (d : Nat) :
    ∃ z : Series K, den q d*z=1 := by
  induction d with
  | zero => exact ⟨1,mul_one _⟩
  | succ d ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨inv (nodeDenominator (q^(d+1)))*powK v q,?_⟩
    rw [den_step F]
    calc
      _ = (node q (d+1)*inv (nodeDenominator (q^(d+1))))*powK (den q d*v) q := by
        rw [pow_mul]
        letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
        letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
        ac_rfl
      _ = _ := by rw [unit_node F.size,h,pow_one_base,mul_one]

private theorem cancel_den {q : Nat} (F : Frobenius (Series K) q) (d : Nat) {y z : Series K}
    (h : powK (den q d) q*y=powK (den q d) q*z) : y=z := by
  obtain ⟨v,hv⟩ := unit_den F d
  have eq := congrArg (fun t : Series K => powK v q*t) h
  have unit : powK v q*powK (den q d) q=1 := by rw [←pow_mul,mul_comm v,hv,pow_one_base]
  change powK v q*(powK (den q d) q*y)=powK v q*(powK (den q d) q*z) at eq
  rw [←mul_assoc,←mul_assoc,unit,one_mul,one_mul] at eq
  exact eq

private theorem U_step (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (F : Frobenius (Series K) A.elems.length) (d : Nat) :
    node A.elems.length (d+1)*U A (d+1)= -(X (A.elems.length^(d+1)-1)*U A d) := by
  let q := A.elems.length
  have hq : 1<q := F.size
  apply cancel_den F d
  have hh := cleared A hOne hd F (d+1)
  rw [den_step F,deriv,←cleared A hOne hd F d,iterate_power,Xpow,Nat.one_mul,pow_mul,
    norm_den A hOne hd F,Xpow,neg_mul] at hh
  have eqn : q^(d+1)-1=q^d*(q-1)+(q^d-1) := by
    rw [Nat.pow_succ,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (q^d) (show 1≤q by omega)
    have := Nat.pow_pos (by omega : 0<q) (n:=d)
    simp only [Nat.mul_one] at *
    omega
  have ef : powK (den (K:=K) q d) q=den q d*powK (den q d) (q-1) :=
    congrArg _ (show q=q-1+1 by omega)
  letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
  change powK (den q d) q*(node q (d+1)*U A (d+1))=powK (den q d) q* -(X (q^(d+1)-1)*U A d)
  rw [eqn,←Xadd (q^d*(q-1)) (q^d-1),mul_neg]
  calc
    _ = (node q (d+1)*powK (den q d) q)*U A (d+1) := by ac_rfl
    _ = _ := hh
    _ = _ := by
      apply congrArg Neg.neg
      rw [ef]
      dsimp only [q]
      ac_rfl

private theorem term_inv (l : List K) : reciprocalPower l 1=X l.length*inv l := by
  apply Series.ext; funext n
  rw [monomial_mul_coeff]
  change (if l.length*1≤n then (seriesPow (inv l) 1).coeff (n-l.length*1) else 0)=_
  simp only [Nat.mul_one,seriesPow,mul_one,one_mul]

theorem as_sum (ls : List (List K)) (f : List K → Series K) : seriesSum (ls.map f)=trace ls f := by
  induction ls with
  | nil => rfl
  | cons a ls ih => exact congrArg (fun y : Series K => f a+y) ih

theorem sum_one (A : Alphabet K) (d : Nat) : powerSum A d 1=X d*U A d := by
  unfold powerSum U
  rw [as_sum,←trace_mul]
  exact trace_congr _ _ _ (fun l hl => by rw [term_inv,(mem_monics ..).mp hl])

/-- The monic degree-d reciprocal sum is 1/ℓ_d over any finite coefficient
field of size p^f. The domain hypotheses are the field assumptions on K. -/
theorem powerSum_one (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (d : Nat) :
    powerSum A d 1=degreeFactor (K:=K) A.elems.length d 1 := by
  let q := A.elems.length
  have F := series_frobenius A hOne hd hp size hq
  change _=invEll q d*1
  rw [mul_one,sum_one]
  induction d with
  | zero =>
    change X 0*(inv []+0)=1
    change (1:Series K)*(inv []+0)=1
    rw [one_mul,add_zero]
    have hi := denominator_mul_inverse ([] : List K)
    have h0 : denominator ([] : List K)=(1:Series K) := by apply Series.ext; funext n; cases n <;> rfl
    rw [h0,one_mul] at hi
    exact hi
  | succ d ih =>
    let Q := q^(d+1)
    let T := inv (K:=K) (nodeDenominator Q)
    have hunit : node q (d+1)*T=1 := unit_node hq d
    have hu : U A (d+1)= -(T*(X (Q-1)*U A d)) := by
      have hh := congrArg (fun z : Series K => T*z) (U_step A hOne hd F d)
      change T*(node q (d+1)*U A (d+1))=T* -(X (Q-1)*U A d) at hh
      simpa only [←mul_assoc T (node q (d+1)),mul_comm T (node q (d+1)),hunit,one_mul,mul_neg] using hh
    rw [invEll,nodeInverse_factored,←ih,hu,monomial_neg,mul_neg,neg_mul,neg_mul]
    apply congrArg Neg.neg
    change X (d+1)*(T*(X (Q-1)*U A d))=(X Q*T)*(X d*U A d)
    have hQ : 0<Q := Nat.pow_pos (by omega : 0<q)
    letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
    calc
      _ = (X (d+1)*X (Q-1))*(T*U A d) := by ac_rfl
      _ = (X Q*X d)*(T*U A d) := by rw [Xadd,Xadd,show d+1+(Q-1)=Q+d by omega]
      _ = _ := by ac_rfl

theorem series_pow (a : Series K) (n : Nat) : seriesPow a n=powK a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seriesPow,powK,ih]

theorem reciprocal_singleton_power (l : List K) (s : Nat) :
    reciprocalPower l s=powK (reciprocalPower l 1) s := by
  rw [term_inv,pow_mul,Xpow]
  apply Series.ext; funext n
  rw [monomial_mul_coeff,one_mul]
  change (if l.length*s≤n then (seriesPow (inv l) s).coeff _ else 0)=_
  rw [series_pow]

private theorem trace_frob {q : Nat} (F : Frobenius (Series K) q) {α : Type v}
    (L : List α) (f : α → Series K) :
    trace L (fun a => powK (f a) q)=powK (trace L f) q := by
  induction L with
  | nil => exact (pow_zero_base (by have := F.size; omega)).symm
  | cons a L ih => change powK (f a) q+trace L _=powK (f a+trace L f) q; rw [ih,F.add]

theorem powerSum_scale_prime_power (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (d s j : Nat) :
    powerSum A d (s*p^j)=powK (powerSum A d s) (p^j) := by
  cases j with
  | zero => simp [powK,mul_one]
  | succ j =>
    let exponent := p^(j+1)
    have hc := characteristic_of_prime_power A hOne hd hp size
    have F : Frobenius (Series K) exponent := ⟨Nat.lt_of_lt_of_le hp.1
      (Nat.le_trans (Nat.le_of_eq (Nat.pow_one p).symm)
        (Nat.pow_le_pow_right (by have := hp.1; omega) (show 1≤j+1 by omega))),
      FieldFrobenius.pow_add_prime_power hp.1 (FieldFrobenius.series_characteristic hc)
        (FieldFrobenius.series_domain hd) _⟩
    unfold powerSum
    rw [as_sum,as_sum,←trace_frob F]
    apply trace_congr
    intro l _
    rw [reciprocal_singleton_power l (s*p^(j+1)),reciprocal_singleton_power l s,pow_iters]

/-- Every characteristic-power letter has the same strict degree factor
for Thakur MZVs and CMPLVs. -/
theorem powerSum_prime_power (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (d j : Nat) :
    powerSum A d (p^j)=degreeFactor (K:=K) A.elems.length d (p^j) := by
  have h := powerSum_scale_prime_power A hOne hd hp size d 1 j
  rw [Nat.one_mul,powerSum_one A hOne hd hp size hq,degreeFactor,seriesPow,seriesPow,mul_one] at h
  simpa only [degreeFactor,series_pow] using h

theorem prime_power_word_values (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (w : List Nat)
    (pure : ∀ a∈w, ∃ j : Nat, a=p^j) : zeta A w=li A.elems.length w := by
  apply zeta_eq_li_of_degreeFactors
  intro a ha d
  obtain ⟨j,rfl⟩ := pure a ha
  exact powerSum_prime_power A hOne hd hp size hq d j

end MZV.CarlitzSubspace

