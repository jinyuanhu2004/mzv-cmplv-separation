import CarlitzInterpolation
import ValueArithmetic

/-! Specialization of the ordinary interpolation formula to the actual
infinity-variable formal series used for Thakur's degree sums. -/
namespace MZV.CarlitzInterpolationAmbient
open CutoffRing Thakur Carlitz CarlitzInterpolation CarlitzSubspace
  FieldMoments FiniteFieldAverage ValueAlgebra Joint PacketCoefficients

variable {K : Type u} [CutoffRing K]

private theorem Xnz (one : (1:K)≠0) (d : Nat) : (X d : Series K)≠0 := by
  intro eq
  have h := congrArg (fun x : Series K => x.coeff d) eq
  change (if d=d then (1:K) else 0)=0 at h
  exact one (by simpa only [if_pos rfl] using h)

def Coefficient (_one : (1:K)≠0) (hd : DomainLaw K) := Ambient K hd

section
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

def incl : ScalarMap (Series K) (Coefficient one hd) where
  cast := embed one hd
  zero := rfl
  one := rfl
  add a b := (add_embed one hd a b).symm
  mul a b := (mul_embed one hd a b).symm

def base : ScalarMap K (Coefficient one hd) := comp (incl one hd) constants

def theta : Coefficient one hd := frac hd 1 (X 1) (Xnz one _)

theorem theta_x : theta one hd*(incl one hd).cast (X 1)=1 := by
  apply Quotient.sound
  change (1*X 1)*1=(1:Series K)*(X 1*1)
  rw [mul_one,mul_one]

theorem inverse_exists (x : Coefficient one hd) (nz : x≠0) : ∃ y, x*y=1 := by
  induction x using Quotient.inductionOn with
  | _ a =>
    have nn : a.num≠0 := fun e => nz ((frac_zero_iff one hd _ _ a.nz).mpr e)
    refine ⟨frac hd a.den a.num nn,?_⟩
    apply Quotient.sound
    change (a.num*a.den)*1=(1:Series K)*(a.den*a.num)
    rw [mul_one,one_mul,mul_comm]

theorem theta_exponents (d : Nat) :
    powK (theta one hd) d*(incl one hd).cast (X d)=1 := by
  have h := congrArg (powK · d) (theta_x one hd)
  change powK (theta one hd*(incl one hd).cast (X 1)) d=powK 1 d at h
  rw [pow_mul,←(incl one hd).pow,Xpow,Nat.one_mul,pow_one_base] at h
  exact h

private theorem bracket_nz {q : Nat} (hq : 1<q) (n : Nat) :
    bracket q (theta one hd) (n+1)≠0 := by
  let θ := theta one hd
  let I := incl one hd
  let Q := q^(n+1)
  have qlt : 1<Q := Nat.lt_of_lt_of_le hq
    (by simpa [Q] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤n+1 by omega))
  intro e
  have dif := sub_plus (iterate q θ (n+1)) θ
  change iterate q θ (n+1)-θ=0 at e
  rw [e,zero_add,iterate_power] at dif
  have powe := theta_exponents one hd Q
  change powK θ Q*I.cast (X Q)=1 at powe
  change θ=powK θ Q at dif
  rw [←dif,show Q=1+(Q-1) by omega,←Xadd,I.mul,←mul_assoc,theta_x,one_mul] at powe
  have ee : X (K:=K) (Q-1)=1 := embed_injective one hd powe
  have at0 := congrArg (fun z : Series K => z.coeff 0) ee
  change (if 0=Q-1 then (1:K) else 0)=1 at at0
  rw [if_neg (by omega)] at at0
  exact one at0.symm

noncomputable def nodes {q : Nat} (hq : 1<q) : Nodes (Coefficient one hd) q where
  t := theta one hd
  inv n := Classical.choose (inverse_exists one hd _ (bracket_nz one hd hq n))
  unit n := Classical.choose_spec (inverse_exists one hd _ (bracket_nz one hd hq n))

theorem scalar_characteristic {p : Nat} (ch : HasCharacteristic p K) :
    HasCharacteristic p (Coefficient one hd) := by
  let B := base one hd
  have sc (n : Nat) : natScalar (K:=Coefficient one hd) n=B.cast (natScalar n) := by
    induction n with
    | zero => exact B.zero.symm
    | succ n ih => change natScalar n+1=B.cast (natScalar n+1);rw [ih,B.add,B.one]
  refine ⟨by rw [sc,ch.vanishes,B.zero],?_⟩
  intro n pn lt e
  rw [sc] at e
  have eq : constants.cast (natScalar (K:=K) n)=constants.cast (0:K) := by
    apply embed_injective one hd
    rw [constants.zero]
    exact e
  exact ch.lower n pn lt (congrArg (fun z : Series K => z.coeff 0) eq)

theorem ambient_frobenius (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) :
    Frobenius (Coefficient one hd) A.elems.length ∧ Frobenius (Series (Coefficient one hd)) A.elems.length := by
  have ch := scalar_characteristic one hd (characteristic_of_prime_power A one hd hp size)
  have domain := ambient_domain one hd
  exact ⟨⟨hq,fun x y => size ▸ FieldFrobenius.pow_add_prime_power hp.1 ch domain f x y⟩,
    ⟨hq,fun x y => size ▸ FieldFrobenius.pow_add_prime_power hp.1 (FieldFrobenius.series_characteristic ch)
      (FieldFrobenius.series_domain domain) f x y⟩⟩

private theorem denominator_snoc (l : List K) (a : K) :
    denominator (l++[a])=denominator l+X (l.length+1)*constants.cast a := by
  apply Series.ext;funext i
  change _=(denominator l).coeff i+(X (l.length+1)*constants.cast a).coeff i
  rw [monomial_mul_coeff]
  cases i with
  | zero =>
    rw [if_neg (by omega),add_zero]
    rfl
  | succ j =>
    change ((l++[a])[j]?).getD 0=(l[j]?).getD 0+
      (if l.length+1≤j+1 then 1*(constants.cast a).coeff (j+1-(l.length+1)) else 0)
    by_cases e : j<l.length
    · rw [List.getElem?_append_left e,if_neg (by omega),add_zero]
    · have he : l.length≤j := by omega
      rw [List.getElem?_append_right he,show l[j]?=none from List.getElem?_eq_none he,if_pos (by omega),one_mul]
      change (([a]:List K)[j-l.length]?).getD 0=0+(if j+1-(l.length+1)=0 then a else 0)
      rw [zero_add,Nat.succ_sub_succ]
      cases k : j-l.length <;> rfl

private theorem monic_cleared {q : Nat} (hq : 1<q) (l : List K) :
    (incl one hd).cast (X l.length)*monic (nodes one hd hq) (base one hd) l.length l=
      (incl one hd).cast (denominator l.reverse) := by
  let I := incl one hd
  let B := base one hd
  let θ := theta one hd
  let N := nodes one hd hq
  letI : Std.Associative (fun x y : Coefficient one hd => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one hd => x*y) := ⟨mul_comm⟩
  induction l with
  | nil =>
    change I.cast 1*(1+0)=I.cast (denominator ([] : List K))
    have de : denominator ([] : List K)=1 := by apply Series.ext;funext n;cases n <;> rfl
    rw [de,I.one,add_zero,mul_one]
  | cons a l ih =>
    let n := l.length
    rw [List.reverse_cons]
    change I.cast (X (n+1))*monic N B (n+1) (a::l)=I.cast (denominator (l.reverse++[a]))
    have m : monic N B (n+1) (a::l)=θ*monic N B n l+B.cast a := by
      change θ*powK θ n+(B.cast a+θ*coeffPoly B θ l)=θ*(powK θ n+coeffPoly B θ l)+B.cast a
      rw [mul_add,add_assoc,add_comm (B.cast a)]
    have ix : I.cast (X (n+1))*θ=I.cast (X n) := by
      rw [←Xadd n 1,I.mul,mul_assoc,mul_comm (I.cast (X 1)) θ,theta_x,mul_one]
    rw [m,mul_add,←mul_assoc,ix,ih,denominator_snoc,List.length_reverse,I.add,I.mul]
    rfl

private theorem monic_reciprocal {q : Nat} (hq : 1<q) (A : Alphabet K) (sz : A.elems.length=q)
    (F : Frobenius (Coefficient one hd) A.elems.length) (l : List K) :
    reciprocal (nodes one hd hq) l.length (monic (nodes one hd hq) (base one hd) l.length l)=
      (incl one hd).cast (reciprocalPower l.reverse 1) := by
  subst q
  let I := incl one hd
  let N := nodes one hd hq
  let n := l.length
  let m := monic N (base one hd) n l
  let v := reciprocal N n m
  have mv : m*v=1 := (times_reciprocal F N n m).trans (monic_one A one hd F N _ n rfl)
  have xr : reciprocalPower l.reverse 1 = X n*CarlitzSubspace.inv l.reverse := by
    apply Series.ext;funext k
    rw [monomial_mul_coeff,one_mul]
    change (if l.reverse.length*1≤k then (seriesPow (CarlitzSubspace.inv l.reverse) 1).coeff _ else 0)=_
    rw [List.length_reverse,Nat.mul_one,seriesPow,seriesPow,mul_one]
  have other : m*I.cast (reciprocalPower l.reverse 1)=1 := by
    rw [xr,I.mul,←mul_assoc,mul_comm m,monic_cleared,←I.mul,show denominator l.reverse*CarlitzSubspace.inv l.reverse=1 from denominator_mul_inverse _,I.one]
  change v=I.cast _
  calc
    _ = v*(m*I.cast (reciprocalPower l.reverse 1)) := by rw [other,mul_one]
    _ = (m*v)*I.cast (reciprocalPower l.reverse 1) := by rw [←mul_assoc,mul_comm v m]
    _ = _ := by rw [mv,one_mul]

omit [CutoffRing K] in
private theorem trace_reverse {S : Type v} [CutoffRing S] (A : Alphabet K) (d : Nat) (v : List K → S) :
    trace (monics A d) (fun l => v l.reverse)=trace (monics A d) v := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [monics_front,monics_end A d v]
    apply trace_congr
    intro a _
    simpa only [List.reverse_cons] using ih (fun l => v (l++[a]))

private theorem trace_map' {S : Type v} [CutoffRing S] {T : Type w} [CutoffRing T] {α : Type s}
    (V : ScalarMap S T) (ls : List α) (v : α → S) :
    V.cast (trace ls v)=trace ls (fun a => V.cast (v a)) := by
  induction ls with
  | nil => exact V.zero
  | cons a ls ih => change V.cast (v a+trace ls v)=_;rw [V.add,ih];rfl

/-- The normalized Carlitz interpolation polynomial evaluated at the
actual θ^(q^n) in the fraction field of the original infinity-series model. -/
theorem actual_interpolation (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n k : Nat) :
    interpolator (nodes one hd hq) (iterate A.elems.length (theta one hd) n) k=
      powK (ell (nodes one hd hq) n) (k+1)*(incl one hd).cast (powerSum A n (k+1)) := by
  obtain ⟨F,FS⟩ := ambient_frobenius one hd A hp size hq
  let I := incl one hd
  let N := nodes one hd hq
  let B := base one hd
  change interpolator N (iterate A.elems.length N.t n) k=powK (ell N n) (k+1)*I.cast _
  rw [interpolation A one hd F FS N B n k]
  unfold powerSum
  rw [as_sum,trace_map',←trace_reverse A n (fun l => I.cast (reciprocalPower l (k+1))),←trace_mul]
  apply trace_congr
  intro l hl
  have len := (mem_monics ..).1 hl
  rw [pow_mul,←len,monic_reciprocal one hd hq A rfl F l,←I.pow,←reciprocal_singleton_power]

/-- The product ℓ_n computed in the fraction field is inverse to the
actual power series invEll at infinity. -/
theorem ell_inverse (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n : Nat) :
    ell (nodes one hd hq) n*(incl one hd).cast (invEll A.elems.length n)=1 := by
  have e := actual_interpolation one hd A hp size hq n 0
  rw [interpolator,if_pos rfl,powerSum_one A one hd hp size hq,degreeFactor,seriesPow,seriesPow,mul_one,
    powK,powK,mul_one] at e
  exact e.symm

/-- Original fixed-degree series, recovered by evaluating P_{k+1} and
multiplying by the concrete Carlitz degree factor. -/
theorem powerSum_from_interpolator (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n k : Nat) :
    (incl one hd).cast (powerSum A n (k+1)) =
      (incl one hd).cast (degreeFactor A.elems.length n (k+1))*
      interpolator (nodes one hd hq) (iterate A.elems.length (theta one hd) n) k := by
  let I := incl one hd
  let L := ell (nodes one hd hq) n
  have unit := ell_inverse one hd A hp size hq n
  change L*I.cast (invEll A.elems.length n)=1 at unit
  rw [actual_interpolation one hd A hp size hq,degreeFactor,CarlitzSubspace.series_pow,I.pow,←mul_assoc,
    ←pow_mul,mul_comm (I.cast (invEll A.elems.length n)),unit,pow_one_base,one_mul]

/-- Unnormalized finite sum, included in the infinity-series fraction field. -/
theorem trace_reciprocals (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n s : Nat) :
    trace (monics A n) (fun l => powK (reciprocal (nodes one hd hq) n
      (monic (nodes one hd hq) (base one hd) n l)) s)=(incl one hd).cast (powerSum A n s) := by
  let I := incl one hd
  obtain ⟨F,_⟩ := ambient_frobenius one hd A hp size hq
  unfold powerSum
  rw [as_sum,trace_map',←trace_reverse A n (fun l => I.cast (reciprocalPower l s))]
  apply trace_congr
  intro l hl
  have len := (mem_monics ..).1 hl
  rw [←len,monic_reciprocal one hd hq A rfl F l,←I.pow,←reciprocal_singleton_power]

end
end MZV.CarlitzInterpolationAmbient

