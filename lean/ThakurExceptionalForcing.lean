import ThakurSingletonMultiplication
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

private theorem fourR (a b c d:R) : (a*b)*(c*d)=(a*c)*(b*d):=by ac_rfl
private theorem reassocR (a b c d:R) : a*(c*(d*b))=(a*b)*(c*d):=by ac_rfl

noncomputable def oneCut (A:Alphabet K) (hq:1<A.elems.length) (d s:Nat) : R :=
  powK (ell (nodes one hd hq) d) s*(incl one hd).cast (cutoff (powerSum A) d [s])

theorem oneCut_product (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (d k u v r:Nat) (hu:u≤k) (hv:v≤k) (hr:r+1≤A.elems.length) :
    let a:=A.elems.length^k-A.elems.length^u
    let b:=A.elems.length^k-A.elems.length^v
    oneCut one hd A hq d (r*a+b)=powK (oneCut one hd A hq d a) r*oneCut one hd A hq d b := by
  have e:=singleton_cutoff_product one hd A hp size hq d k u v r hu hv hr
  dsimp only at e ⊢
  dsimp only [oneCut];rw [e,(incl one hd).mul,(incl one hd).pow,FieldMoments.pow_add,Nat.mul_comm r,←pow_iters,pow_mul];exact fourR one hd ..

theorem oneCut_singleton (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {g Q:Nat} (hg:∃i,g=p^i) (k:Nat) (eq:Q=A.elems.length^(k+1)*g) :
    let q:=A.elems.length;let N:=nodes one hd hq
    ∃b:R, ((powK θ g-powK θ Q)*powK (ell N k) g)*b=1 ∧ IsRational hd b ∧ ∀d,
      let y:=iterate q θ d
      oneCut one hd A hq d (Q-g)=b*(powK (θ-y) Q * powK (product q (powK y q) θ k) g) := by
  let q:=A.elems.length;let N:=nodes one hd hq
  obtain ⟨a,iv,val⟩:=canonical_polynomial_cutoff one hd A hp size hq hg k eq 0
  simp only [Nat.pow_zero,Nat.mul_one,fixedProduct,window,mul_one] at iv val
  let b:=a*powK (invL N k) g
  have unit:((powK θ g-powK θ Q)*powK (ell N k) g)*b=1:=by
    dsimp only [b]
    calc _=((powK θ g-powK θ Q)*a)*(powK (ell N k) g*powK (invL N k) g):=by ac_rfl
         _=1:=by rw [iv,←pow_mul,unit_ell,pow_one_base,mul_one]
  let C:=rational_closed one hd
  have invrat (j:Nat):IsRational hd (show R from invL N j):=by
    induction j with
    | zero=>exact C.one
    | succ j ih=>exact C.mul (C.neg (node_rational one hd hq j)) ih
  have scale:∃i,Q=p^i:=by obtain ⟨i,hi⟩:=hg;exact ⟨f*(k+1)+i,by rw [eq,hi,size,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul]⟩
  refine ⟨b,unit,C.mul (inverse_rational one hd (C.sub (C.pow (theta_rational one hd) g) (C.pow (theta_rational one hd) Q)) iv) (C.pow (invrat k) g),?_⟩
  intro d;let y:=iterate q θ d
  change oneCut one hd A hq d (Q-g)=b*(powK (θ-y) Q*powK (product q (powK y q) θ k) g)
  have v:oneCut one hd A hq d (Q-g)=a*((powK θ Q-powK y Q)*powK (specialPolynomial N k y) g):=val d
  rw [v,←pow_sub_scale one hd A hp size scale θ y,specialPolynomial,pow_mul];dsimp only [b];exact reassocR one hd ..

theorem exceptional_tail (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (j:Nat) :
    let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=Q-D;let w:=q*Q-1;let c:=(q-1)*a+(Q-1)
    ∃ x z:R, (powK θ D-powK θ Q)*x=1 ∧ ((θ-powK θ Q)*ell (nodes one hd hq) j)*z=1 ∧
      IsRational hd x ∧ IsRational hd z ∧ ∀n, let y:=iterate q θ n
      oneCut one hd A hq n c=(powK x (q-1)*z)*(powK (θ-y) w*product q y θ (j+1)) := by
  let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let N:=nodes one hd hq;let a:=Q-D;let w:=q*Q-1
  have sc:∃i,D=p^i:=⟨f*j,by dsimp only [D,q];rw [size,Nat.pow_mul]⟩
  obtain ⟨x,ux,rx,vx⟩:=oneCut_singleton one hd A hp size hq (Q:=Q) sc 0 (by dsimp only [Q,D,q];rw [Nat.pow_one,Nat.pow_succ'])
  obtain ⟨z,uz,rz,vz⟩:=oneCut_singleton one hd A hp size hq (g:=1) (Q:=Q) ⟨0,rfl⟩ j (Nat.mul_one _).symm
  change ((powK θ D-powK θ Q)*powK 1 D)*x=1 at ux;rw [pow_one_base,mul_one] at ux
  simp only [show ∀s:R,powK s 1=s from fun s=>mul_one s] at uz vz
  refine ⟨x,z,ux,uz,rx,rz,?_⟩
  intro n;let y:=iterate q θ n;let e:=q-1
  have hx:oneCut one hd A hq n a=x*powK (θ-y) Q:=by
    have t:=vx n;change _=x*(_*powK 1 D) at t;simpa only [pow_one_base,mul_one] using t
  have hz:oneCut one hd A hq n (Q-1)=z*(powK (θ-y) Q*product q (powK y q) θ j):=vz n
  have prod:=oneCut_product one hd A hp size hq n (j+1) j 0 e (by omega) (by omega) (by dsimp only [e,q];omega)
  change oneCut one hd A hq n (e*a+(Q-1))=powK (oneCut one hd A hq n a) e*oneCut one hd A hq n (Q-1) at prod
  change oneCut one hd A hq n (e*a+(Q-1))=(powK x e*z)*(powK (θ-y) w*product q y θ (j+1))
  have qQ:0<q*Q:=Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have num:Q*e+Q=w+1:=by
    rw [←Nat.mul_succ,show e.succ=q from by dsimp only [e];omega,Nat.mul_comm];dsimp only [w];omega
  have powstep (t:R):powK (powK t Q) e*powK t Q=powK t w*t:=by
    rw [pow_iters,←FieldMoments.pow_add,num,powK,mul_comm t]
  rw [prod,hx,hz,pow_mul,←shifted_product]
  let T:=θ-y;let f0:=product q (powK y q) θ j
  change (powK x e*powK (powK T Q) e)*(z*(powK T Q*f0))=(powK x e*z)*(powK T w*(T*f0))
  calc _=(powK x e*z)*((powK (powK T Q) e*powK T Q)*f0):=by ac_rfl
       _=_:=by rw [powstep,mul_assoc (powK T w)]

theorem diagonal_tail (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) :
    let q:=A.elems.length;let e:=q-1
    ∃x:R,(θ-powK θ q)*x=1 ∧ IsRational hd x ∧ ∀n,let y:=iterate q θ n
      oneCut one hd A hq n (e*e)=powK x e*powK (θ-y) (q*e) := by
  let q:=A.elems.length;let e:=q-1
  obtain ⟨x,ux,rx,vx⟩:=oneCut_singleton one hd A hp size hq (g:=1) (Q:=q) ⟨0,rfl⟩ 0 (by rw [Nat.pow_one,Nat.mul_one])
  change ((powK θ 1-powK θ q)*powK 1 1)*x=1 at ux
  rw [pow_one_base,mul_one,show powK θ 1=θ from mul_one θ] at ux
  refine ⟨x,ux,rx,?_⟩;intro n;let y:=iterate q θ n
  have hx:oneCut one hd A hq n e=x*powK (θ-y) q:=by
    have u:=vx n;change _=x*(_*powK 1 1) at u;simpa only [pow_one_base,mul_one] using u
  have min:e-1+1=e:=by dsimp only [e];omega
  have eq: (e-1)*e+e=e*e:=by rw [←Nat.succ_mul,show (e-1).succ=e from min]
  have m:=oneCut_product one hd A hp size hq n 1 0 0 (e-1) (by decide) (by decide) (by dsimp only [e,q];omega)
  simp only [Nat.pow_one,Nat.pow_zero] at m
  change oneCut one hd A hq n ((e-1)*e+e)=powK (oneCut one hd A hq n e) (e-1)*oneCut one hd A hq n e at m
  rw [eq,mul_comm (powK _ _),←show ∀b:R,powK b (e-1+1)=b*powK b (e-1) from fun _=>rfl,min,hx,pow_mul,pow_iters] at m
  exact m

end MZV.ThakurGauss
