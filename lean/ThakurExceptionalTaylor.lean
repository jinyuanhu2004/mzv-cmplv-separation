import ThakurExceptionalModels
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "E" => Polynomial.evaluate θ
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

private theorem reverse_gap (a b:R):b-a= -(a-b):=by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem gap_reduce {q D:Nat} (fr:Frobenius R q) (x Y X T:R)
    (gap:powK T D=Y-X) (iv:(X-Y)*x=1) :
    powK T (q*D)*powK x (q-1)=Y-X:=by
  let g:=X-Y
  have eq:powK T (q*D)= -powK g q:=by rw [Nat.mul_comm q D,←pow_iters,gap,reverse_gap one hd X Y,pow_neg fr]
  have ex:g*powK g (q-1)=powK g q:=congrArg (powK g) (show q-1+1=q from by have:=fr.size;omega)
  rw [eq,←ex,neg_mul,mul_assoc,←pow_mul,iv,pow_one_base,mul_one,reverse_gap one hd X Y]

private theorem singleton_factor (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {B g:Nat} (hg:∃j,g=p^j) (k:Nat) (bg:B=A.elems.length^(k+1)*g)
    (P:Poly R) (rep:Represents one hd hq (B-g) (fun n=>cutoff (powerSum A) n [B-g]) P) :
    ∃G:Poly R,P=powK (lin θ) B*G ∧ (powK θ g-powK θ B)*(E).cast G=1 := by
  have h:=canonical_first_factor one hd A hp size hq hg k bg 0 P (by simpa only [Nat.pow_zero,Nat.mul_one,word,suffix] using rep)
  simpa only [Nat.pow_zero,Nat.mul_one,powK] using h

private theorem factor_powers {S:Type v} [CutoffRing S] (u t g h:S) (Q e M:Nat) (eq:Q*e+Q=M) :
    u*(powK (powK t Q*g) e*(powK t Q*h))=powK t M*(u*(powK g e*h)):=by
  rw [pow_mul,pow_iters,←eq,FieldMoments.pow_add];ac_rfl

theorem exceptional_taylor (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (j:Nat) (P:Poly R) :
    let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
    Represents one hd hq w (fun n=>cutoff (powerSum A) n [a,w-a]) P →
    ∃H:Poly R,P=powK (lin θ) (q*Q)*H ∧
      ((θ-powK θ Q)*(θ-powK θ (q*Q)))*(E).cast H=powK θ Q-powK θ D := by
  dsimp only;intro rep
  let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let e:=q-1;let A0:=powK θ D;let B:=powK θ Q;let V:=powK θ (q*Q)
  let t:=powK θ q-θ
  obtain ⟨u,G,H,iv,rg,rh,fac⟩:=exceptional_factorization one hd A hp size hq j P rep
  have hD:∃i,D=p^i:=⟨f*j,by dsimp only [D,q];rw [size,Nat.pow_mul]⟩
  obtain ⟨G',fg,ug⟩:=singleton_factor one hd A hp size hq hD 0 (B:=Q) (by dsimp only [Q,D,q];rw [Nat.pow_one,Nat.pow_succ']) G rg
  obtain ⟨H',fh,uh⟩:=singleton_factor one hd A hp size hq (g:=1) (B:=Q) ⟨0,rfl⟩ j (Nat.mul_one _).symm H rh
  let U:=upperFactor one hd q Q u
  let T:=U*(powK G' e*H')
  have exp:Q*e+Q=q*Q:=by rw [←Nat.mul_succ,show e.succ=q from by dsimp only [e];omega,Nat.mul_comm]
  refine ⟨T,?_,?_⟩
  · change P=powK (lin θ) (q*Q)*(U*(powK G' e*H'))
    change P=U*(powK G e*H) at fac
    rw [fac,fg,fh];exact factor_powers U (lin θ) G' H' Q e (q*Q) exp
  · obtain ⟨fr,_⟩:=ambient_frobenius one hd A hp size hq
    have g:powK t D=B-A0:=by
      rw [show powK t D=powK (powK θ q) D-powK θ D from pow_sub_scale one hd A hp size hD _ _,pow_iters,show q*D=Q from (Nat.pow_succ' ..).symm]
    have norm:powK t Q*powK ((E).cast G') e=B-A0:=by
      rw [show Q=q*D from Nat.pow_succ' ..];exact gap_reduce one hd fr _ B A0 t g ug
    have nh:(θ-B)*(E).cast H'=1:=by simpa only [show powK θ 1=θ from mul_one _] using uh
    change (θ-V)*u=1 at iv
    change ((θ-B)*(θ-V))*(E).cast ((Polynomial.consts.cast u*powK (lin (powK θ q)) Q)*(powK G' e*H'))=B-A0
    simp only [ScalarMap.mul,ScalarMap.pow,Polynomial.eval_const,lin_eval]
    calc _=((θ-B)*(E).cast H')*((θ-V)*u)*(powK t Q*powK ((E).cast G') e):=by dsimp only [t];ac_rfl
         _=B-A0:=by rw [nh,iv,norm,one_mul,one_mul]

theorem diagonal_taylor (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (P:Poly R) :
    let q:=A.elems.length;let e:=q-1
    Represents one hd hq (q*e) (fun n=>cutoff (powerSum A) n [e,e*e]) P →
    ∃H:Poly R,P=powK (lin θ) (q*e)*H ∧
      (powK θ q-powK θ (q*q))*(E).cast H=powK θ q-θ := by
  dsimp only;intro rep;let q:=A.elems.length;let e:=q-1;let B:=powK θ q;let V:=powK θ (q*q);let t:=B-θ
  obtain ⟨u,G,iv,rg,fac⟩:=diagonal_factorization one hd A hp size hq P rep
  obtain ⟨G',fg,ug⟩:=singleton_factor one hd A hp size hq (g:=1) (B:=q) ⟨0,rfl⟩ 0 (by rw [Nat.pow_one,Nat.mul_one]) G rg
  let U:=upperFactor one hd q q u
  refine ⟨U*powK G' e,?_,?_⟩
  · change P=U*powK G e at fac;rw [fac,fg,pow_mul,pow_iters];ac_rfl
  · obtain ⟨fr,_⟩:=ambient_frobenius one hd A hp size hq
    have unit:(θ-B)*(E).cast G'=1:=by simpa only [show powK θ 1=θ from mul_one _] using ug
    have g:=gap_reduce one hd (D:=1) fr _ B θ t (mul_one t) unit
    rw [Nat.mul_one] at g
    change (B-V)*u=1 at iv
    change (B-V)*(E).cast ((Polynomial.consts.cast u*powK (lin B) q)*powK G' e)=B-θ
    simp only [ScalarMap.mul,ScalarMap.pow,Polynomial.eval_const,lin_eval]
    calc _=((B-V)*u)*(powK t q*powK ((E).cast G') e):=by dsimp only [t];ac_rfl
         _=B-θ:=by rw [iv,one_mul];exact g

end MZV.ThakurGauss
