import ThakurExceptionalValues
import ThakurNestedJets
import ThakurCanonicalDepths
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

noncomputable def upperFactor (q Q:Nat) (u:R) : Poly R :=
  Polynomial.consts.cast u*powK (lin (powK θ q)) Q

theorem exceptional_factorization (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (j:Nat) (P:Poly R) :
    let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
    Represents one hd hq w (fun n=>cutoff (powerSum A) n [a,w-a]) P →
    ∃u:R,∃G H:Poly R,(θ-powK θ (q*Q))*u=1 ∧
      Represents one hd hq (Q-D) (fun n=>cutoff (powerSum A) n [Q-D]) G ∧
      Represents one hd hq (Q-1) (fun n=>cutoff (powerSum A) n [Q-1]) H ∧
      P=upperFactor one hd q Q u*(powK G (q-1)*H) := by
  let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1;let e:=q-1
  dsimp only;intro rep
  obtain ⟨x,z,u,ix,iz,iu,rep'⟩:=exceptional_representation one hd A hp size hq j
  obtain ⟨s,t,ux,uz,_,_,v⟩:=exceptional_tail one hd A hp size hq j
  have uniq {b x y:R} (ix:b*x=1) (iy:b*y=1):x=y:=by
    calc x=x*(b*y):=by rw [iy,mul_one]
         _=(b*x)*y:=by ac_rfl
         _=y:=by rw [ix,one_mul]
  obtain rfl:=uniq ix ux;obtain rfl:=uniq iz uz
  have hD:∃i,D=p^i:=⟨f*j,by dsimp only [D,q];rw [size,Nat.pow_mul]⟩
  obtain ⟨G,rG⟩:=canonical_numerator one hd A hp size hq hD 0 (B:=Q) (by dsimp only [D,Q,q];rw [Nat.pow_one,Nat.pow_succ']) 0
  obtain ⟨H,rH⟩:=canonical_numerator one hd A hp size hq (g:=1) (B:=Q) ⟨0,rfl⟩ j (Nat.mul_one _).symm 0
  simp only [Nat.pow_zero,Nat.mul_one,word,suffix] at rG rH
  refine ⟨u,G,H,iu,rG,rH,node_equal one hd hq _ _ ?_⟩;intro n
  let y:=iterate q θ n;let E:=Polynomial.evaluate y
  have eq:E.cast P=E.cast (powK (lin θ) w*(Polynomial.consts.cast (powK x e*z*u)*nodeCandidate q Q (j+1) 1 θ)):=
    (rep.2.2 n).trans (rep'.2.2 n).symm
  have cut:=oneCut_product one hd A hp size hq n (j+1) j 0 e (by omega) (by omega) (by dsimp only [e,q];omega)
  have v0:=v n
  change oneCut one hd A hq n (e*(Q-D)+(Q-1))=(powK x e*z)*(powK (θ-y) w*product q y θ (j+1)) at v0
  change oneCut one hd A hq n (e*(Q-D)+(Q-1))=powK (oneCut one hd A hq n (Q-D)) e*oneCut one hd A hq n (Q-1) at cut
  have g:E.cast G=oneCut one hd A hq n (Q-D):=rG.2.2 n
  have h:E.cast H=oneCut one hd A hq n (Q-1):=rH.2.2 n
  change E.cast P=E.cast ((Polynomial.consts.cast u*powK (lin (powK θ q)) Q)*(powK G e*H))
  rw [eq];dsimp only [nodeCandidate]
  simp only [E.mul,E.pow,Polynomial.eval_const,lin_eval,nodeProduct_eval,show ∀s:R,powK s 1=s from fun s=>mul_one s]
  rw [g,h,←cut,v0];dsimp only [E];simp only [lin_eval,Polynomial.eval_const,nodeProduct_eval,show ∀s:R,powK s 1=s from fun s=>mul_one s];ac_rfl

theorem diagonal_factorization (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (P:Poly R) :
    let q:=A.elems.length;let e:=q-1
    Represents one hd hq (q*e) (fun n=>cutoff (powerSum A) n [e,e*e]) P →
    ∃u:R,∃G:Poly R,(powK θ q-powK θ (q*q))*u=1 ∧
      Represents one hd hq e (fun n=>cutoff (powerSum A) n [e]) G ∧
      P=upperFactor one hd q q u*powK G e := by
  let q:=A.elems.length;let e:=q-1
  dsimp only;intro rep
  obtain ⟨x,u,ix,iu,rep'⟩:=diagonal_representation one hd A hp size hq
  obtain ⟨G,rG⟩:=canonical_numerator one hd A hp size hq (g:=1) ⟨0,rfl⟩ 0 (B:=q) (by rw [Nat.pow_one,Nat.mul_one]) 0
  simp only [Nat.pow_zero,Nat.mul_one,word,suffix] at rG
  refine ⟨u,G,iu,rG,node_equal one hd hq _ _ ?_⟩;intro n
  let y:=iterate q θ n;let E:=Polynomial.evaluate y
  have eq:E.cast P=E.cast (powK (lin θ) (q*e)*(Polynomial.consts.cast (powK x e*u)*nodeCandidate q q 0 q θ)):=
    (rep.2.2 n).trans (rep'.2.2 n).symm
  obtain ⟨s,is,_,v⟩:=oneCut_singleton one hd A hp size hq (g:=1) (Q:=q) ⟨0,rfl⟩ 0 (by rw [Nat.pow_one,Nat.mul_one])
  change ((powK θ 1-powK θ q)*powK 1 1)*s=1 at is
  rw [pow_one_base,mul_one,show powK θ 1=θ from mul_one θ] at is
  have sx:s=x:=by
    calc s=s*((θ-powK θ q)*x):=by rw [ix,mul_one]
         _=((θ-powK θ q)*s)*x:=by ac_rfl
         _=x:=by rw [is,one_mul]
  have g:E.cast G=x*powK (θ-y) q:=by
    have t:=v n;change oneCut one hd A hq n e=s*(powK (θ-y) q*powK 1 1) at t
    rw [pow_one_base,mul_one,sx] at t;exact (rG.2.2 n).trans t
  change E.cast P=E.cast ((Polynomial.consts.cast u*powK (lin (powK θ q)) q)*powK G e)
  rw [eq];dsimp only [nodeCandidate]
  simp only [E.mul,E.pow,Polynomial.eval_const,lin_eval,nodeProduct_eval,product,pow_one_base,mul_one,g,pow_mul,pow_iters]
  dsimp only [E];simp only [lin_eval,Polynomial.eval_const,nodeProduct_eval,product,pow_one_base,mul_one];ac_rfl

end MZV.ThakurGauss
