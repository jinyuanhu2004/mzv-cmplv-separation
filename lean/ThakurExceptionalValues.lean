import ThakurExceptionalNumerators
import EvenSingleton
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

theorem exceptional_arithmetic {q:Nat} (hq:1<q) (j:Nat) :
    let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
    Q-D=a ∧ (q-1)*a+(Q-1)=w-a ∧ a+(w-a)=w ∧ 0<a ∧ 0<w-a := by
  let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
  change Q-D=a ∧ (q-1)*a+(Q-1)=w-a ∧ a+(w-a)=w ∧ 0<a ∧ 0<w-a
  have posD:0<D:=Nat.pow_pos (by omega)
  have ed (b:Nat):(q-1)*b+b=q*b:=by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have sum : a+D=Q:=(ed D).trans (Nat.pow_succ' ..).symm
  have pq:0<Q:=Nat.pow_pos (by omega)
  have qt:q*Q=q*a+Q:=by conv=>lhs;rw [←sum,Nat.mul_add,←ed D,sum]
  have pa:0<a:=Nat.mul_pos (by omega) posD
  have ea:=ed a
  have pn:0<(q-1)*a:=Nat.mul_pos (by omega) pa
  dsimp only [w];omega

/-- Explicit normalized ordinary numerator of the nondiagonal exceptional
double, together with the three denominators fixing its scalar. -/
theorem exceptional_representation (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (j:Nat) :
    let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
    ∃x z u:R, (powK θ D-powK θ Q)*x=1 ∧ ((θ-powK θ Q)*ell (nodes one hd hq) j)*z=1 ∧
      (θ-powK θ (q*Q))*u=1 ∧ Represents one hd hq w (fun d=>cutoff (powerSum A) d [a,w-a])
        (powK (lin θ) w*(Polynomial.consts.cast (powK x (q-1)*z*u)*nodeCandidate q Q (j+1) 1 θ)) := by
  let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
  have ar:=exceptional_arithmetic hq j
  change Q-D=a ∧ (q-1)*a+(Q-1)=w-a ∧ a+(w-a)=w ∧ 0<a ∧ 0<w-a at ar
  obtain ⟨x,z,ux,uz,rx,rz,tail⟩:=exceptional_tail one hd A hp size hq j
  obtain ⟨u,iu⟩:=unit_gap one hd A hp size hq (a:=1) (b:=q*Q) ⟨0,rfl⟩ ⟨j+1,by rw [Nat.mul_one,Nat.pow_succ']⟩
  simp only [show powK θ 1=θ from mul_one θ] at iu
  have C:=rational_closed one hd;have rt:=theta_rational one hd
  have ru:=inverse_rational one hd (C.sub rt (C.pow rt _)) iu
  refine ⟨x,z,u,ux,uz,iu,?_⟩
  have pw:0<w:=by omega
  have Qp:0<q*Q:=Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have bal:q^(j+1)*q^0=q^(j+1):=by simp
  have tot:w+q^0=q*q^(j+1):=by change q*Q-1+1=q*Q;omega
  apply candidate_represents one hd A hp size hq a (w-a) w (j+1) 0 (j+1) bal tot ar.2.2.1 pw
    (powK x (q-1)*z*u) (powK x (q-1)*z) (C.mul (C.mul (C.pow rx _) rz) ru)
  · change (_*u)*(powK θ 1-powK θ (q*Q))=_
    rw [show powK θ 1=θ from mul_one θ,mul_assoc,mul_comm u,iu,mul_one]
  · intro d;rw [←ar.1,show Q=q*D from Nat.pow_succ' ..]
    change normalized one hd A hq d (q*D-D)=1
    exact pure_head one hd A hp size hq ⟨f*j,by dsimp only [D,q];rw [size,Nat.pow_mul]⟩ d
  · intro d
    have t:=tail d
    change oneCut one hd A hq d ((q-1)*(Q-D)+(Q-1))=(powK x (q-1)*z)*_ at t
    rw [ar.1,ar.2.1] at t
    simpa only [Nat.pow_zero,show ∀v:R,powK v 1=v from fun v=>mul_one v] using t

theorem diagonal_representation (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) :
    let q:=A.elems.length;let e:=q-1;let w:=q*e
    ∃x u:R, (θ-powK θ q)*x=1 ∧ (powK θ q-powK θ (q*q))*u=1 ∧
      Represents one hd hq w (fun d=>cutoff (powerSum A) d [e,e*e])
        (powK (lin θ) w*(Polynomial.consts.cast (powK x e*u)*nodeCandidate q q 0 q θ)) := by
  let q:=A.elems.length;let e:=q-1;let w:=q*e
  obtain ⟨x,ux,rx,tail⟩:=diagonal_tail one hd A hp size hq
  obtain ⟨u,iu⟩:=unit_gap one hd A hp size hq (a:=q) (b:=q*q) ⟨f,size⟩ ⟨0,by rw [Nat.pow_one]⟩
  have C:=rational_closed one hd;have rt:=theta_rational one hd
  have ru:=inverse_rational one hd (C.sub (C.pow rt _) (C.pow rt _)) iu
  refine ⟨x,u,ux,iu,?_⟩
  have qe:e+1=q:=by dsimp [e];omega
  have wt:e+e*e=w:=by rw [Nat.add_comm,←Nat.succ_mul,show e.succ=q from qe]
  have qq:q*e+q=q*q:=by rw [←Nat.mul_succ,show e.succ=q from qe]
  have ww:0<w:=Nat.mul_pos (by omega) (by dsimp [e];omega)
  have rr:=candidate_represents one hd A hp size hq e (e*e) w 0 1 1 (by simp) (by simpa only [Nat.pow_one] using qq) wt ww
    (powK x e*u) (powK x e) (C.mul (C.pow rx _) ru)
    (by simp only [Nat.pow_one];rw [mul_assoc,mul_comm u,iu,mul_one])
    (fun d=>by simpa only [Nat.mul_one] using pure_head one hd A hp size hq (B:=1) ⟨0,rfl⟩ d)
    (fun d=>by simpa only [product,pow_one_base,mul_one] using tail d)
  simpa only [Nat.pow_one] using rr

private theorem double_eulerian (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {a c w:Nat} (pa:0<a) (wt:a+c=w) (div:A.elems.length-1∣w)
    (num:Numerator one hd hq w (fun d=>cutoff (powerSum A) d [a,c])) : Weak.Eulerian A [a,c] := by
  have sw:[a,c].sum=w:=by simp [wt]
  unfold Weak.Eulerian;rw [sw]
  refine ⟨div,CarlitzCutoffLimits.euler_of_numerator one hd A hp size hq div _ _ ?_ num⟩
  intro j;refine ⟨j+1,fun D h i hi=>zeta_coefficient_stable A [c] pa (by omega)⟩

include one hd in
/-- Every positive word in the classified larger-field families is Eulerian
for the actual strict Thakur zeta values. -/
theorem larger_family_eulerian (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {W:Word} (pW:Positive W) (fam:FrobeniusDescent.LargerFamily p A.elems.length W) :
    Weak.Eulerian A W := by
  let q:=A.elems.length;let e:=q-1
  cases fam with
  | singleton n=>exact EvenSingleton.singleton_eulerian one hd A hp size hq (pW _ (by simp)) (Nat.dvd_mul_right ..)
  | canonical b k r=>
    have gp:0<p^b:=Nat.pow_pos (by have:=hp.1;omega)
    have qq:1<q^(k+1):=Nat.lt_of_lt_of_le hq (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q by omega) (show 1≤k+1 by omega))
    have lt:p^b<q^(k+1)*p^b:=by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right qq gp
    exact canonical_eulerian one hd A hp size hq ⟨b,rfl⟩ k rfl lt (r+1)
  | diagonal b=>
    have pe:0<e:=by dsimp only [e,q];omega
    have pos:Positive [e,e*e]:=by intro a mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with h|h <;> subst a;exact pe;exact Nat.mul_pos pe pe
    have wt:e+e*e=q*e:=by rw [Nat.add_comm,←Nat.succ_mul,show e.succ=q from by dsimp only [e];omega]
    obtain ⟨x,u,_,_,rep⟩:=diagonal_representation one hd A hp size hq
    have ev:=double_eulerian one hd A hp size hq pe wt (Nat.dvd_mul_left e q) ⟨_,rep⟩
    have sc:=(FrobeniusDescent.eulerian_frobenius A one hd hp size hq _ pos b).mpr ev
    change Weak.Eulerian A [e*p^b,e*(e*p^b)]
    change Weak.Eulerian A [p^b*e,p^b*(e*e)] at sc
    have eq:p^b*(e*e)=e*(e*p^b):=by ac_rfl
    rwa [Nat.mul_comm (p^b) e,eq] at sc
  | exceptional i j=>
    let D:=q^(j+1);let Q:=q^(j+1+1);let a:=e*D;let w:=q*Q-1
    have ar:=exceptional_arithmetic hq (j+1)
    change Q-D=a ∧ e*a+(Q-1)=w-a ∧ a+(w-a)=w ∧ 0<a ∧ 0<w-a at ar
    have pos:Positive [a,w-a]:=by intro z mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with h|h <;> subst z;exact ar.2.2.2.1;exact ar.2.2.2.2
    obtain ⟨x,z,u,_,_,_,rep⟩:=exceptional_representation one hd A hp size hq (j+1)
    have div:e∣w:=by
      have h:=power_gap_div hq (j+1+2) 1
      rw [Nat.mul_one,Nat.pow_succ' (n:=j+1+1)] at h;exact h
    have ev:=double_eulerian one hd A hp size hq ar.2.2.2.1 ar.2.2.1 div ⟨_,rep⟩
    have sc:=(FrobeniusDescent.eulerian_frobenius A one hd hp size hq _ pos i).mpr ev
    change Weak.Eulerian A [p^i*a,p^i*(w-a)] at sc
    change Weak.Eulerian A [e*(D*p^i),(q^(j+1+2)-1-a)*p^i]
    rw [show q^(j+1+2)=q*Q from Nat.pow_succ' ..,show e*(D*p^i)=p^i*a from by dsimp only [a];ac_rfl]
    rw [Nat.mul_comm (p^i) (w-a)] at sc;exact sc

end MZV.ThakurGauss
