import ThakurBinaryReducedReversal
import ThakurBinaryOrbitDescent
import ThakurCriticalTransport

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace CarlitzPellarin ValueAlgebra BinaryPole ThakurGauss
open CarlitzCanonical.Polynomial (Poly)
variable {R : Type u} [CutoffRing R]
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x+y) := ⟨add_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x+y) := ⟨add_comm⟩

private theorem zero_band (α:R) (s n:Nat) : band α 0 s n=1:=by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>rw [band,powK,one_mul,ih]

def cm (i:Nat) (c:R) : Poly R:=Polynomial.consts.cast c*powK Polynomial.Z i

theorem val_cm (i:Nat) (c:R) : (cm i c).val=monomial i c:=by
  change Polynomial.incl.cast (Polynomial.consts.cast c*powK Polynomial.Z i)=_
  rw [Polynomial.incl.mul,Polynomial.incl.pow]
  change monomial 0 c*powK (CarlitzSubspace.X 1) i=_
  rw [Xpow,Nat.one_mul];change monomial 0 c*monomial i 1=_
  rw [mono_mul,Nat.zero_add,mul_one]

theorem eval_cm (a:R) (i:Nat) (c:R) : (Polynomial.evaluate a).cast (cm i c)=c*powK a i:=by
  rw [cm,(Polynomial.evaluate a).mul,Polynomial.eval_const,(Polynomial.evaluate a).pow,Polynomial.eval_Z]

theorem zero_deficit_root (ch:(1:R)+1=0) (α:R) {n:Nat} (np:0<n)
    {S:Series R} (F:Poly R) (bS:Bounded S (2^n)) (bF:Bounded F.val (2^n))
    (eq:spread 2 S+powK (nodeFactor 1 α) (2^n)*S=F.val) (van:(Polynomial.evaluate α).cast F=0) :
    HasRoot F α (2^n):=by
  let N:=2^n
  let a:=S.coeff 0
  let b:=S.coeff N
  let J:=Polynomial.consts (R:=R)
  let Z:Poly R:=Polynomial.Z
  let P:Poly R:=J.cast a+cm N b
  have Np:0<N:=Nat.pow_pos (by decide)
  have jet:=reduced_reversal ch α (d:=0) np (k:=N) (Nat.add_zero N) Np bS bF eq
  have rep:S=P.val:=by
    apply Series.ext;funext i
    change S.coeff i=(monomial 0 a).coeff i+(cm N b).val.coeff i
    rw [val_cm];change _=(if i=0 then a else 0)+(if i=N then b else 0)
    by_cases zi:i=0
    · subst i;rw [if_pos rfl,if_neg (by omega),add_zero]
    by_cases ei:i=N
    · subst i;rw [if_neg (by omega),if_pos rfl,zero_add]
    rw [if_neg zi,if_neg ei,add_zero]
    by_cases li:i<N
    · have h:=jet (N-i) (by change N-i<N;omega)
      rw [zero_band] at h
      change (if N-i≤N then _ else 0)=b*(if N-i=0 then 1 else 0) at h
      rw [if_pos (by omega),Nat.sub_sub_self (by omega),if_neg (by omega),mul_zero] at h;exact h
    · exact bS _ (by change N<i;omega)
  have spreadrep:spread 2 S=(J.cast a+cm (2*N) b).val:=by
    rw [rep];change spread 2 (monomial 0 a+(cm N b).val)=monomial 0 a+(cm (2*N) b).val
    rw [binary_spread_add,val_cm,val_cm,binary_spread_monomial,binary_spread_monomial]
  let T:=lin α
  let U:=powK T N
  have uval:U.val=powK (nodeFactor 1 α) N:=by
    change Polynomial.incl.cast (powK T N)=_;rw [Polynomial.incl.pow];exact congrArg (powK · N) (lin_series α)
  have relation:F=J.cast a+cm (2*N) b+U*P:=by
    apply Subtype.ext
    change F.val=(J.cast a+cm (2*N) b).val+U.val*P.val
    rw [←spreadrep,uval,←rep,eq]
  let E:=Polynomial.evaluate α
  have t0:E.cast T=0:=by rw [lin_eval,sub_eq_add_neg,add_neg]
  have u0:E.cast U=0:=by change E.cast (powK T N)=0;rw [E.pow,t0,pow_zero_base Np]
  have root : a+b*powK α (2*N)=0:=by
    rw [relation,E.add,E.mul,u0,zero_mul,add_zero,E.add,Polynomial.eval_const,eval_cm] at van
    exact van
  have cp:(1:Poly R)+1=0:=by rw [←J.one,←J.add,ch,J.zero]
  have fp:=iter_frobenius (binary_frobenius cp) (show 0<n+1 by omega)
  have upow:U*U=J.cast (powK α (2*N))+powK Z (2*N):=by
    have nt : 2^(n+1)=2*N:=Nat.pow_succ' ..
    have negZ : -Z=Z:=(neg_unique (twice cp Z)).symm
    change powK T N*powK T N=_
    rw [←FieldMoments.pow_add,show N+N=2*N by omega,←nt]
    change powK (J.cast α-Z) (2^(n+1))=_
    rw [sub_eq_add_neg,negZ,fp.add,←J.pow]
  have negp : a=b*powK α (2*N):=(neg_unique root).trans (neg_unique (twice ch _)).symm
  refine ⟨J.cast b*U+P,?_⟩
  change F=U*(J.cast b*U+P)
  rw [relation,mul_add U (J.cast b*U) P]
  apply congrArg (·+U*P)
  rw [show U*(J.cast b*U)=J.cast b*(U*U) by ac_rfl,upow,mul_add (J.cast b),←J.mul,←negp];rfl

end MZV.ThakurVisibility.BinaryPrime
