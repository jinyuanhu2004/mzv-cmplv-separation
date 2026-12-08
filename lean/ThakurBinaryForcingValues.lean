import ThakurBinaryForcingRoots
import ThakurBinaryPlaceGauges

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCutoffInterpolation CarlitzSubspace CarlitzPellarin
open ValueAlgebra BinaryPrime ThakurGauss OrdinaryGauge WordCuts BinaryShape
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "N₂" => nodes one hd (by decide : 1<2)
local notation "X₁" => CarlitzSubspace.X 1
local instance : CutoffRing R := ambientRing one hd

private theorem head_change {q:Nat} (size:q=2) (hq:1<q) (b:Nat):
    headPoly one hd hq b=headPoly one hd (by decide : 1<2) b:=by subst q;rfl

private noncomputable def gc {q:Nat} (hq:1<q) (e:Nat):Poly R:=
  cutoffCoeff (mapNodes Polynomial.consts (nodes one hd hq)) Polynomial.Z (e+1)

private theorem gc_val {q:Nat} (hq:1<q) (e:Nat):
    (gc one hd hq e).val=cutoffCoeff (mapNodes constants (nodes one hd hq)) X₁ (e+1):=by
  change (@Polynomial.incl R _).cast (cutoffCoeff _ _ _)=_;rw [map_cutoffCoeff];rfl

private theorem gc_at {q:Nat} (hq:1<q) (e:Nat) (y:R):
    (Polynomial.evaluate y).cast (gc one hd hq e)=cutoffCoeff (nodes one hd hq) y (e+1):=by
  rw [gc,map_cutoffCoeff,Polynomial.eval_Z]
  have eq (N:Nodes R q):mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N:=by
    cases N with | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
  rw [eq]

private theorem gc_change {q:Nat} (size:q=2) (hq:1<q) (e:Nat):
    gc one hd hq e=gc one hd (by decide:1<2) e:=by subst q;rfl

theorem cutoff_source_values (A:Alphabet K) (size:A.elems.length=2) (e:Nat):
    let G:=gc one hd (by decide:1<2) e
    (Polynomial.evaluate θ).cast G=0 ∧
      (Polynomial.evaluate (powK θ 2)).cast G=powK (powK θ 2+θ) (e+1):=by
  let hq:1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  let N:=nodes one hd hq
  have f:=ambient_frobenius one hd A prime_two sz hq
  have zero:=initial f.1 N e
  have next:=actual_cutoff one hd A prime_two sz hq 1 e (by rw [size];exact Nat.one_dvd _)
  have c1:cutoff (powerSum A) 1 [e+1]=1:=by
    rw [cutoff_succ_cons];change 0+powerSum A 0 (e+1)*1=1
    rw [Carlitz.powerSum_zero,mul_one,zero_add]
  rw [c1,(incl one hd).one,mul_one] at next
  have t:ell N 1=powK θ 2+θ:=by
    change -(powK θ A.elems.length-θ)*1=_
    rw [size,mul_one,sub_eq_add_neg,BinaryPlace.neg_same one hd A size,BinaryPlace.neg_same one hd A size]
  change cutoffCoeff N (powK θ A.elems.length) (e+1)=powK (ell N 1) (e+1) at next
  rw [show powK θ A.elems.length=powK θ 2 from congrArg (powK θ) size,t] at next
  dsimp only;rw [←gc_change one hd size hq e,gc_at,gc_at];exact ⟨zero,next⟩

theorem head_source_one (A:Alphabet K) (size:A.elems.length=2) (b:Nat):
    (Polynomial.evaluate θ).cast (headPoly one hd (by decide:1<2) b)=1:=by
  let hq:1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  obtain ⟨f,fs⟩:=ambient_frobenius one hd A prime_two sz hq
  rw [←head_change one hd size hq,head_at]
  exact at_theta A one hd f fs _ (base one hd) b

theorem binary_head_bound_at_rank (A:Alphabet K) (size:A.elems.length=2) {n a b:Nat} (lt:a<n)
    (head:b+2^a=2^n) :
    Bounded (interpolator (mapNodes constants N₂) X₁ (b-1)) (2^n-2*2^a):=by
  let hq:1<A.elems.length:=by omega
  let j:=n-a-1;let h:=2^a
  have pos:0<h:=Nat.pow_pos (by decide)
  have dd:2^a<2^n:=Nat.pow_lt_pow_of_lt (by decide) lt
  have bp:0<b:=by omega
  have ex:j+1+a=n:=by dsimp only [j];omega
  have numer:A.elems.length^(j+1)*h=2^n:=by rw [size,←Nat.pow_add,ex]
  have sz:A.elems.length=2^1:=by simpa using size
  have bd:=canonical_head_degree one hd A prime_two sz hq (b-1) j h ⟨a,rfl⟩ (by rw [numer];omega)
  rw [head_change one hd size hq,head_val,size] at bd
  have ellbin(i:Nat):ellDegree 2 i+2=2*2^i:=by
    induction i with
    | zero=>rfl
    | succ i ih=>rw [ellDegree,Nat.pow_succ];omega
  have pe:h*(ellDegree 2 j+2)=2^n:=by
    rw [ellbin,Nat.mul_comm 2 (2^j),←Nat.pow_succ,Nat.mul_comm h (2^(j+1))]
    rwa [size] at numer
  rw [Nat.mul_add,Nat.mul_comm h 2] at pe
  have bound:h*ellDegree 2 j=2^n-2*2^a:=by dsimp only [h] at pe ⊢;omega
  rwa [bound] at bd

theorem weak_source_one (A:Alphabet K) {q:Nat} (hq:1<q) (P:Word) (H:Poly R)
    (rep:Represents one hd hq P.sum (fun i=>Weak.inclusive A i P) H):
    (Polynomial.evaluate θ).cast H=1:=by
  have v:=rep.2.2 0
  change (Polynomial.evaluate θ).cast H=powK 1 P.sum*(incl one hd).cast (Weak.inclusive A 0 P) at v
  rw [Weak.inclusive_initial,pow_one_base,(incl one hd).one,mul_one] at v;exact v

theorem regular_head_one (A:Alphabet K) (size:A.elems.length=2) {n:Nat} (P:Place K n) (big:2≤n)
    (b:Nat) (B:Poly P.R) (reg:EqCoeffs (P.rel one hd big) (interpolator (mapNodes constants N₂) X₁ b) B.val):
    (Polynomial.evaluate P.α).cast B=1:=by
  rw [←head_val one hd (by decide:1<2)] at reg
  have h:=polynomial_eval_rel (P.laws one hd big) reg (P.theta one hd big)
  rw [head_source_one one hd A size] at h
  exact P.functional one hd big h (P.laws one hd big).one

theorem regular_cutoff_values (A:Alphabet K) (size:A.elems.length=2) {n:Nat} (P:Place K n) (big:2≤n)
    (e:Nat) (G:Poly P.R) (reg:EqCoeffs (P.rel one hd big) (cutoffCoeff (mapNodes constants N₂) X₁ (e+1)) G.val):
    Bounded G.val (2*(e+1)) ∧ (Polynomial.evaluate P.α).cast G=0 ∧
    (Polynomial.evaluate (powK P.α 2)).cast G=powK (factor P.α 1) (e+1):=by
  let laws:=P.laws one hd big
  have pt:=P.theta one hd big
  refine ⟨specialized_bound one hd P big (by simpa using cutoff_bounded (by decide : 1<2) N₂ (e+1)) reg,?_⟩
  rw [←gc_val one hd (by decide:1<2)] at reg
  have g0:=polynomial_eval_rel laws reg pt
  have g1:=polynomial_eval_rel laws reg (map_pow laws pt 2)
  have v:=cutoff_source_values one hd A size e
  rw [v.1] at g0;rw [v.2] at g1
  exact ⟨P.functional one hd big g0 laws.zero,
    P.functional one hd big g1 (map_pow laws (laws.add (map_pow laws pt 2) pt) (e+1))⟩

theorem regular_weak_one (A:Alphabet K) {q n:Nat} (hq:1<q) (P:Place K n) (big:2≤n)
    (w:Word) (H:Poly R) (J:Poly P.R) (rep:Represents one hd hq w.sum (fun i=>Weak.inclusive A i w) H)
    (reg:EqCoeffs (P.rel one hd big) H.val J.val): (Polynomial.evaluate P.α).cast J=1:=by
  have v:=polynomial_eval_rel (P.laws one hd big) reg (P.theta one hd big)
  rw [weak_source_one one hd A hq w H rep] at v
  exact P.functional one hd big v (P.laws one hd big).one

/-- The exact reduced forcing, with every finite-place degree and
multiplicity test needed by the odd-excess argument. -/
theorem regular_forcing (A:Alphabet K) (size:A.elems.length=2) {q n a b e d:Nat}
    (hq:1<q) (q2:q=2) (π:Place K n) (big:2≤n) (lt:a<n) (head:b+2^a=2^n)
    (w:Word) (wp:0<w.sum) (gap:w.sum+e+(d+1)=2^a)
    (H:Poly R) (rep:Represents one hd hq w.sum (fun j=>Weak.inclusive A j w) H)
    (B G J:Series π.R)
    (rb:EqCoeffs (π.rel one hd big) (interpolator (mapNodes constants N₂) X₁ (b-1)) B)
    (rg:EqCoeffs (π.rel one hd big) (cutoffCoeff (mapNodes constants N₂) X₁ (e+1)) G)
    (rh:EqCoeffs (π.rel one hd big) H.val J) :
    ∃F:Poly π.R, F.val=B*(G*J) ∧ Bounded F.val (2^n-2*d) ∧ F.val≠0 ∧
      (Polynomial.evaluate π.α).cast F=0 ∧ ¬HasRoot F π.α (2^n):=by
  let N:=2^n
  let h:=2^a
  have cap:2*h≤N:=by
    have v:=Nat.pow_le_pow_right (by decide:0<2) (show a+1≤n by omega)
    rwa [Nat.pow_succ'] at v
  have bb:=specialized_bound one hd π big (binary_head_bound_at_rank one hd A size lt head) rb
  have bg:Bounded G (2*(e+1)):=specialized_bound one hd π big (by simpa using cutoff_bounded (by decide:1<2) N₂ (e+1)) rg
  have bh:Bounded J (2*w.sum):=by
    have v:=specialized_bound one hd π big rep.1 rh;simpa only [q2,Nat.reduceSub,Nat.div_one] using v
  let BP:Poly π.R:=⟨B,_,bb⟩
  let GP:Poly π.R:=⟨G,_,bg⟩
  let JP:Poly π.R:=⟨J,_,bh⟩
  let E:=Polynomial.evaluate π.α
  have guard:E.cast (BP*JP)=1:=by
    rw [E.mul,regular_head_one one hd A size π big (b-1) BP rb,regular_weak_one one hd A hq π big w H JP rep rh,mul_one]
  have data:=regular_cutoff_values one hd A size π big e GP rg
  have facts:=forcing_roots π big (BP*JP) GP (σ:=1) ⟨1,mul_one _⟩ guard data.2.1 data.2.2 data.1
  dsimp only at facts
  rw [Polynomial.consts.one,one_mul] at facts
  let F:=BP*(GP*JP)
  have swap:(BP*JP)*GP=F:=by dsimp only [F];rw [mul_assoc,mul_comm JP GP]
  rw [swap] at facts
  have cap':2*2^a≤2^n:=cap
  refine ⟨F,rfl,?_,facts.1,facts.2.1,facts.2.2 (by omega)⟩
  have bound:=bounded_mul bb (bounded_mul bg bh)
  change Bounded (B*(G*J)) _
  exact fun i hi=>bound i (by omega)

end MZV.ThakurVisibility.BinaryPole
