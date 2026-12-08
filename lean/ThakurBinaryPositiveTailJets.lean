import ThakurBinaryPositivePairs
import ThakurBinaryTailJetAgreement
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K) (A:Alphabet K) (size:A.elems.length=2)
local notation "R" => Coefficient one hd
local notation "q₀" => A.elems.length
local instance : CutoffRing R := ambientRing one hd
include size
theorem binary_positive_tail_jet (hq:1<q₀) {J:Word} (pos:PositiveFamily J) :
    ∃B g:Nat,∃s:Bool,0<g ∧ g<B ∧ lastOrder J=B*2^(J.length-1) ∧ J.sum+g=lastOrder J ∧
      (s=true→J.length=2 ∧ 0<B/2 ∧ B=2*(B/2) ∧ g<B/2) ∧
      ∃Q:Poly R,Represents one hd hq J.sum (fun n=>cutoff (powerSum A) n J) Q ∧ ∀b,
        ((firstChart one hd).cast (headPoly one hd hq b*Q)).coeff (lastOrder J)=(incl one hd).cast
          (if s then exceptionalCoefficient B (B/2) (lastOrder J) g else reciprocalGap (lastOrder J-g)) := by
  have term {J:Word} {B g r:Nat} (pf:RegularTail one hd A (p:=2) hq J B g r) :
      lastOrder J=B*q₀^r:=by
    obtain ⟨U,c,z,e,_,_⟩:=pf.profile
    have eq:J=U++[c]:=by simpa only [size,Nat.reduceSub,Nat.one_mul] using z
    rw [eq,lastOrder_snoc];simpa only [size] using e
  rcases positive_forms pos size with ⟨i,j,r,rfl⟩|⟨i,j,rfl⟩
  · let g:=2^i;let B:=q₀^(j+1)*g;let W:=word q₀ B g (r+1);let V:=B*q₀^(r+1)
    have pg:0<g:=Nat.pow_pos (by decide)
    have gb:g<B:=by
      dsimp only [B];simpa only [Nat.pow_zero,Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_of_lt hq (by omega:0<j+1)) pg
    have data:=canonical_regular one hd A prime_two (f:=1) size hq ⟨i,rfl⟩ j r rfl gb
    have tm:lastOrder W=V:=term data
    have wt:=data.weight
    have mass:W.sum+g=lastOrder W:=by
      rw [tm,wt,Nat.sub_add_cancel (Nat.le_trans (by omega:g≤B) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))]
    have norm:lastOrder W=B*2^(W.length-1):=by rw [tm,data.length];change B*q₀^(r+1)=_;rw [size];rfl
    obtain ⟨Q,rq⟩:=canonical_numerator one hd A prime_two (f:=1) size hq ⟨i,rfl⟩ j (B:=B) rfl (r+1)
    refine ⟨B,g,false,pg,gb,norm,mass,(fun e=>by cases e),Q,wt ▸ rq,?_⟩
    intro b
    have je:=canonical_head_coefficient one hd A prime_two (f:=1) size hq ⟨i,rfl⟩ j (B:=B) rfl gb (r+1) b Q rq
    have negK (x:K):-x=x:=by
      have ch:=(characteristic_of_prime_power A one hd prime_two (f:=1) size).vanishes
      change ((0:K)+1)+1=0 at ch;rw [zero_add] at ch
      apply Eq.symm;apply neg_unique
      simpa only [add_mul,one_mul,zero_mul] using congrArg (·*x) ch
    change ((firstChart one hd).cast _).coeff (lastOrder W)=(incl one hd).cast (reciprocalGap (lastOrder W-g))
    rw [tm];simpa only [negK,pow_one_base,show Lift (1:K)=1 from constants.one,one_mul] using je
  · let W:=noncanonicalDouble q₀ i j
    obtain ⟨B,D,g,reg,jet⟩:=exceptional_profiled_double one hd A prime_two (f:=1) size hq i j
    have pg:=reg.positive;have pd:=jet.positive.1;have gd:=jet.firstWindow rfl
    have sc:B=2*D:=by simpa only [size] using jet.scale
    have half:B/2=D:=by omega
    have len:W.length=2:=reg.length
    have tmp:lastOrder W=B*q₀^1:=term reg
    have tm:lastOrder W=q₀*B:=by rwa [Nat.pow_one,Nat.mul_comm B] at tmp
    have wtmp:W.sum=B*q₀^1-g:=reg.weight
    have wt:W.sum=q₀*B-g:=by rwa [Nat.pow_one,Nat.mul_comm B] at wtmp
    have gb:g<B:=by omega
    have mass:W.sum+g=lastOrder W:=by rw [wt,tm,size];omega
    have norm:lastOrder W=B*2^(W.length-1):=by rw [tm,len,size];omega
    obtain ⟨Q,rq,_,je⟩:=jet.numerator
    refine ⟨B,g,true,pg,gb,norm,mass,fun _=>⟨len,by omega,by omega,by omega⟩,Q,wt ▸ rq,?_⟩
    intro b
    change ((firstChart one hd).cast _).coeff (lastOrder W)=(incl one hd).cast (exceptionalCoefficient B (B/2) (lastOrder W) g)
    rw [tm,half];exact je b

end MZV.ThakurGauss
