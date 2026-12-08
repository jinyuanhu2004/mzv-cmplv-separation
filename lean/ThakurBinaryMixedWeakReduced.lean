import ThakurBinaryMixedWeakPlace

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape BinaryPrime TerminalLucas
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {T : Type v} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x+y) := ⟨add_comm⟩

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

private theorem orbit_power {S : Type v} [CutoffRing S] (ch : (1:S)+1=0) (α : S) (n : Nat)
    (fixed : powK α (2^n)=α) : powK (nodeFactor 1 α) (2^n)=nodeFactor (2^n) α:=by
  have cs:(1:Series S)+1=0:=by change (constants.cast 1+constants.cast 1:Series S)=0;rw [←constants.add,ch,constants.zero]
  have pow (i : Nat) : powK (nodeFactor 1 α) (2^i)=Lift (powK α (2^i))+X (2^i):=by
    induction i with
    | zero=>rw [binary_factor ch];change (_+_)*1=Lift (α*1)+X 1;rw [mul_one,mul_one]
    | succ i ih=>rw [Nat.pow_succ,←pow_iters,ih,(binary_frobenius cs).add,←constants.pow,pow_iters,Xpow]
  rw [pow,fixed,binary_factor ch]

/-- Removing the full Frobenius orbit lowers both the gauge exponent and its degree by N−1. -/
theorem mixed_weak_reduced (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {I : Word} {b k e : Nat} (P : Place K (k+1)) (big : 2≤k+1)
    (o : Obstruction A I b (2^(k+1)+e)) (odd : ¬2∣e) (cap : e+1<2^(k+1)-1)
    (ps : I.sum<2^(k+1)-1) (bs : b<2^(k+1))
    (nonres : ¬(2^(k+1)-1)∣(I.sum+b+(2^(k+1)+e))) (wide : 2^(k+1)≤I.sum+b+(2^(k+1)+e)) :
    let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    let w:=I.sum+b+(2^(k+1)+e);let V:=P.rel one hd big
    ∃ (W : Poly R) (U Pb G J : Series P.R),
      Represents one hd hq I.sum (fun i=>Weak.inclusive A i I) W ∧ EqCoeffs V W.val U ∧
      EqCoeffs V (interpolator M (X 1) (b-1)) Pb ∧ EqCoeffs V (cutoffCoeff M (X 1) (e+1)) G ∧
      Bounded J (w-(2^(k+1)-1)) ∧ spread 2 J+powK (nodeFactor 1 P.α) (w-(2^(k+1)-1))*J=Pb*(G*U) := by
  let C:=2^(k+1);let w:=I.sum+b+(C+e);let α:=P.α
  let D:=nodeFactor 1 α
  obtain ⟨W,U,Pb,G,J,rep,wu,rb,rg,bj,ej⟩:=mixed_weak_place one hd A size hq P big o odd cap ps bs nonres
  have pc:0<C:=Nat.pow_pos (by decide)
  have wc:C≤w:=wide
  have plus:C+(w-C)=w:=by omega
  have ex:1+(w-C)=w-(C-1):=by omega
  have deg:w-(C-1)+(C-1)=w:=by omega
  have opd:powK D C=nodeFactor C α:=orbit_power P.characteristic α _ P.fixed
  have fac:powK D w=nodeFactor C α*powK D (w-C):=by
    rw [←opd,←FieldMoments.pow_add,plus]
  have lin:D*powK D (w-C)=powK D (w-(C-1)):=by rw [←ex,Nat.add_comm 1];rfl
  have polys (s : Nat) : isPoly (powK D s):=by
    induction s with
    | zero=>exact ⟨0,Carlitz.Analytic.bounded_X 0⟩
    | succ s ih=>exact isPoly_mul (isPoly_node ..) ih
  have sp:isPoly Pb:=⟨_,specialized_bound one hd P big (interpolator_bounded (by decide:1<2) _ (b-1)) rb⟩
  have sg:isPoly G:=⟨_,specialized_bound one hd P big (cutoff_bounded (by decide:1<2) _ (e+1)) rg⟩
  have su:isPoly U:=⟨_,specialized_bound one hd P big rep.1 wu⟩
  change spread 2 J+powK D w*J=_ at ej;rw [fac] at ej
  obtain ⟨S,bsS,_,eq⟩:=orbit_descent α P.characteristic (P.alpha_unit big) (k+1) (w-(C-1)) J
    (powK D (w-C)) (Pb*(G*U)) (polys _) (isPoly_mul sp (isPoly_mul sg su)) (by change Bounded J (w-(C-1)+(C-1));rw [deg];exact bj) ej
  rw [show nodeFactor 1 α*powK D (w-C)=powK D (w-(C-1)) from lin] at eq
  exact ⟨W,U,Pb,G,S,rep,wu,rb,rg,bsS,eq⟩

end MZV.ThakurVisibility.BinaryPole
