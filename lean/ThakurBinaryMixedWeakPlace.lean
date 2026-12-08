import ThakurBinaryMixedWeakSource
import ThakurBinarySaturatedReduced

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

/-- The normalized finite-prime forcing, with the actual weak prefix retained. -/
theorem mixed_weak_place (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {I : Word} {b k e : Nat} (P : Place K (k+1)) (big : 2≤k+1)
    (o : Obstruction A I b (2^(k+1)+e)) (odd : ¬2∣e) (cap : e+1<2^(k+1)-1)
    (ps : I.sum<2^(k+1)-1) (bs : b<2^(k+1))
    (nonres : ¬(2^(k+1)-1)∣(I.sum+b+(2^(k+1)+e))) :
    let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    let w:=I.sum+b+(2^(k+1)+e);let V:=P.rel one hd big
    ∃ (W : Poly R) (U Pb G J : Series P.R),
      Represents one hd hq I.sum (fun i=>Weak.inclusive A i I) W ∧ EqCoeffs V W.val U ∧
      EqCoeffs V (interpolator M (X 1) (b-1)) Pb ∧ EqCoeffs V (cutoffCoeff M (X 1) (e+1)) G ∧
      Bounded J w ∧ spread 2 J+powK (nodeFactor 1 P.α) w*J=orbitBand P.α 1 (k+1)*(Pb*(G*U)) := by
  let C:=2^(k+1);let w:=I.sum+b+(C+e);let N:=nodes one hd (by decide : 1<2);let M:=mapNodes constants N
  let B:=bracket 2 θ (k+1);let V:=P.rel one hd big;let α:=P.α
  obtain ⟨W,rep,U,wu⟩:=weak_regular one hd A size hq P big I o.data.positive o.data.prefixPeriods ps
  obtain ⟨Pb,rb⟩:=heads_at_place one hd P big (b-1) (by omega)
  have laws:=P.laws one hd big
  have inv (i : Nat) (l:i<k) :=P.inverse_bracket one hd big i (by omega)
  let u:=fun i=>if h:i<k then (inv i h).choose else 0
  have ur (i : Nat) (l:i<k) : V (N.inv i) (u i):=by dsimp only [u];rw [dif_pos l];exact (inv i l).choose_spec.1
  have un (i : Nat) (l:i<k) : HasUnitInverse (u i):=by refine ⟨factor α (i+1),?_⟩;dsimp only [u];rw [dif_pos l,mul_comm];exact (inv i l).choose_spec.2
  have ser:=series_rel laws
  have cc:(1:R)+1=0:=by simpa only using BinaryPlace.char_two one hd A size (1:R)
  have ch:(1:P.R)+1=0:=P.characteristic
  have source:(1:Series R)+1=0:=by change (constants.cast 1+constants.cast 1:Series R)=0;rw [←constants.add,cc,constants.zero]
  have target:(1:Series P.R)+1=0:=by change (constants.cast 1+constants.cast 1:Series P.R)=0;rw [←constants.add,ch,constants.zero]
  have po:EqCoeffs V M.t (Lift α):=mono_rel laws 0 (P.theta one hd big)
  have var:EqCoeffs V (X 1) (X 1):=mono_rel laws 1 laws.one
  have orb:powK (Lift α) C=Lift α:=by rw [←constants.pow];exact congrArg Lift P.fixed
  obtain ⟨G,rg,pole⟩:=singleton_residue ser source M (X 1) (Lift α) (X 1) po var target (binary_frobenius target)
    (fun i=>Lift (u i)) (k:=k) (fun i l=>mono_rel laws 0 (ur i l)) orb e odd cap
  have liftB:bracket 2 M.t (k+1)=Lift B:=by
    change bracket 2 (constants.cast θ) (k+1)=constants.cast (bracket 2 θ (k+1));rw [bracket,bracket,map_sub,map_iter]
  have fromInv (i : Nat) : invPowers (fun i=>Lift (u i)) i=Lift (invPowers u i):=by
    induction i with
    | zero=>exact constants.one.symm
    | succ i ih=>change Lift (u i)*powK _ 2=constants.cast (u i*powK _ 2);rw [ih,constants.mul,constants.pow]
  let σ:=powK (invPowers u k) 2
  rw [liftB,fromInv,←constants.pow] at pole
  let F:=interpolator M (X 1) (b-1)*(W.val*cutoffCoeff M (X 1) (C+e))
  let T:=Pb*(G*U);let E:=(Lift σ*orbitBand α 1 (k+1))*T
  have fg : EqCoeffs V (Lift B*F) E:=by
    have z:=ser.mul rb (ser.mul wu pole)
    rw [linear_band ch] at z
    change EqCoeffs V _ (Pb*(U*((Lift σ*orbitBand α 1 (k+1))*G))) at z
    dsimp only [F,E,T];refine Eq.mp ?_ z;congr 1 <;> ac_rfl
  obtain ⟨g,bg,_,ge⟩:=mixed_weak_source one hd A size hq o W rep
  change Bounded g (w/(2-1)) at bg;simp only [Nat.reduceSub,Nat.div_one] at bg
  change spread 2 g=powK (nodeFactor 1 θ) w*g+F at ge
  let H:=Lift B*g
  have bh:Bounded H w:=by intro i hi;dsimp only [H];rw [lift_coeff,bg i hi,mul_zero]
  have eh:spread 2 H=powK (nodeFactor 1 θ) w*H+Lift B*F:=by
    dsimp only [H];rw [spread_scale,ge,mul_add];congr 1;ac_rfl
  obtain ⟨J,_,bj,ej⟩:=nonresonant_solution one hd P big cc nonres H _ E bh eh fg
  have invU (i : Nat) (l:i≤k) : HasUnitInverse (invPowers u i):=by
    induction i with
    | zero=>exact ⟨1,mul_one _⟩
    | succ i ih=>exact unit_mul (un i (by omega)) (unit_pow (ih (by omega)) 2)
  obtain ⟨z,iz⟩:=unit_pow (invU k (Nat.le_refl _)) 2
  refine ⟨W,U,Pb,G,Lift z*J,rep,wu,rb,rg,?_,?_⟩
  · intro i hi;rw [lift_coeff,bj i hi,mul_zero]
  · let D:=powK (nodeFactor 1 α) w
    have cancel:D*J+D*J=0:=by
      have eq:=congrArg (fun x:Series P.R=>x*(D*J)) target
      simpa only [add_mul,one_mul,zero_mul] using eq
    have je:spread 2 J+D*J=E:=by
      rw [ej];change D*J+E+D*J=E;rw [add_comm (D*J) E,add_assoc,cancel,add_zero]
    change spread 2 (Lift z*J)+D*(Lift z*J)=orbitBand α 1 (k+1)*T
    rw [spread_scale,show D*(Lift z*J)=Lift z*(D*J) by ac_rfl,←mul_add,je]
    dsimp only [E]
    calc _=(Lift z*Lift σ)*(orbitBand α 1 (k+1)*T):=by ac_rfl
         _=_:=by rw [←constants.mul,mul_comm z σ,iz,constants.one,one_mul]

end MZV.ThakurVisibility.BinaryPole
