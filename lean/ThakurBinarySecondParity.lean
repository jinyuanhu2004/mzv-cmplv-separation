import ThakurBinaryWeakPrimeFactor

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

def polynomialNode (a : T) (d : Nat) : Poly T := Polynomial.consts.cast a-powK Polynomial.Z d

theorem polynomialNode_val (a : T) (d : Nat) : (polynomialNode a d).val=nodeFactor d a := by
  change (@Polynomial.incl T _).cast (_-_)=_
  rw [map_sub,Polynomial.incl.pow];change Lift a-powK (X 1) d=_
  rw [Xpow,Nat.one_mul];rfl

theorem polynomialNode_eval (a t : T) (d : Nat) :
    (Polynomial.evaluate t).cast (polynomialNode a d)=a-powK t d := by
  unfold polynomialNode;rw [map_sub,Polynomial.eval_const,(Polynomial.evaluate t).pow,Polynomial.eval_Z]

theorem unit_zero_cancel {a x : T} (u : HasUnitInverse a) (ax : a*x=0) : x=0:=by
  obtain ⟨v,hv⟩:=u
  have h:=congrArg (v*·) ax
  simpa only [←mul_assoc,mul_comm v a,hv,one_mul,mul_zero] using h

private theorem divides_at_root (a b : T) (d : Nat)
    (ab : HasUnitInverse (b-a)) (aa : HasUnitInverse (a-powK a d))
    (F U V : Poly T) (he : nodeFactor 1 a*F.val+(nodeFactor 1 b*nodeFactor d a)*U.val=nodeFactor 1 a*V.val) :
    ∃S:Poly T,U.val=nodeFactor 1 a*S.val := by
  have eq:lin a*F+(lin b*polynomialNode a d)*U=lin a*V:=by
    apply Subtype.ext;change (lin a).val*F.val+((lin b).val*(polynomialNode a d).val)*U.val=(lin a).val*V.val
    simpa only [lin_series,polynomialNode_val] using he
  let E:=Polynomial.evaluate a
  have ev:=congrArg E.cast eq
  change E.cast (_+_)=E.cast (_*_) at ev
  rw [E.add,E.mul,E.mul,E.mul,E.mul,lin_eval,lin_eval,polynomialNode_eval,sub_eq_add_neg a a,add_neg,zero_mul,zero_add] at ev
  obtain ⟨S,us⟩:=divide_root a U (unit_zero_cancel (unit_mul ab aa) (ev.trans (zero_mul _)))
  refine ⟨S,?_⟩
  have v:=congrArg Subtype.val us
  change U.val=(lin a).val*S.val at v;rwa [lin_series] at v

/-- Removing the two forced roots and taking even coefficients gives a
degree-(m-1) equation over the same residue ring. -/
theorem second_parity_descent (ch : (1:T)+1=0) (a b : T) (unit : HasUnitInverse a) {m : Nat}
    (pos : 0<m) (ab : HasUnitInverse (b-a)) (aa : HasUnitInverse (a-powK a (2*m)))
    (U V : Series T) (bd : Bounded U (2*m)) (pv : isPoly V) (even : supported 2 0 V)
    (eq : nodeFactor 1 a*spread 2 U+(nodeFactor 1 b*nodeFactor (2*m) a)*U=nodeFactor 1 a*V) :
    ∃Q:Series T,Bounded Q (m-1) ∧
      (nodeFactor 1 a*nodeFactor 1 b)*spread 2 Q+(nodeFactor 1 (powK b 2)*nodeFactor m a)*Q=decimate 2 V := by
  have pos2:0<2:=by decide
  let U₀:Poly T:=⟨U,2*m,bd⟩
  obtain ⟨S,factor⟩:=divides_at_root a b (2*m) ab aa (spreadPoly 2 U₀) U₀ ⟨V,pv⟩ eq
  change U=nodeFactor 1 a*S.val at factor
  have bs:Bounded S.val (2*m-1):=by
    apply drop_degree (by decide : 0<1) a S.property
    rw [←factor,show 2*m-1+1=2*m by omega];exact bd
  have localEq:nodeFactor 2 a*spread 2 S.val+(nodeFactor 1 b*nodeFactor (2*m) a)*S.val=V:=by
    apply cancel_node_unit (by decide : 0<1) ⟨unit.choose,(mul_comm ..).trans unit.choose_spec⟩
    rw [mul_add,←spread_node pos2 1 a S.val,←factor]
    calc
      _ = nodeFactor 1 a*spread 2 U+(nodeFactor 1 b*nodeFactor (2*m) a)*U := by rw [factor];ac_rfl
      _ = _ := eq
  have ev:supported 2 0 (nodeFactor 1 b*S.val):=by
    apply even_strip a unit _ (w:=m) _ pos
    have evenFirst:supported 2 0 (nodeFactor 2 a*spread 2 S.val):=by rw [←spread_node pos2 1];exact even_spread _
    rw [show nodeFactor (2*m) a*(nodeFactor 1 b*S.val)=(nodeFactor 1 b*nodeFactor (2*m) a)*S.val by ac_rfl]
    exact even_remainder evenFirst even localEq
  let Q:=oddSection S.val
  have fact:S.val=nodeFactor 1 b*spread 2 Q:=odd_factor ch b _ ev
  have diamond:nodeFactor 1 b*nodeFactor 1 b=nodeFactor 2 (powK b 2):=by rw [square_factor ch,binary_factor ch]
  have right:(nodeFactor 1 b*nodeFactor (2*m) a)*(nodeFactor 1 b*spread 2 Q)=
      nodeFactor 2 (powK b 2)*(nodeFactor (2*m) a*spread 2 Q):=by rw [←diamond];ac_rfl
  refine ⟨Q,fun i hi=>bs (2*i+1) (by omega),?_⟩
  have step:=congrArg (decimate 2) localEq
  change decimate 2 (nodeFactor 2 a*spread 2 S.val)+decimate 2 ((nodeFactor 1 b*nodeFactor (2*m) a)*S.val)=_ at step
  rw [show 2=2*1 from rfl,decimate_node pos2,decimate_spread pos2,fact,right,
    show 2=2*1 from rfl,decimate_node pos2,decimate_node pos2,decimate_spread pos2,←mul_assoc,←mul_assoc] at step
  exact step

end MZV.ThakurVisibility.BinaryPole
