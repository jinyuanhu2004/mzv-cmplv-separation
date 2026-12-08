import ThakurExceptionalFactors
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts BinaryFactors
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

set_option maxHeartbeats 900000 in
theorem upper_charts {q Q g:Nat} (hq:1<q) (_pQ:0<Q) (small:g<q*Q) (u:R)
    (inv:(powK θ g-powK θ (q*Q))*u=1) :
    Reduction one hd ((dilate θ).cast (upperFactor one hd q Q u).val) (Lift (-1:R)) ∧
      ChartBound one hd ((dilate (powK θ q)).cast (upperFactor one hd q Q u).val) 0 := by
  have s:=normalized_scalar one hd (q:=q) hq small 0 u (by simpa only [Nat.pow_zero,Nat.mul_one,fixedProduct,mul_one] using inv)
  simp only [Nat.pow_zero,Nat.mul_one,show ∀v:R,powK v 1=v from fun v=>mul_one v] at s
  let T:=powK θ q
  let xin:=xpower one hd q
  have xt:xin*T=1:=by rw [mul_comm];exact theta_exponents one hd q
  have gen (m:Nat) (le:m≤q) : Reduction one hd ((dilate (powK θ m)).cast (upperFactor one hd q Q u).val)
      (Lift (-1:R)*powK (1-(if q-m=0 then 1 else 0)*X 1) Q):=by
    let D:=dilate (powK θ m)
    have val:D.cast (upperFactor one hd q Q u).val=
      Lift u*powK (Lift T-Lift (powK θ m)*X 1) Q:=by
      change D.cast (Lift u*(Polynomial.incl.cast (powK _ Q)))=_
      rw [D.mul,Polynomial.incl.pow,D.pow,dilate_lift]
      change Lift u*powK (D.cast (Lift T-X 1)) Q=_
      rw [map_sub D,dilate_lift (powK θ m) T,dilate_x (powK θ m)]
    have e:xin*powK θ m=xpower one hd (q-m):=shifted_theta one hd le
    have lin:Lift xin*(Lift T-Lift (powK θ m)*X 1)=1-Lift (xpower one hd (q-m))*X 1:=by
      rw [mul_sub,←mul_assoc,←constants.mul,←constants.mul,xt,constants.one,e]
    have tm:powK θ (q*Q)*powK xin Q=1:=by rw [←pow_iters,←pow_mul,mul_comm (powK θ q),xt,pow_one_base]
    have scalar:Lift u=Lift (u*powK θ (q*Q))*powK (Lift xin) Q:=by
      rw [←constants.pow,←constants.mul,mul_assoc,tm,mul_one]
    have qr:=((x_red one hd (q-m)).mul one hd (Reduction.scaleX one hd 1))
    have rr:= ((Reduction.oneR one hd).sub one hd qr).pow one hd Q
    rw [←lin] at rr
    rw [val,scalar,mul_assoc,←pow_mul]
    exact s.mul one hd rr
  have first:=gen 1 (by omega)
  rw [show powK θ 1=θ from mul_one θ,if_neg (by omega),zero_mul,sub_eq_add_neg,neg_zero,add_zero,pow_one_base,mul_one] at first
  exact ⟨first,(gen q (Nat.le_refl q)).actual one hd⟩

private theorem tail_power {T:Type v} [CutoffRing T] (c:T) (v n r:Nat) :
    powK (tailMonomial c v n) r=tailMonomial (powK c r) (v*r) (n*r):=by
  simp only [tailMonomial,pow_mul,pow_iters,ScalarMap.pow]

private theorem tail_multiply {T:Type v} [CutoffRing T] (c b:T) (v n w t:Nat) :
    tailMonomial c v n*tailMonomial b w t=tailMonomial (c*b) (v+w) (n+t):=by
  simp only [tailMonomial,ScalarMap.mul,FieldMoments.pow_add];ac_rfl

theorem chart_product_model (P G H:Poly R) (q Q g v n w t r:Nat)
    (hq:1<q) (pQ:0<Q) (small:g<q*Q) (u:R) (inv:(powK θ g-powK θ (q*Q))*u=1)
    (c b:K) (eq:P=upperFactor one hd q Q u*(powK G r*H))
    (rg:Reduction one hd ((dilate θ).cast G.val) ((coefficientMap (base one hd)).cast (tailMonomial c v n)).val)
    (rh:Reduction one hd ((dilate θ).cast H.val) ((coefficientMap (base one hd)).cast (tailMonomial b w t)).val) :
    Reduction one hd ((dilate θ).cast P.val)
      ((coefficientMap (base one hd)).cast (tailMonomial ((-1)*(powK c r*b)) (v*r+w) (n*r+t))).val := by
  let T:=coefficientMap (base one hd);let J:=dilate θ;let I:=@Polynomial.incl R _
  have upper:=(upper_charts one hd hq pQ small u inv).1
  have all:=upper.mul one hd ((rg.pow one hd r).mul one hd rh)
  have sc:T.cast (Polynomial.consts.cast (-1:K))=Polynomial.consts.cast (-1:R):=by
    rw [show T.cast (Polynomial.consts.cast (-1:K))=Polynomial.consts.cast ((base one hd).cast (-1:K)) from by apply Subtype.ext;exact BaseChange.mono _ 0 _,(base one hd).neg,(base one hd).one]
  have lhs:J.cast P.val=J.cast (upperFactor one hd q Q u).val*(powK (J.cast G.val) r*J.cast H.val):=by
    rw [eq];change J.cast (_*(I.cast (powK G r)*_))=_;rw [J.mul,J.mul,I.pow,J.pow];rfl
  rw [lhs]
  have rhs:tailMonomial ((-1)*(powK c r*b)) (v*r+w) (n*r+t)=
      Polynomial.consts.cast (-1:K)*(powK (tailMonomial c v n) r*tailMonomial b w t):=by
    rw [tail_power,tail_multiply];simp only [tailMonomial,ScalarMap.mul,mul_assoc]
  rw [rhs];change Reduction one hd _ (I.cast (T.cast _))
  rw [T.mul,T.mul,T.pow,sc,I.mul,I.mul,I.pow];exact all

end MZV.ThakurGauss
