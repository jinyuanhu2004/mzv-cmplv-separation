import ThakurExceptionalForcing
import ThakurLargerFamilies
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open OrdinaryGauge
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

private theorem rearrange (a b c d:R) : (a*b)*(c*d)=(a*c)*(b*d):=by ac_rfl

theorem candidate_represents (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (a c w n α k:Nat)
    (bal:A.elems.length^n*A.elems.length^α=A.elems.length^k)
    (tot:w+A.elems.length^α=A.elems.length*A.elems.length^k)
    (wt:a+c=w) (pw:0<w) (s b:R) (rs:IsRational hd s)
    (unit:s*(powK θ (A.elems.length^α)-powK θ (A.elems.length*A.elems.length^k))=b)
    (head:∀d,normalized one hd A hq d a=1)
    (tail:∀d,let y:=iterate A.elems.length θ d
      oneCut one hd A hq d c=b*(powK (θ-y) w*powK (product A.elems.length y θ n) (A.elems.length^α))) :
    let q:=A.elems.length
    Represents one hd hq w (fun d=>cutoff (powerSum A) d [a,c])
      (powK (lin θ) w*(Polynomial.consts.cast s*nodeCandidate q (q^k) n (q^α) θ)) := by
  let q:=A.elems.length;let Q:=q^k;let L:=q^α;let m:=L*geometricDigits q n+Q
  let H:=nodeCandidate q Q n L θ;let V:=nodeProduct q n L θ
  let G:=Polynomial.consts.cast s*H
  let U:=powK (lin θ) w*V
  let T:=Polynomial.consts.cast b*U
  let Xn:=fun d=>powerSum A d a*cutoff (powerSum A) d [c]
  have mval:(q-1)*m=w:=by
    have rg:=geometricDigits_mul q n hq
    have sm:(q-1)*(L*geometricDigits q n)+L=Q:=by
      calc _=((q-1)*geometricDigits q n+1)*L:=by rw [Nat.add_mul,Nat.one_mul];ac_rfl
           _=Q:=by rw [rg];exact bal
    have qq:(q-1)*Q+Q=q*Q:=by rw [←Nat.succ_mul,show (q-1).succ=q by dsimp only [q];omega]
    dsimp only [m];rw [Nat.mul_add];change w+L=q*Q at tot;omega
  have md : w/(q-1)=m:=by rw [←mval,Nat.mul_div_cancel_left _ (by dsimp only [q];omega)]
  have bV:Bounded V.val (L*geometricDigits q n):=nodeProduct_bound hq n L θ
  have bH:Bounded H.val m:=by
    change Bounded ((powK (lin (powK θ q)) Q).val*V.val) m
    rw [show (powK (lin (powK θ q)) Q).val=powK (nodeFactor 1 (powK θ q)) Q from Polynomial.incl.pow ..]
    exact (powered_rev _ V.val bV Q).1
  have bG:Bounded G.val (w/(q-1)):=by
    rw [md];intro i hi;change (Lift s*H.val).coeff i=0;rw [lift_coeff,bH _ hi,mul_zero]
  let CS:=coefficients_closed one hd
  let C:=rational_closed one hd
  have ry:=variable_rational one hd 1;have rt:=theta_rational one hd
  have prodrat (j:Nat):rationalCoefficients one hd (product q (CarlitzSubspace.X 1) (Lift θ) j):=by
    induction j with
    | zero=>exact CS.one
    | succ j ih=>rw [product,iterate_power];exact CS.mul (CS.sub (lift_rational one hd rt) (CS.pow ry _)) ih
  have vr:rationalCoefficients one hd V.val:=by
    change rationalCoefficients one hd (Polynomial.incl.cast (powK _ L))
    rw [Polynomial.incl.pow,map_product];exact CS.pow (prodrat n) L
  have rg:rationalCoefficients one hd G.val:=by
    change rationalCoefficients one hd (Lift s*((powK (lin (powK θ q)) Q).val*V.val))
    rw [show (powK (lin (powK θ q)) Q).val=powK (nodeFactor 1 (powK θ q)) Q from Polynomial.incl.pow ..]
    exact CS.mul (lift_rational one hd rs) (CS.mul (CS.pow (CS.sub (lift_rational one hd (C.pow rt q)) ry) Q) vr)
  obtain ⟨F,_⟩:=ambient_frobenius one hd A hp size hq
  have solv:spreadPoly q G=powK (lin θ) w*G+T:=by
    have sp:spreadPoly q G=Polynomial.consts.cast s*spreadPoly q H:=Subtype.ext (spread_scale s q H.val)
    rw [sp,show spreadPoly q H=powK (lin θ) w*H+Polynomial.consts.cast (powK θ L-powK θ (q*Q))*U from
      polynomial_candidate one hd F n α k w bal tot,mul_add]
    congr 1
    · change _=powK (lin θ) w*(Polynomial.consts.cast s*H);ac_rfl
    · change _=Polynomial.consts.cast b*U;rw [←mul_assoc,←Polynomial.consts.mul,unit]
  have node (d:Nat) : (Polynomial.evaluate (iterate q θ d)).cast T=
      powK (ell (nodes one hd hq) d) w*(incl one hd).cast (Xn d):=by
    let y:=iterate q θ d;let I:=incl one hd;let E:=ell (nodes one hd hq) d
    change (Polynomial.evaluate y).cast (Polynomial.consts.cast b*(powK (lin θ) w*V))=powK E w*I.cast (powerSum A d a*cutoff (powerSum A) d [c])
    rw [ScalarMap.mul,ScalarMap.mul,ScalarMap.pow,Polynomial.eval_const,lin_eval,nodeProduct_eval,←tail d,I.mul,←wt,FieldMoments.pow_add,rearrange]
    rw [show powK E a*I.cast (powerSum A d a)=1 from head d,one_mul]
    rfl
  have rep:=(finite_gauge_nodes one hd hq pw T Xn G.val bG rg ?_ node).1
  · exact rep
  · rw [←show (powK (lin θ) w).val=powK (nodeFactor 1 θ) w from Polynomial.incl.pow ..]
    change (spreadPoly q G).val=(powK (lin θ) w*G+T).val
    exact congrArg Subtype.val solv

end MZV.ThakurGauss
