import ThakurChartLayerPoly
import ThakurTwoNodeFactors
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R:=ambientRing one hd

/-- The finite-field polynomial representing the leading Gauss layer
is nonzero at one in every positive rank. -/
theorem layer_at_one (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {d:Nat} (pd:0<d) (k:Nat):
    let q:=A.elems.length;let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
    (Polynomial.evaluate (1:K)).cast (chartLayerPoly K q d k v)≠0 := by
  let q:=A.elems.length
  let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
  let h:=ellDegree q d*(k+1)-degreeOrder A one hd (k+1) d
  let L:=chartLayerPoly K q d k v
  let H:=chartPolynomial one hd hq d k
  let b:=base one hd
  let Xh:=xpower one hd h
  let N:Poly R:=Polynomial.consts.cast Xh*H
  let L':=(coefficientMap b).cast L
  have red:=actual_layer_poly one hd A hp size hq pd k
  have t:ChartBound one hd (N-L').val 1:=by
    change ChartBound one hd (Lift Xh*H.val-L'.val) 1;rw [show H.val=chart one hd hq d k from chartPolynomial_series ..];exact red.same
  have sm:=value_one_bound one hd (N-L') t
  have ox:FractionOrder hd Xh (h:Int):=⟨X h,1,seriesOne one,h,0,(mono_initial one h).ord,one_order one,rfl,by omega⟩
  have oh:FractionOrder hd ((Polynomial.evaluate (1:R)).cast H)
     ((degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)):=(all_charts_exact one hd A hp size hq d k).2
  have on:=fracOrder_mul one hd ox oh
  have e:ellDegree q d*(k+1)=degreeOrder A one hd (k+1) d+h:=(layer_normalization one hd A hp size hq pd k).2.1
  have zi:(h:Int)+((degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat))=0:=by omega
  rw [zi] at on
  change (Polynomial.evaluate (1:K)).cast L≠0
  intro bad
  have z:((Polynomial.evaluate (1:R)).cast L')=0:=by
    have ec:=coeffMap_evaluate b L 1;rw [b.one,bad,b.zero] at ec;exact ec
  rw [map_sub,z,sub_eq_add_neg,neg_zero,add_zero] at sm
  change Lower one hd ((Polynomial.evaluate (1:R)).cast (Polynomial.consts.cast Xh*H)) 1 at sm
  rw [(Polynomial.evaluate _).mul,Polynomial.eval_const] at sm
  have imp:=exact_le_lower one hd on sm;omega

end MZV.ThakurGauss
