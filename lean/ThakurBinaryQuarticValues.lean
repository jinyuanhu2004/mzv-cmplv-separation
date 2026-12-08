import ThakurBinarySaturatedQuartic
import ThakurBinaryForcingRoots

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime BinaryShape
open CarlitzInterpolationAmbient ValueAlgebra
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩
private theorem neg_two (ch:(1:T)+1=0) (x:T) : -x=x:=(neg_unique (twice ch x)).symm

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R:=ambientRing one hd

theorem regular_singleton_values (A:Alphabet K) (size:A.elems.length=2) {n:Nat} (P:Place K n) (large:2≤n)
    (k : Nat) (G : Poly P.R)
    (rel:EqCoeffs (P.rel one hd large) (cutoffCoeff (mapNodes constants (nodes one hd (by decide:1<2))) (X 1) (k+1)) G.val) :
    (Polynomial.evaluate P.α).cast G=0 ∧
    (Polynomial.evaluate (powK P.α 2)).cast G=powK (factor P.α 1) (k+1):=by
  let q:=A.elems.length;have hq:1<q:=by dsimp[q];omega
  let M:=nodes one hd hq;let Z:Poly R:=cutoffCoeff (mapNodes Polynomial.consts M) Polynomial.Z (k+1)
  let V:=P.rel one hd large;let a:=P.α;have laws:=P.laws one hd large
  have dz:Z.val=cutoffCoeff (mapNodes constants M) (X 1) (k+1):=by
    change (@Polynomial.incl R _).cast (cutoffCoeff _ _ _)=_;rw [map_cutoffCoeff];rfl
  have transport {q':Nat} (hq':1<q') (sz:q'=2) : EqCoeffs V (cutoffCoeff (mapNodes constants (nodes one hd hq')) (X 1) (k+1)) G.val:=by subst q';exact rel
  have reg:EqCoeffs V Z.val G.val:=by rw [dz];exact transport hq size
  have sn:A.elems.length=2^1:=by simpa using size
  have interp (d:Nat) : (Polynomial.evaluate (iterate q θ d)).cast Z=
      powK (ell M d) (k+1)*(incl one hd).cast (cutoff (powerSum A) d [k+1]):=by
    dsimp only [Z];rw [map_cutoffCoeff,Polynomial.eval_Z,show mapNodes (Polynomial.evaluate (iterate q θ d)) (mapNodes Polynomial.consts M)=M by
      dsimp only [M];cases nodes one hd hq;simp only [mapNodes,Polynomial.eval_const]]
    exact actual_cutoff one hd A prime_two sn hq d k (by rw [size];exact Nat.one_dvd _)
  have v₀:=polynomial_eval_rel laws reg (P.theta one hd large)
  have v₁:=polynomial_eval_rel laws reg (map_pow laws (P.theta one hd large) 2)
  have i₀:=interp 0;change (Polynomial.evaluate θ).cast Z=powK 1 (k+1)*(incl one hd).cast 0 at i₀
  rw [(incl one hd).zero,mul_zero] at i₀;rw [i₀] at v₀
  have cut1:cutoff (powerSum A) 1 [k+1]=1:=by change 0+powerSum A 0 (k+1)*1=_;rw [powerSum_zero,one_mul,zero_add]
  have i₁:=interp 1
  change (Polynomial.evaluate (powK θ q)).cast Z=powK ((-(powK θ q-θ))*1) (k+1)*(incl one hd).cast (cutoff (powerSum A) 1 [k+1]) at i₁
  rw [cut1,(incl one hd).one,mul_one,mul_one,show q=2 from size] at i₁
  rw [i₁] at v₁
  have base:V (-(powK θ 2-θ)) (factor a 1):=by
    have t:=laws.neg (laws.add (map_pow laws (P.theta one hd large) 2) (laws.neg (P.theta one hd large)))
    change V (-(_+ -_)) (-(_+ -_)) at t
    rw [neg_two P.characteristic,neg_two P.characteristic] at t;exact t
  exact ⟨P.functional one hd large v₀ laws.zero,P.functional one hd large v₁ (map_pow laws base (k+1))⟩

theorem regular_head_value (A:Alphabet K) (size:A.elems.length=2) {n:Nat} (P:Place K n) (large:2≤n)
    (k : Nat) (B : Poly P.R)
    (rel:EqCoeffs (P.rel one hd large) (interpolator (mapNodes constants (nodes one hd (by decide:1<2))) (X 1) k) B.val) :
    (Polynomial.evaluate P.α).cast B=1:=by
  have hq:1<A.elems.length:=by omega
  let Z:=headPoly one hd hq k;let V:=P.rel one hd large
  have transport {q:Nat} (hq':1<q) (sz:q=2) : EqCoeffs V (interpolator (mapNodes constants (nodes one hd hq')) (X 1) k) B.val:=by subst q;exact rel
  have reg:EqCoeffs V Z.val B.val:=by rw [show Z=headPoly one hd hq k from rfl,head_val];exact transport hq size
  have law:=P.laws one hd large
  have v:=polynomial_eval_rel law reg (P.theta one hd large)
  have z:=actual_interpolation one hd A prime_two (f:=1) (by simpa using size) hq 0 k
  change interpolator _ θ k=powK 1 (k+1)*(incl one hd).cast (powerSum A 0 (k+1)) at z
  rw [powerSum_zero,pow_one_base,(incl one hd).one,one_mul] at z
  change V ((Polynomial.evaluate θ).cast (headPoly one hd hq k)) _ at v
  rw [head_at,z] at v;exact P.functional one hd large v law.one

/-- A polynomial taking a unit value at a unit point is a nonzerodivisor.
This also applies over products of residue fields. -/
theorem cancel_regular_polynomial (x : T) (xu : HasUnitInverse x) (H G : Poly T)
    (hu : HasUnitInverse ((Polynomial.evaluate x).cast H)) (zero:H*G=0) : G=0:=by
  apply Classical.byContradiction;intro live
  obtain ⟨d,bd⟩:=G.property
  exact product_not_root x xu hu (Nat.lt_succ_self d) bd live ⟨0,by rw [zero,mul_zero]⟩

/-- The true forcing is faithful over the residue ring and its quartic
gauge vanishes at the eighth power of the specialized parameter. -/
theorem quartic_values {n m:Nat} (P:Place K n) (big:3≤n) (B G H Q F:Poly P.R)
    (b1:(Polynomial.evaluate P.α).cast B=1) (w1:(Polynomial.evaluate P.α).cast H=1)
    (g0:(Polynomial.evaluate P.α).cast G=0)
    (g1:HasUnitInverse ((Polynomial.evaluate (powK P.α 2)).cast G))
    (force:B.val*(G.val*H.val)=nodeFactor 2 P.α*spread 2 (spread 2 F.val))
    (eq:
      (nodeFactor 1 P.α*nodeFactor 1 (powK P.α 2))*spread 2 Q.val+
      (nodeFactor 1 (powK (powK P.α 2) 2)*nodeFactor m P.α)*Q.val=F.val) :
    (∀t:P.R,Polynomial.consts.cast t*F=0→t=0) ∧
    (Polynomial.evaluate (powK P.α 8)).cast Q=0 := by
  let a:=P.α;let b:=powK a 2;let c:=powK b 2
  have ac:P.α=a:=rfl
  have unit:=P.alpha_unit (by omega)
  have uf:HasUnitInverse (1:P.R):=⟨1,one_mul _⟩
  let L:=polynomialNode a 2
  have pol:B*(G*H)=L*spreadPoly 2 (spreadPoly 2 F):=by
    apply Subtype.ext;change B.val*(G.val*H.val)=L.val*spread 2 (spread 2 F.val)
    rw [show L=polynomialNode a 2 from rfl,polynomialNode_val];exact force
  have p0:HasUnitInverse (a-b):=by
    rw [sub_eq_add_neg,neg_two P.characteristic,add_comm];exact P.lower 1 (by decide) (by omega)
  constructor
  · intro t kill
    let C:=Polynomial.consts.cast t
    have cstable (f:Poly P.R) : spreadPoly 2 (C*f)=C*spreadPoly 2 f:=by
      apply Subtype.ext;change spread 2 (Lift t*f.val)=Lift t*spread 2 f.val;rw [spread_scale]
    have z:spreadPoly 2 (spreadPoly 2 (0:Poly P.R))=0:=by
      apply Subtype.ext;apply Series.ext;funext i
      change (if i%2=0 then (if i/2%2=0 then (0:P.R) else 0) else 0)=0;simp
    have right:C*(B*(G*H))=0:=by
      rw [pol,mul_comm C,mul_assoc,mul_comm _ C,←cstable,←cstable,show C*F=0 from kill,z,mul_zero]
    have bh:B*(H*(G*C))=0:=by rw [←right];ac_rfl
    have gh:=cancel_regular_polynomial a unit B _ (by rw [b1];exact uf) bh
    have gc:=cancel_regular_polynomial a unit H _ (by rw [w1];exact uf) gh
    have cc:=cancel_regular_polynomial b (unit_pow unit 2) G C g1 gc
    have ev:=congrArg (Polynomial.evaluate a).cast cc
    change (Polynomial.evaluate a).cast (Polynomial.consts.cast t)=(Polynomial.evaluate a).cast 0 at ev
    rwa [Polynomial.eval_const,(Polynomial.evaluate a).zero] at ev
  · let E:=Polynomial.evaluate a
    have ee:=congrArg E.cast pol
    change E.cast (_*_)=E.cast (_*_) at ee
    rw [E.mul,E.mul,E.mul,g0,zero_mul,mul_zero,show L=polynomialNode a 2 from rfl,polynomialNode_eval,
      spreadPoly_eval (by decide:0<2),spreadPoly_eval (by decide:0<2)] at ee
    have fc:(Polynomial.evaluate c).cast F=0:=unit_zero_cancel p0 ee.symm
    have poly:(lin a*lin b)*spreadPoly 2 Q+(lin c*polynomialNode a m)*Q=F:=by
      apply Subtype.ext;change ((lin a).val*(lin b).val)*spread 2 Q.val+((lin c).val*(polynomialNode a m).val)*Q.val=F.val
      simpa only [lin_series,polynomialNode_val] using eq
    let D:=Polynomial.evaluate c
    have ee:=congrArg D.cast poly
    change D.cast (_+_)=D.cast F at ee
    rw [D.add,D.mul,D.mul,D.mul,D.mul,lin_eval,lin_eval,lin_eval,spreadPoly_eval (by decide:0<2),
      sub_eq_add_neg c c,add_neg,zero_mul,zero_mul,add_zero,show D.cast F=0 from fc] at ee
    have u₁:HasUnitInverse (a-c):=by
      change HasUnitInverse (a-powK (powK a 2) 2);rw [pow_iters,sub_eq_add_neg,neg_two P.characteristic,add_comm]
      exact P.lower 2 (by decide) (by omega)
    have u₂:HasUnitInverse (b-c):=by
      have u:=unit_pow p0 2
      rw [sub_eq_add_neg,neg_two P.characteristic,(binary_frobenius P.characteristic).add] at u
      rw [sub_eq_add_neg,neg_two P.characteristic];exact u
    have root:=unit_zero_cancel (unit_mul u₁ u₂) ee
    change (Polynomial.evaluate (powK (powK (powK a 2) 2) 2)).cast Q=0 at root
    rwa [pow_iters,pow_iters] at root

include one hd in
/-- An actual saturated odd singleton supplies a faithful, bounded quartic
forcing and a degree-(m-1) solution with the extra root at α⁸. -/
theorem saturated_quartic_obstruction (A : Alphabet K) (size : A.elems.length=2) {p b k e i j : Nat}
    (P : Place K (k+1)) (big : 2≤k) (o : Obstruction A [p] b (2^(k+1)+e))
    (odd : ¬2∣e) (op : ¬2∣p) (pp : 0<p) (bp : 0<b) (be : 2∣b)
    (cap : e+1<2^(k+1)-1) (ps : p<2^(k+1)-1) (bs : b<2^(k+1))
    (sat : p+b+(2^(k+1)+e)=2*2^(k+1)) (dy : p+e=2^i) (head : 2^(k+1)=2^(j+1)*(p+e)) :
    let a:=P.α;let b₂:=powK a 2;let m:=2^(k-1)
    ∃Q F:Poly P.R, Bounded Q.val (m-1) ∧ Bounded F.val m ∧
      (∀t:P.R,Polynomial.consts.cast t*F=0→t=0) ∧ (Polynomial.evaluate (powK a 8)).cast Q=0 ∧
      (nodeFactor 1 a*nodeFactor 1 b₂)*spread 2 Q.val+(nodeFactor 1 (powK b₂ 2)*nodeFactor m a)*Q.val=F.val:=by
  let m:=2^(k-1)
  obtain ⟨Gp,Pp,Pb,A₀,Q,F,hg,hp,hb,ha,bq,bf,force,eq⟩:=saturated_quartic one hd A size P big o odd op pp bp be cap ps bs sat dy head
  let N:=nodes one hd (by decide:1<2);let M:=mapNodes constants N;let V:=P.rel one hd (by omega)
  have law:=P.laws one hd (by omega)
  have fn:∀{x y z},V x y→V x z→y=z:=P.functional one hd (by omega)
  have cutPoly (r:Nat) (S:Series P.R) (sp:EqCoeffs V (cutoffCoeff M (X 1) r) S): isPoly S :=
    ⟨2*r,rel_bound one hd V law.zero fn sp (by simpa using cutoff_bounded (by decide:1<2) N r)⟩
  have headPoly' (r:Nat) (S:Series P.R) (sp:EqCoeffs V (interpolator M (X 1) r) S): isPoly S :=
    ⟨2*r,rel_bound one hd V law.zero fn sp (by simpa using interpolator_bounded (by decide:1<2) N r)⟩
  let I:Poly P.R:=⟨Gp,cutPoly p Gp hg⟩;let J:Poly P.R:=⟨Pp,headPoly' _ Pp hp⟩
  let G:Poly P.R:=⟨A₀,cutPoly _ A₀ ha⟩;let B:Poly P.R:=⟨Pb,headPoly' _ Pb hb⟩
  let Q₀:Poly P.R:=⟨Q,m-1,bq⟩;let F₀:Poly P.R:=⟨F,m,bf⟩
  have t:=regular_singleton_values one hd A size P (by omega) e G ha
  have gp:EqCoeffs V (cutoffCoeff M (X 1) (p-1+1)) I.val:=by rw [show p-1+1=p by omega];exact hg
  have u:=regular_singleton_values one hd A size P (by omega) (p-1) I gp
  have ih:(Polynomial.evaluate P.α).cast (I+J)=1:=by
    rw [(Polynomial.evaluate _).add,u.1,zero_add];exact regular_head_value one hd A size P (by omega) (p-1) J hp
  have v:=quartic_values P (by omega) B G (I+J) Q₀ F₀ (regular_head_value one hd A size P (by omega) (b-1) B hb) ih t.1
    (by rw [t.2];exact unit_pow (P.lower 1 (by decide) (by omega)) _) force eq
  exact ⟨Q₀,F₀,bq,bf,v.1,v.2,eq⟩

end MZV.ThakurVisibility.BinaryPole
