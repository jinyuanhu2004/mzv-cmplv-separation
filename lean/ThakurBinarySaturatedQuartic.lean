import ThakurBinarySecondParity
import ThakurTwoNodePeriods

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime BinaryShape
open CarlitzInterpolationAmbient ValueAlgebra
open Carlitz.Analytic (Bounded bounded_mul)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

private theorem fourth_of_spread (Q : Series T) : supported 4 0 (spread 2 (spread 2 Q)):=by
  intro i hi;change (if i%2=0 then (if i/2%2=0 then Q.coeff (i/2/2) else 0) else 0)=0
  split <;> first | exact if_neg (by omega) | rfl

private theorem four_two {Z : Series T} (f:supported 4 0 Z) : supported 2 0 Z:=fun i hi=>f i (by omega)

private theorem neg_two (ch:(1:T)+1=0) (x:T) : -x=x:=(neg_unique (twice ch x)).symm

private theorem ell_two (i : Nat) : ellDegree 2 i+2=2*2^i := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [ellDegree,Nat.pow_succ];omega

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R:=ambientRing one hd

theorem binary_head_bound (A:Alphabet K) (size:A.elems.length=2) {C h b : Nat} (bp:0<b)
    (bhead:b+h=C) {i j:Nat} (dy:h=2^i) (head:C=2^(j+1)*h) :
    Bounded (interpolator (mapNodes constants (nodes one hd (by decide:1<2))) (X 1) (b-1)) (C-2*h):=by
  have q:1<A.elems.length:=by omega
  have rep:b-1+1=A.elems.length^(j+1)*h-h:=by rw [size,←head];omega
  have bound:=canonical_head_degree one hd A prime_two (f:=1) (by simpa using size) q (b-1) j h ⟨i,dy⟩ rep
  rw [head_val] at bound
  have cost:h*ellDegree 2 j+2*h=C:=by
    rw [head,Nat.pow_succ];calc _ = h*(ellDegree 2 j+2) := by rw [Nat.mul_add,Nat.mul_comm h 2]
                                 _ = _ := by rw [ell_two];ac_rfl
  have shift {q':Nat} (good:1<q') (z:q'=2) :
      Bounded (interpolator (mapNodes constants (nodes one hd good)) (X 1) (b-1)) (h*ellDegree q' j) →
      Bounded (interpolator (mapNodes constants (nodes one hd (by decide:1<2))) (X 1) (b-1)) (h*ellDegree 2 j):=by subst q';exact id
  rw [show C-2*h=h*ellDegree 2 j by omega];exact shift q size bound

/-- At every exact-degree place the true mixed-period gauge descends to
the quartic equation. Both the unknown and its forcing satisfy the sharp
degree bounds, and the product is identified before taking fourth sections. -/
theorem saturated_quartic (A : Alphabet K) (size : A.elems.length=2) {p b k e i j : Nat}
    (P : Place K (k+1)) (big : 2≤k) (o : Obstruction A [p] b (2^(k+1)+e))
    (odd : ¬2∣e) (op : ¬2∣p) (pp : 0<p) (bp : 0<b) (be : 2∣b)
    (cap : e+1<2^(k+1)-1) (ps : p<2^(k+1)-1) (bs : b<2^(k+1))
    (sat : p+b+(2^(k+1)+e)=2*2^(k+1)) (dy : p+e=2^i) (head : 2^(k+1)=2^(j+1)*(p+e)) :
    let V:=P.rel one hd (by omega);let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    let a:=P.α;let a₂:=powK a 2;let m:=2^(k-1)
    ∃Gp Pp Pb A₀ Q F:Series P.R,
      EqCoeffs V (cutoffCoeff M (X 1) p) Gp ∧ EqCoeffs V (interpolator M (X 1) (p-1)) Pp ∧
      EqCoeffs V (interpolator M (X 1) (b-1)) Pb ∧ EqCoeffs V (cutoffCoeff M (X 1) (e+1)) A₀ ∧
      Bounded Q (m-1) ∧ Bounded F m ∧
      Pb*(A₀*(Gp+Pp))=nodeFactor 2 a*spread 2 (spread 2 F) ∧
      (nodeFactor 1 a*nodeFactor 1 a₂)*spread 2 Q+(nodeFactor 1 (powK a₂ 2)*nodeFactor m a)*Q=F := by
  let n:=k+1;let C:=2^n;let m:=2^(k-1);let a:=P.α;let a₂:=powK a 2
  let V:=P.rel one hd (by omega);let N:=nodes one hd (by decide : 1<2);let M:=mapNodes constants N
  have law:=P.laws one hd (by omega);have fn:∀{x y z},V x y→V x z→y=z:=P.functional one hd (by omega)
  have unit:=P.alpha_unit (by omega);have ch:=P.characteristic
  have km:2^k=2*m:=by rw [show k=k-1+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have C4:C=4*m:=by dsimp only [C,n];rw [Nat.pow_succ,km];omega
  have mp:0<m:=Nat.pow_pos (by decide:0<2)
  obtain ⟨Gp,Pp,Pb,A₀,S,hg,hp,hb,ha,bsS,eq⟩:=saturated_reduced one hd A size P (by omega) o odd cap ps bs sat
  obtain ⟨H,bh,we⟩:=odd_weak_factor one hd A size pp op law fn a (P.theta one hd (by omega)) ch unit Gp Pp hg hp
  obtain ⟨v,hv⟩:=be
  have vb:0<v:=by omega
  have ve:e+1=2*((e+1)/2):=by omega
  have f₁:=relation_support law.zero fn hb (by rw [hv];exact (doubled_fourth_support one hd A size v vb).1)
  have f₂:=relation_support law.zero fn ha (by rw [ve];exact (doubled_fourth_support one hd A size ((e+1)/2) (by omega)).2)
  let Z:=Pb*(A₀*spread 2 (spread 2 H));let D:=decimate 2 Z;let F:=decimate 2 D
  have fZ:supported 4 0 Z:=support_mul f₁ (support_mul f₂ (fourth_of_spread H))
  have fD:supported 2 0 D:=fun t ht=>fZ (2*t) (by omega)
  have Ez:spread 2 D=Z:=spread_even_iff _ (four_two fZ)
  have Ed:spread 2 F=D:=spread_even_iff _ fD
  have force:Pb*(A₀*(Gp+Pp))=nodeFactor 2 a*Z:=by rw [we,spread_node (by decide:0<2)];dsimp only [Z];ac_rfl
  have rhs:supported 2 0 (nodeFactor 2 a*Z):=by rw [←Ez,←spread_node (by decide : 0<2) 1];exact even_spread _
  have pb:Bounded Pb (C-2*(p+e)):=rel_bound one hd V law.zero fn hb
    (binary_head_bound one hd A size bp (by dsimp[C,n];omega) dy head)
  have ba:Bounded A₀ (2*(e+1)):=rel_bound one hd V law.zero fn ha (by simpa using cutoff_bounded (by decide:1<2) N (e+1))
  have chalf:2*(p+e)≤C:=by have h:=Nat.mul_le_mul_right (p+e) (Nat.pow_le_pow_right (by decide:0<2) (show 1≤j+1 by omega));dsimp[C,n];rw [head];exact h
  have bZ:Bounded Z C:=by
    have bZ₀:=bounded_mul pb (bounded_mul ba (spread_bound (q:=2) _ (spread_bound (q:=2) _ bh)))
    exact fun t ht=>bZ₀ t (by omega)
  have bD:Bounded D (2*m):=fun t ht=>bZ (2*t) (by omega)
  have bF:Bounded F m:=fun t ht=>bD (2*t) (by omega)
  have nc:C=2*(2*m):=by omega
  rw [force] at eq
  change spread 2 S+(nodeFactor 1 a*nodeFactor C a)*S=nodeFactor 2 a*Z at eq
  change Bounded S (C+1) at bsS
  rw [nc] at eq bsS
  obtain ⟨U,bu,_,equ⟩:=first_parity_descent ch a unit (m:=2*m) (by omega) S _ bsS rhs eq
  rw [show 2=2*1 from rfl,decimate_node (by decide:0<2)] at equ
  have ab:HasUnitInverse (a₂-a):=by rw [sub_eq_add_neg,neg_two ch];exact P.lower 1 (by decide) (by omega)
  have aa:HasUnitInverse (a-powK a (2*m)):=by
    rw [sub_eq_add_neg,neg_two ch,add_comm,←km];exact P.lower k (by omega) (by omega)
  obtain ⟨Q,bq,final⟩:=second_parity_descent ch a a₂ unit mp ab aa U D bu ⟨_,bD⟩ fD equ
  refine ⟨Gp,Pp,Pb,A₀,Q,F,hg,hp,hb,ha,bq,bF,?_,final⟩
  rw [force,Ed,Ez]

end MZV.ThakurVisibility.BinaryPole
