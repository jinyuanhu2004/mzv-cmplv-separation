import ThakurBinaryQuarticReversal
import ThakurBinaryMixedWeakReduced
import ThakurBinaryWeakOddFactor
import ThakurBinaryForcingValues

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime BinaryShape
open CarlitzInterpolationAmbient ValueAlgebra WordCuts
open Carlitz.Analytic (Bounded bounded_mul)
open CarlitzCanonical.Polynomial (Poly)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

private theorem fourth_of_spread (Q : Series T) : supported 4 0 (spread 2 (spread 2 Q)):=by
  intro i hi;change (if i%2=0 then (if i/2%2=0 then Q.coeff (i/2/2) else 0) else 0)=0
  split <;> first | exact if_neg (by omega) | rfl

private theorem four_two {Z : Series T} (f:supported 4 0 Z) : supported 2 0 Z:=fun i hi=>f i (by omega)

private theorem neg_two (ch:(1:T)+1=0) (x:T) : -x=x:=(neg_unique (twice ch x)).symm

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R:=ambientRing one hd

include one hd in
/-- A saturated obstruction forces the same quartic test to vanish for
every exact-degree orbit, irrespective of the length or shape of the prefix. -/
theorem saturated_weak_test (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {I : Word} {b k e i : Nat} (P : Place K (k+1)) (big : 2≤k) (o : Obstruction A I b (2^(k+1)+e))
    (odd : ¬2∣e) (op : ¬2∣I.sum) (be : 2∣b) (cap : e+1<2^(k+1)-1) (ps : I.sum<2^(k+1)-1)
    (il : i<k+1) (head : b+2^i=2^(k+1)) (sat : I.sum+e=2^i) :
    quarticTest P.α (2^(k-1))=0:=by
  let n:=k+1;let C:=2^n;let m:=2^(k-1);let a:=P.α;let a₂:=powK a 2
  let V:=P.rel one hd (by omega);let N:=nodes one hd (by decide : 1<2);let M:=mapNodes constants N
  have law:=P.laws one hd (by omega);have fn:∀{x y z},V x y→V x z→y=z:=P.functional one hd (by omega)
  have unit:=P.alpha_unit (by omega);have ch:=P.characteristic
  have km:2^k=2*m:=by rw [show k=k-1+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have C4:C=4*m:=by dsimp only [C,n];rw [Nat.pow_succ,km];omega
  have mp:0<m:=Nat.pow_pos (by decide:0<2)
  have wp:=o.prefix_weight
  have tpos:0<C:=Nat.pow_pos (by decide)
  have total:I.sum+b+(C+e)=2*C:=by change _=C at head;omega
  have cp:4≤C:=by exact Nat.pow_le_pow_right (by decide:0<2) (by omega:2≤k+1)
  have nr:¬(C-1)∣(I.sum+b+(C+e)):=by
    rw [total];intro d
    have ds:(C-1)∣(2*(C-1)):=Nat.dvd_mul_left _ _
    have z:2*C-2*(C-1)=2:=by omega
    have sm:=Nat.dvd_sub d ds;rw [z] at sm;have:=Nat.le_of_dvd (by decide:0<2) sm;omega
  have bs:b<C:=by change _=C at head;have hi:=Nat.pow_pos (by decide:0<2) (n:=i);omega
  obtain ⟨W,U₀,Pb,A₀,S,rep,ru,hb,ha,bsS,eq⟩:=mixed_weak_reduced one hd A size hq P (by omega) o odd cap ps bs nr (by omega)
  obtain ⟨H,bh,we⟩:=weak_odd_factor one hd A size hq P (by omega) I o.data.positive o.data.prefixPeriods ps op W U₀ rep ru
  have norm:I.sum+b+(C+e)-(C-1)=C+1:=by omega
  change Bounded S (I.sum+b+(C+e)-(C-1)) at bsS
  change spread 2 S+powK (nodeFactor 1 a) (I.sum+b+(C+e)-(C-1))*S=Pb*(A₀*U₀) at eq
  rw [norm] at eq bsS
  have factor:powK (nodeFactor 1 a) C=nodeFactor C a:=by
    have cs:(1:Series P.R)+1=0:=by rw [←constants.one,←constants.add,ch,constants.zero]
    have f:=iter_frobenius (binary_frobenius cs) (by omega:0<n)
    rw [binary_factor ch,f.add,←constants.pow,show powK a C=a from P.fixed,Xpow,Nat.one_mul,binary_factor ch]
  rw [powK,factor] at eq
  obtain ⟨v,hv⟩:=be
  have bp:=o.data.head
  have vb:0<v:=by omega
  have ve:e+1=2*((e+1)/2):=by omega
  have f₁:=relation_support law.zero fn hb (by rw [hv];exact (doubled_fourth_support one hd A size v vb).1)
  have f₂:=relation_support law.zero fn ha (by rw [ve];exact (doubled_fourth_support one hd A size ((e+1)/2) (by omega)).2)
  let Z:=Pb*(A₀*spread 2 (spread 2 H));let D:=decimate 2 Z;let F:=decimate 2 D
  have fZ:supported 4 0 Z:=support_mul f₁ (support_mul f₂ (fourth_of_spread H))
  have fD:supported 2 0 D:=fun t ht=>fZ (2*t) (by omega)
  have Ez:spread 2 D=Z:=spread_even_iff _ (four_two fZ)
  have Ed:spread 2 F=D:=spread_even_iff _ fD
  have force:Pb*(A₀*U₀)=nodeFactor 2 a*Z:=by rw [we,spread_node (by decide:0<2)];dsimp only [Z];ac_rfl
  have rhs:supported 2 0 (nodeFactor 2 a*Z):=by rw [←Ez,←spread_node (by decide : 0<2) 1];exact even_spread _
  have pb:Bounded Pb (C-2*(I.sum+e)):=by rw [sat];exact specialized_bound one hd P (by omega) (binary_head_bound_at_rank one hd A size il head) hb
  have ba:Bounded A₀ (2*(e+1)):=rel_bound one hd V law.zero fn ha (by simpa using cutoff_bounded (by decide:1<2) N (e+1))
  have chalf:2*(I.sum+e)≤C:=by rw [sat];rw [show 2*2^i=2^(i+1) from (Nat.pow_succ' ..).symm];exact Nat.pow_le_pow_right (by decide:0<2) il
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
  have product:Pb*(A₀*U₀)=nodeFactor 2 a*spread 2 (spread 2 F):=by rw [force,Ed,Ez]
  let B:Poly P.R:=⟨Pb,_,pb⟩;let G:Poly P.R:=⟨A₀,_,ba⟩
  let H₀:Poly P.R:=⟨U₀,_,specialized_bound one hd P (by omega) rep.1 ru⟩
  let Q₀:Poly P.R:=⟨Q,_,bq⟩;let F₀:Poly P.R:=⟨F,_,bF⟩
  have t:=regular_cutoff_values one hd A size P (by omega) e G ha
  have h1:=regular_weak_one one hd A hq P (by omega) I W H₀ rep ru
  have b1:=regular_head_one one hd A size P (by omega) (b-1) B hb
  have v:=quartic_values P (by omega) B G H₀ Q₀ F₀ b1 h1 t.2.1
    (by rw [t.2.2];exact unit_pow (P.lower 1 (by decide) (by omega)) _) product final
  exact quartic_root_test ch a mp Q₀ F₀ bq bF v.1 v.2 final

end MZV.ThakurVisibility.BinaryPole
