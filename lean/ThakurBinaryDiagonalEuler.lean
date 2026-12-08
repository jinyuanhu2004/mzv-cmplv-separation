import ThakurBinaryFilledTaylor
import ThakurBinaryPositivePairs
import CarlitzCanonicalEuler

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts ThakurVisibility.BinaryShape
open Carlitz.Analytic (Bounded bounded_X bounded_mul bounded_add bounded_pow)
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R:=ambientRing one hd
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩

include one hd in
/-- Every filled binary diagonal has an actual Eulerian Thakur value.
The denominator-cleared node formula provides its rational cutoff numerator. -/
theorem filled_diagonal_eulerian (A:Alphabet K) (size:A.elems.length=2) (i r:Nat):
    Thakur.Weak.Eulerian A ((2^i)::Carlitz.geometric 2 (2^i) r):=by
  let B:=2^i;let V:=2*B*2^r;let T:=powK θ V;let D:=T*(1+T);let W:=B::word 2 (2*B) B r
  have hq:1<A.elems.length:=by omega
  have hp:0<B:=Nat.pow_pos (by decide:0<2)
  have vp:0<V:=Nat.mul_pos (Nat.mul_pos (by decide) hp) (Nat.pow_pos (by decide))
  have ge:word 2 (2*B) B r=Carlitz.geometric 2 B r:=by rw [geometric_suffix];rfl
  have weight:W.sum=V:=by
    have ss:=canonical_word_sum (by decide:0<2) (show B≤2*B by omega) r
    change B+(word 2 (2*B) B r).sum=V;rw [ss]
    have le:B≤V:=Nat.le_trans (by omega : B≤2*B) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide:0<2)))
    dsimp only [V] at le ⊢;omega
  have ch:=ThakurVisibility.BinaryPlace.neg_same one hd A size
  have dn:D≠0:=by
    have ord:=fracOrder_sub one hd (theta_power_order one hd V) (theta_power_order one hd 0) (by omega)
    change FractionOrder hd (T-1) _ at ord
    have bn:1+T≠0:=by rw [add_comm,←ch 1,←sub_eq_add_neg];exact fracOrder_nonzero one hd ord
    exact ambient_domain one hd _ _ (fracOrder_nonzero one hd (theta_power_order one hd V)) bn
  obtain ⟨u,du⟩:=inverse_exists one hd D dn
  obtain ⟨c,ci,nodesEq⟩:=diagonal_window_nodes one hd A size hq i r
  let SC:=@Polynomial.consts R _
  let Y:Poly R:=Polynomial.Z;let L:=lin θ;let Z:=windowPoly 2 B T (r+1);let E:=powK Y B+SC.cast T
  let P:Poly R:=SC.cast (u*c)*(powK L V*(Z*E))
  have vl:L.val=nodeFactor 1 θ:=lin_series θ
  have bl:Bounded L.val 1:=by rw [vl];exact bound_node 1 θ 1 (bounded_X 0) |> (fun h=>by simpa only [mul_one] using h)
  have bL:Bounded (powK L V).val V:=by
    change Bounded (Polynomial.incl.cast (powK L V)) _;rw [Polynomial.incl.pow];change Bounded (powK L.val V) _
    rw [←series_pow];simpa only [Nat.mul_one] using bounded_pow bl V
  have vy:(powK Y B).val=X B:=by
    change Polynomial.incl.cast (powK Y B)=_;rw [Polynomial.incl.pow];change powK (X 1) B=_;rw [Xpow,Nat.one_mul]
  have be:Bounded E.val B:=by
    change Bounded ((powK Y B).val+Lift T) B;rw [vy];apply bounded_add (bounded_X B)
    intro t ht;exact if_neg (by omega : t≠0)
  have cost:=removed_weight (by decide:1<2) B (r+1)
  change 1*removed 2 B (r+1)+B=B*2^(r+1) at cost
  rw [Nat.one_mul,Nat.pow_succ,show B*(2^r*2)=V by dsimp[V];ac_rfl] at cost
  have rat:=rational_closed one hd;have cs:=coefficients_closed one hd;have rt:=theta_rational one hd
  have rT:=rat.pow rt V
  have ru:=inverse_rational one hd (rat.mul rT (rat.add rat.one rT)) du
  have rc:=inverse_rational one hd (rat.mul (rat.sub (rat.pow rt B) rT) (rat.fixed_val 2 (2*B) rT rt r)) ci
  have rz:rationalCoefficients one hd Z.val:=by dsimp only [Z];rw [window_coeffs];exact cs.window_val 2 B (lift_rational one hd rT) (variable_rational one hd 1) _
  have rL:rationalCoefficients one hd L.val:=by rw [vl];exact cs.sub (lift_rational one hd rt) (variable_rational one hd 1)
  have rp:rationalCoefficients one hd P.val:=by
    change rationalCoefficients one hd (Lift (u*c)*(Polynomial.incl.cast (powK L V)*(Z.val*(Polynomial.incl.cast (powK Y B)+Lift T))))
    rw [Polynomial.incl.pow,Polynomial.incl.pow]
    exact cs.mul (lift_rational one hd (rat.mul ru rc)) (cs.mul (cs.pow rL V) (cs.mul rz (cs.add (cs.pow (variable_rational one hd 1) B) (lift_rational one hd rT))))
  have num:Numerator one hd hq V (fun n=>cutoff (powerSum A) n W):=by
    refine ⟨P,?_,rp,?_⟩
    · rw [size];change Bounded P.val (2*V/1);rw [Nat.div_one]
      have bound:=bounded_mul bL (bounded_mul (bounded_window 2 B T (r+1)) be)
      intro t ht;change (Lift (u*c)*((powK L V).val*(Z.val*E.val))).coeff t=0;rw [lift_coeff,bound t (by omega),mul_zero]
    · intro n
      let y:=iterate A.elems.length θ n
      let J:=Polynomial.evaluate y
      let s:=powK (ell (nodes one hd hq) n) V*(incl one hd).cast (cutoff (powerSum A) n W)
      change J.cast (SC.cast (u*c)*(powK L V*(Z*E)))=s
      have ev:J.cast E=powK y B+T:=by change J.cast (powK Y B+SC.cast T)=_;rw [J.add,J.pow,Polynomial.eval_Z,Polynomial.eval_const]
      rw [J.mul,J.mul,J.mul,J.pow,Polynomial.eval_const,show J.cast L=θ-y from lin_eval ..,
        show J.cast Z=window 2 B T y (r+1) from window_eval ..,ev]
      have node:=nodesEq n
      change D*s=powK (θ-y) V*(c*(window 2 B T y (r+1)*(powK y B+T))) at node
      calc _ = u*(D*s) := by rw [node];ac_rfl
           _ = s := by rw [←mul_assoc,mul_comm u D,du,one_mul]
  have eqW:W=B::Carlitz.geometric 2 B r:=congrArg (B::·) ge
  change Thakur.Weak.Eulerian A (B::Carlitz.geometric 2 B r)
  rw [←eqW];have div:A.elems.length-1∣W.sum:=by rw [size];exact Nat.one_dvd _
  rw [←weight] at num
  refine ⟨div,CarlitzCutoffLimits.euler_of_numerator one hd A prime_two (f:=1) (by simpa using size) hq div _ _ ?_ num⟩
  intro j;refine ⟨j+1,fun n hn l hl=>?_⟩
  exact zeta_coefficient_stable A (word 2 (2*B) B r) hp (by omega)

end MZV.ThakurGauss
