import ThakurBinarySaturatedSource
import ThakurBinaryPlaceRelation

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape BinaryPrime TerminalLucas
open Carlitz.Analytic (Bounded)
variable {T : Type v} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x+y) := ⟨add_comm⟩

/-- A unit a+a² absorbs the additive constant introduced by monic descent. -/
theorem restore_constant (ch : (1:T)+1=0) (w : Nat) (a c : T) (unit : HasUnitInverse (a+powK a 2))
    (J G : Series T) (bj : Bounded J (w-1)) (eq : spread 2 J+(Lift a+X w)*J=G+Lift c) :
    ∃H : Series T,Bounded H w ∧ spread 2 H+(Lift a+X w)*H=G := by
  obtain ⟨z,iz⟩:=unit
  let A:=(Lift a+X w : Series T);let t:=c*z;let H:=J+Lift t*A
  have cs:(1:Series T)+1=0:=by change (constants.cast 1+constants.cast 1:Series T)=0;rw [←constants.add,ch,constants.zero]
  have hv:=diagonal_error (binary_frobenius cs) ch w a
  change spread 2 A+A*A=Lift (a+powK a 2) at hv
  have ti:t*(a+powK a 2)=c:=by dsimp[t];rw [mul_assoc,mul_comm z,iz,mul_one]
  refine ⟨H,?_,?_⟩
  · intro i hi
    change J.coeff i+(Lift t*A).coeff i=0;rw [bj i (by omega),zero_add,lift_coeff]
    change t*((if i=0 then a else 0)+(if i=w then 1 else 0))=0
    rw [if_neg (by omega),if_neg (by omega),add_zero,mul_zero]
  · change spread 2 (J+Lift t*A)+A*(J+Lift t*A)=G
    rw [binary_spread_add,spread_scale,mul_add]
    have shuffle (a b c d : Series T) : a+b+(c+d)=(a+c)+(b+d):=by ac_rfl
    calc _=(spread 2 J+A*J)+Lift t*(spread 2 A+A*A):=by
          rw [mul_add (Lift t) (spread 2 A) (A*A),show A*(Lift t*A)=Lift t*(A*A) by ac_rfl];exact shuffle ..
         _=G+(Lift c+Lift c):=by rw [eq,hv,←constants.mul,ti,add_assoc]
         _=G:=by rw [←constants.add,show c+c=0 by have s:=congrArg (fun x:T=>x*c) ch;simpa only [add_mul,one_mul,zero_mul] using s,constants.zero,add_zero]

private theorem node_power {S : Type w} [CutoffRing S] (ch : (1:S)+1=0) (θ : S) (d : Nat) :
    powK (nodeFactor 1 θ) (2^d)=Lift (powK θ (2^d))+X (2^d) := by
  have cs:(1:Series S)+1=0:=by change (constants.cast 1+constants.cast 1:Series S)=0;rw [←constants.add,ch,constants.zero]
  have opposite : -(X 1:Series S)=X 1:=by
    have o:=congrArg (fun x:Series S=>x*X 1) cs
    exact (neg_unique (by simpa only [add_mul,one_mul,zero_mul] using o : (X 1:Series S)+X 1=0)).symm
  rw [nodeFactor,sub_eq_add_neg,opposite]
  induction d with
  | zero=>change (_+_)*1=Lift (θ*1)+X 1;rw [mul_one,mul_one]
  | succ d ih=>rw [Nat.pow_succ,←pow_iters,ih,(binary_frobenius cs).add,←constants.pow,pow_iters,Xpow]

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- A saturated singleton obstruction produces the full specialized
weight-2N gauge equation at any regular coefficient specialization with exact
degree-n orbit. All four numerator factors are the actual interpolants. -/
theorem saturated_place (A : Alphabet K) (size : A.elems.length=2) {p b k e : Nat}
    (P : Place K (k+1)) (big : 2≤k+1) (o : Obstruction A [p] b (2^(k+1)+e))
    (odd : ¬2∣e) (cap : e+1<2^(k+1)-1) (ps : p<2^(k+1)-1) (bs : b<2^(k+1))
    (saturated : p+b+(2^(k+1)+e)=2*2^(k+1)) :
    let V:=P.rel one hd big;let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    let C:=2^(k+1);let w:=2*C
    ∃Gp Pp Pb A₀ : Series P.R, ∃σ : P.R, ∃H : Series P.R,
      EqCoeffs V (cutoffCoeff M (X 1) p) Gp ∧
      EqCoeffs V (interpolator M (X 1) (p-1)) Pp ∧
      EqCoeffs V (interpolator M (X 1) (b-1)) Pb ∧
      EqCoeffs V (cutoffCoeff M (X 1) (e+1)) A₀ ∧ HasUnitInverse σ ∧ Bounded H w ∧
      spread 2 H+(Lift (powK P.α 2)+X w)*H=
        (Lift σ*linearFactors (Lift P.α) (X 1) (k+1))*(Pb*(A₀*(Gp+Pp))) := by
  let C:=2^(k+1);let w:=2*C;let N:=nodes one hd (by decide : 1<2);let M:=mapNodes constants N;let B:=bracket 2 θ (k+1)
  let V:=P.rel one hd big;let α:=P.α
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
  have red:=mixed_singleton_residue ser source M (X 1) (Lift α) (X 1) po var target (binary_frobenius target)
    (fun i=>Lift (u i)) (k:=k) (fun i l=>mono_rel laws 0 (ur i l)) orb p b e odd cap ps bs
  obtain ⟨Gp,Pp,Pb,A₀,hGp,hPp,hPb,hA₀,fg⟩:=red
  have liftB:bracket 2 M.t (k+1)=Lift B:=by
    change bracket 2 (constants.cast θ) (k+1)=constants.cast (bracket 2 θ (k+1));rw [bracket,bracket,map_sub,map_iter]
  have fromInv (i : Nat) : invPowers (fun i=>Lift (u i)) i=Lift (invPowers u i):=by
    induction i with
    | zero=>exact constants.one.symm
    | succ i ih=>change Lift (u i)*powK _ 2=constants.cast (u i*powK _ 2);rw [ih,constants.mul,constants.pow]
  let σ:=powK (invPowers u k) 2
  rw [liftB,fromInv,←constants.pow] at fg
  let F:=interpolator M (X 1) (b-1)*((cutoffCoeff M (X 1) p+interpolator M (X 1) (p-1))*cutoffCoeff M (X 1) (C+e))
  let E:=(Lift σ*linearFactors (Lift α) (X 1) (k+1))*(Pb*(A₀*(Gp+Pp)))
  change EqCoeffs V (Lift B*F) E at fg
  have src:=mixed_source one hd A size o
  rw [saturated] at src
  obtain ⟨g,bg,_,ge⟩:=src;change Bounded g (w/(2-1)) at bg;simp only [Nat.reduceSub,Nat.div_one] at bg
  have pw:powK (nodeFactor 1 θ) w=Lift (powK θ w)+X w:=by
    have ww:w=2^((k+1)+1):=(Nat.pow_succ' ..).symm
    rw [ww];exact node_power cc θ _
  change spread 2 g=powK (nodeFactor 1 θ) w*g+F at ge;rw [pw] at ge
  have wp:0<w:=by dsimp[w,C];have:=Nat.pow_pos (by decide : 0<2) (n:=k+1);omega
  obtain ⟨J,c,bj,eq⟩:=reduce_degree (binary_frobenius source) cc w wp _ B g F bg ge
  have atTop:V (powK θ w) (powK α 2):=by
    have h:=map_pow laws (P.theta one hd big) w
    have ae:powK α w=powK α 2:=by rw [show w=C*2 by dsimp[w];rw [Nat.mul_comm],←pow_iters,show powK α C=α from P.fixed]
    rwa [ae] at h
  obtain ⟨J',d,bj',eq'⟩:=transfer laws (P.functional one hd big) atTop wp J _ E c bj eq fg
  have ai:HasUnitInverse (α+powK α 2):=by have v:=P.lower 1 (by decide) big;change HasUnitInverse (powK α 2+α) at v;rw [add_comm];exact v
  have ai':=unit_pow ai 2;rw [(binary_frobenius ch).add] at ai'
  obtain ⟨H,bh,eh⟩:=restore_constant ch w (powK α 2) d ai' J' E bj' eq'
  have invU (i : Nat) (l:i≤k) : HasUnitInverse (invPowers u i):=by
    induction i with
    | zero=>exact ⟨1,mul_one _⟩
    | succ i ih=>exact unit_mul (un i (by omega)) (unit_pow (ih (by omega)) 2)
  exact ⟨Gp,Pp,Pb,A₀,σ,H,hGp,hPp,hPb,hA₀,unit_pow (invU k (Nat.le_refl _)) 2,bh,eh⟩

end MZV.ThakurVisibility.BinaryPole
