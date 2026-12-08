import ThakurBinaryDoubledInterpolants

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape BinaryPrime TerminalLucas
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- The strict singleton evaluated at the next indeterminate equals its
inclusive version at the current one, times the missing Carlitz factor. -/
theorem singleton_step_identity (A : Alphabet K) (size : A.elems.length=2) {p : Nat} (pos : 0<p) :
    let N:=mapNodes constants (nodes one hd (by decide : 1<2))
    let G:=cutoffCoeff N (X 1) p;let H:=G+interpolator N (X 1) (p-1)
    spread 2 G=powK (nodeFactor 2 θ) p*H := by
  let q:=A.elems.length;have hq:1<q:=by dsimp[q];omega
  let N:=nodes one hd hq;let M:=mapNodes Polynomial.consts N;let g:=cutoffCoeff M Polynomial.Z p
  let f:=interpolator M Polynomial.Z (p-1);let L:=Polynomial.consts.cast θ-powK Polynomial.Z q
  have sz:A.elems.length=2^1:=by simpa using size
  have pi:p-1+1=p:=by omega
  have cn (y : R) : mapNodes (Polynomial.evaluate y) M=N:=by dsimp only [M];cases N with | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
  have gn (n : Nat) : (Polynomial.evaluate (iterate q θ n)).cast g=powK (ell N n) p*(incl one hd).cast (cutoff (powerSum A) n [p]):=by
    dsimp only [g];rw [map_cutoffCoeff,Polynomial.eval_Z,cn]
    have z:=actual_cutoff one hd A prime_two sz hq n (p-1) (by rw [size];exact Nat.one_dvd _)
    rwa [pi] at z
  have fn (n : Nat) : (Polynomial.evaluate (iterate q θ n)).cast f=powK (ell N n) p*(incl one hd).cast (powerSum A n p):=by
    dsimp only [f];rw [map_interpolator,Polynomial.eval_Z,cn]
    have z:=actual_interpolation one hd A prime_two sz hq n (p-1);rwa [pi] at z
  have poly:spreadPoly q g=powK L p*(g+f):=by
    apply node_equal one hd hq;intro n
    let y:=iterate q θ n;let I:=incl one hd
    have yq:powK y q=iterate q θ (n+1):=rfl
    have evalL:(Polynomial.evaluate y).cast L=θ-powK y q:=by dsimp[L];rw [map_sub,Polynomial.eval_const,(Polynomial.evaluate _).pow,Polynomial.eval_Z]
    have scale:ell N (n+1)=(θ-powK y q)*ell N n:=by
      change (-(powK y q-θ))*ell N n=_;rw [show -(powK y q-θ)=θ-powK y q from (neg_unique ((sub_chain θ (powK y q) θ).trans (by rw [sub_eq_add_neg,add_neg]))).symm]
    rw [spreadPoly_eval (by omega : 0<q),show powK (iterate q θ n) q=iterate q θ (n+1) from yq,gn,
      (Polynomial.evaluate _).mul,(Polynomial.evaluate _).pow,(Polynomial.evaluate _).add,gn,fn,evalL,scale,pow_mul,cutoff_succ_cons]
    change (_*_)*I.cast (cutoff (powerSum A) n [p]+powerSum A n p*1)=_
    rw [mul_one,I.add,mul_assoc,mul_add (powK (ell N n) p)]
  have pv:=congrArg Subtype.val poly
  change spread q g.val=(@Polynomial.incl R _).cast (powK L p*(g+f)) at pv
  rw [Polynomial.incl.mul,Polynomial.incl.pow,Polynomial.incl.add] at pv
  have m:mapNodes (@Polynomial.incl R _) M=mapNodes constants N:=by dsimp[M];cases N;rfl
  have gval:g.val=cutoffCoeff (mapNodes constants N) (X 1) p:=by change (@Polynomial.incl R _).cast (cutoffCoeff M Polynomial.Z p)=_;rw [map_cutoffCoeff,m];rfl
  have fval:f.val=interpolator (mapNodes constants N) (X 1) (p-1):=by change (@Polynomial.incl R _).cast (interpolator M Polynomial.Z (p-1))=_;rw [map_interpolator,m];rfl
  have lv:L.val=nodeFactor q θ:=by change (@Polynomial.incl R _).cast (_-_)=_;rw [map_sub,Polynomial.incl.pow];change Lift θ-powK (X 1) q=_;rw [Xpow,Nat.one_mul];rfl
  change spread q g.val=powK L.val p*(g.val+f.val) at pv;rw [gval,fval,lv] at pv
  have trans {r : Nat} (hq':1<r) (eq:r=2) :
      let M':=mapNodes constants (nodes one hd hq')
      spread r (cutoffCoeff M' (X 1) p)=powK (nodeFactor r θ) p*(cutoffCoeff M' (X 1) p+interpolator M' (X 1) (p-1)) →
      let M₂:=mapNodes constants (nodes one hd (by decide : 1<2))
      spread 2 (cutoffCoeff M₂ (X 1) p)=powK (nodeFactor 2 θ) p*(cutoffCoeff M₂ (X 1) p+interpolator M₂ (X 1) (p-1)):=by subst r;exact id
  exact trans hq size pv

section
variable {T : Type v} [CutoffRing T]
private theorem even_pow_strip (a : T) (unit : HasUnitInverse a) (m : Nat) (F : Series T)
    (he : supported 2 0 (powK (nodeFactor 2 a) m*F)) : supported 2 0 F:=by
  induction m with
  | zero=>simpa only [powK,one_mul] using he
  | succ m ih=>apply ih;rw [powK,mul_assoc] at he;exact even_strip a unit _ he (by decide : 0<1)

private theorem decimate_power_node (a : T) (p : Nat) (H : Series T) :
    decimate 2 (powK (nodeFactor 2 a) p*H)=powK (nodeFactor 1 a) p*decimate 2 H:=by
  induction p with
  | zero=>simp only [powK,one_mul]
  | succ p ih=>rw [powK,powK,mul_assoc,mul_assoc,show 2=2*1 from rfl,decimate_node (by decide : 0<2),ih]

/-- After a regular specialization, the odd singleton weak numerator has
exactly the required linear factor times a polynomial in fourth powers. -/
theorem odd_weak_factor (A : Alphabet K) (size : A.elems.length=2) {p : Nat} (pos : 0<p) (odd : ¬2∣p)
    {V : R→T→Prop} (laws : RingRelation V) (fn : ∀{s y z},V s y→V s z→y=z) (a : T) (at₀ : V θ a)
    (ch : (1:T)+1=0) (unit : HasUnitInverse a) (Gp Pp : Series T)
    (g : EqCoeffs V (cutoffCoeff (mapNodes constants (nodes one hd (by decide : 1<2))) (X 1) p) Gp)
    (h : EqCoeffs V (interpolator (mapNodes constants (nodes one hd (by decide : 1<2))) (X 1) (p-1)) Pp) :
    ∃Q:Series T, Bounded Q ((p-1)/2) ∧ Gp+Pp=spread 2 (nodeFactor 1 a*spread 2 Q) := by
  let N:=nodes one hd (by decide : 1<2);let M:=mapNodes constants N
  let G:=cutoffCoeff M (X 1) p;let Pp₀:=interpolator M (X 1) (p-1)
  let H:=Gp+Pp;let f:=decimate 2 H
  have ser:=series_rel laws
  have vg:EqCoeffs V (spread 2 G) (spread 2 Gp):=by
    intro i;change V (if i%2=0 then G.coeff (i/2) else 0) (if i%2=0 then Gp.coeff (i/2) else 0)
    split <;> first | exact g _ | exact laws.zero
  have nf:EqCoeffs V (nodeFactor 2 θ) (nodeFactor 2 a):=by
    change EqCoeffs V (Lift θ-X 2) (Lift a-X 2)
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact ser.add (mono_rel laws 0 at₀) (ser.neg (mono_rel laws 2 laws.one))
  have vf:=ser.mul (map_pow ser nf p) (ser.add g h)
  have source:=singleton_step_identity one hd A size pos
  change spread 2 G=powK (nodeFactor 2 θ) p*(G+Pp₀) at source
  rw [source] at vg
  have e:spread 2 Gp=powK (nodeFactor 2 a) p*H:=by apply Series.ext;funext i;exact fn (vg i) (vf i)
  have d:=congrArg (decimate 2) e;rw [decimate_spread (by decide : 0<2),decimate_power_node] at d
  have evenG:=relation_support laws.zero fn g (even_interpolation N p).2
  have evenP:=relation_support laws.zero fn h (even_interpolation N (p-1)).1
  have evenH:supported 2 0 H:=support_add evenG evenP
  have ev:supported 2 0 (powK (nodeFactor 1 a) p*f):=d ▸ evenG
  let z:=p/2
  have pn:p=2*z+1:=by dsimp[z];omega
  have sq:powK (nodeFactor 1 a) 2=nodeFactor 2 (powK a 2):=by
    change nodeFactor 1 a*(nodeFactor 1 a*1)=_;rw [mul_one,square_factor ch,binary_factor ch]
  have fact:powK (nodeFactor 1 a) p=powK (nodeFactor 2 (powK a 2)) z*nodeFactor 1 a:=by
    rw [pn,powK,←pow_iters,sq,mul_comm]
  rw [fact,mul_assoc] at ev
  have a2:=unit_pow unit 2
  have base:=even_pow_strip _ a2 z _ ev
  have bg:Bounded Gp (2*p):=rel_bound one hd V laws.zero fn g (by simpa using cutoff_bounded (by decide : 1<2) N p)
  have bp:Bounded Pp (2*(p-1)):=rel_bound one hd V laws.zero fn h (by simpa using interpolator_bounded (by decide : 1<2) N (p-1))
  have bh:Bounded H (2*p):=Carlitz.Analytic.bounded_add bg (fun i hi=>bp i (by omega))
  have bf:Bounded f p:=fun i hi=>bh (2*i) (by omega)
  have bo:Bounded (oddSection f) ((p-1)/2):=fun i hi=>bf (2*i+1) (by omega)
  refine ⟨oddSection f,bo,?_⟩
  exact (spread_even_iff H evenH).symm.trans (congrArg (spread 2) (odd_factor ch a f base))
end

end MZV.ThakurVisibility.BinaryPole
