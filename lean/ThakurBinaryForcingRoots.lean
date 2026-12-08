import ThakurBinaryDyadicDeficit
import ThakurBinaryPlaceRelation
import ThakurTwoNodePeriods

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open TerminalLucas CarlitzInterpolationAmbient OrdinaryGauge CarlitzCutoffInterpolation CarlitzInterpolation CarlitzSubspace CarlitzPellarin ValueAlgebra BinaryPrime ThakurGauss
open CarlitzCanonical.Polynomial (Poly)
variable {R : Type u} [CutoffRing R] {T : Type v} [CutoffRing T]
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩

private theorem root_strip (α:R) (au:HasUnitInverse α) (H:Poly R) (hu:HasUnitInverse ((Polynomial.evaluate α).cast H))
    (m:Nat) (G:Poly R) (root:HasRoot (H*G) α m) : HasRoot G α m:=by
  let E:=Polynomial.evaluate α
  induction m generalizing G with
  | zero=>exact ⟨G,(one_mul _).symm⟩
  | succ m ih=>
    obtain ⟨Q,hq⟩:=root
    have atα:=congrArg E.cast hq
    have z:E.cast (lin α)=0:=by rw [lin_eval,sub_eq_add_neg,add_neg]
    rw [E.mul,E.mul,E.pow,z,pow_zero_base (by omega : 0<m+1),zero_mul] at atα
    obtain ⟨v,ev⟩:=hu
    have gv:E.cast G=0:=by
      calc _ = (E.cast H*v)*E.cast G := by rw [ev,one_mul]
           _ = _ := by rw [show (E.cast H*v)*E.cast G=v*(E.cast H*E.cast G) by ac_rfl,atα,mul_zero]
    obtain ⟨S,e⟩:=divide_root α G gv
    have red:lin α*(H*S)=lin α*(powK (lin α) m*Q):=by rw [←mul_assoc,mul_comm (lin α) H,mul_assoc,←e,hq,powK,mul_assoc]
    have hs:H*S=powK (lin α) m*Q:=by
      apply Subtype.ext
      apply cancel_node_unit (by decide : 0<1) (T:=α) ⟨au.choose,(mul_comm ..).trans au.choose_spec⟩
      have h:=congrArg Subtype.val red
      change (lin α).val*(H*S).val=(lin α).val*(powK (lin α) m*Q).val at h
      rwa [lin_series] at h
    obtain ⟨Z,zz⟩:=ih S ⟨Q,hs⟩
    exact ⟨Z,by rw [e,zz,powK,mul_assoc]⟩

/-- Multiplication by a polynomial with invertible value at a unit point
preserves the obstruction coming from a smaller nonzero polynomial. -/
theorem product_not_root (α:R) (au:HasUnitInverse α) {H G:Poly R}
    (hu:HasUnitInverse ((Polynomial.evaluate α).cast H)) {m N:Nat} (small:m<N)
    (bd:Bounded G.val m) (live:G≠0) : ¬HasRoot (H*G) α N:=by
  intro root
  obtain ⟨Z,eq⟩:=root_strip α au H hu N G root
  have zn:Z.val≠0:=by intro zz;have v:Z=0:=Subtype.ext zz;rw [v,mul_zero] at eq;exact live eq
  obtain ⟨d,bdZ⟩:=Z.property;obtain ⟨l,_,bl,tl⟩:=last_nonzero Z.val d bdZ zn
  have h:=last_power α Z.val bl tl N
  have zero:=bd (l+N) (by omega)
  rw [eq] at zero
  change (Polynomial.incl.cast (powK (lin α) N)*Z.val).coeff _=0 at zero
  rw [Polynomial.incl.pow,show Polynomial.incl.cast (lin α)=nodeFactor 1 α from lin_series α] at zero
  exact h zero

/-- Coefficientwise specialization commutes with evaluation at related
points for arbitrary bounded polynomials over related coefficient rings. -/
theorem polynomial_eval_rel {E:R→T→Prop} (laws:RingRelation E) {X:Poly R} {Y:Poly T}
    (eq:EqCoeffs E X.val Y.val) {x:R} {y:T} (xy:E x y) :
    E ((Polynomial.evaluate x).cast X) ((Polynomial.evaluate y).cast Y):=by
  obtain ⟨a,ba⟩:=X.property;obtain ⟨b,bb⟩:=Y.property
  have ex:=Polynomial.value_eq x X (m:=a+b) (fun i hi=>ba i (by omega))
  have ey:=Polynomial.value_eq y Y (m:=a+b) (fun i hi=>bb i (by omega))
  change E (Polynomial.chosenValue x X) (Polynomial.chosenValue y Y)
  rw [ex,ey]
  unfold valueAt
  generalize a+b+1=j
  induction j with
  | zero=>exact laws.zero
  | succ j ih=>exact laws.add ih (laws.mul (eq j) (map_pow laws xy j))

variable {K : Type w} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "C" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing C:=ambientRing one hd

/-- Normalize the three residue factors. The optional scalar is the
inverse-bracket unit left over by descent. -/
theorem forcing_roots {n e:Nat} (P:Place K n) (large:2≤n) (H G:Poly P.R) {σ:P.R}
    (unit:HasUnitInverse σ) (hv:(Polynomial.evaluate P.α).cast H=1)
    (zero:(Polynomial.evaluate P.α).cast G=0)
    (next:(Polynomial.evaluate (powK P.α 2)).cast G=powK (factor P.α 1) (e+1))
    (bound:Bounded G.val (2*(e+1))) :
    let F:=Polynomial.consts.cast σ*(H*G)
    F.val≠0 ∧ (Polynomial.evaluate P.α).cast F=0 ∧
      (2*(e+1)<2^n→¬HasRoot F P.α (2^n)):=by
  let E:=Polynomial.evaluate P.α
  let B:=Polynomial.consts.cast σ*H
  have eq:(Polynomial.consts.cast σ*(H*G))=B*G:=(mul_assoc ..).symm
  have ub:HasUnitInverse (E.cast B):=by
    change HasUnitInverse (E.cast (Polynomial.consts.cast σ*H));rw [E.mul,hv,mul_one,Polynomial.eval_const];exact unit
  have un:=unit_pow (P.lower 1 (by decide) (by omega)) (e+1)
  have live:G≠0:=by
    intro z;rw [z,(Polynomial.evaluate _).zero] at next
    obtain ⟨w,uw⟩:=un;rw [←next,zero_mul] at uw;exact P.nontrivial uw.symm
  have nons (m:Nat) (big:2*(e+1)<m):¬HasRoot (B*G) P.α m:=
    product_not_root P.α (P.alpha_unit large) ub big bound live
  dsimp only;rw [eq]
  refine ⟨?_,?_,fun h=>nons _ h⟩
  · intro z;have p:B*G=0:=Subtype.ext z
    exact nons (2*(e+1)+1) (by omega) ⟨0,by rw [p,mul_zero]⟩
  · rw [E.mul,zero,mul_zero]

end MZV.ThakurVisibility.BinaryPole
