import ThakurOriginHead
import TerminalSpecialization

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint PacketCoefficients
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra TerminalLucas CarlitzCutoffInterpolation
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

def coefficientMap {L : Type v} [CutoffRing L] (f : ScalarMap K L) : ScalarMap (Poly K) (Poly L) where
  cast P:=⟨(BaseChange.seriesMap f).cast P.val,by
    obtain ⟨m,hm⟩:=P.property;refine ⟨m,fun i hi=>?_⟩
    change f.cast (P.val.coeff i)=0;rw [hm i hi,f.zero]⟩
  zero:=Subtype.ext (BaseChange.seriesMap f).zero
  one:=Subtype.ext (BaseChange.seriesMap f).one
  add a b:=Subtype.ext ((BaseChange.seriesMap f).add a.val b.val)
  mul a b:=Subtype.ext ((BaseChange.seriesMap f).mul a.val b.val)

theorem coefficientMap_Z {L : Type v} [CutoffRing L] (f : ScalarMap K L) :
    (coefficientMap f).cast Polynomial.Z=Polynomial.Z := by
  apply Subtype.ext
  change (BaseChange.seriesMap f).cast (monomial 1 1)=_
  rw [BaseChange.mono,f.one];rfl

/-- Substitute Y=1-X into an ordinary polynomial with finite-field coefficients,
then regard its coefficients as constant rational functions. -/
noncomputable def translated : ScalarMap (Poly K) (Series R) :=
  comp (Polynomial.evaluate (nodeFactor 1 (1:R))) (coefficientMap (comp constants (base one hd)))

theorem translated_X : (translated one hd).cast Polynomial.Z=nodeFactor 1 (1:R) := by
  change (Polynomial.evaluate _).cast ((coefficientMap _).cast Polynomial.Z)=_
  rw [coefficientMap_Z,Polynomial.eval_Z]

def originRelation (F : Series R) (B : Series K) :=
  ∃ P : Poly K,P.val=B ∧ Reduction one hd F ((translated one hd).cast P)

theorem originRelation_laws : RingRelation (originRelation one hd) where
  zero := ⟨0,rfl,by rw [(translated one hd).zero];exact Reduction.zero one hd⟩
  one := ⟨1,rfl,by rw [(translated one hd).one];exact Reduction.oneR one hd⟩
  add := by
    rintro a b c d ⟨P,rfl,h⟩ ⟨Q,rfl,j⟩
    exact ⟨P+Q,rfl,by rw [(translated one hd).add];exact h.add one hd j⟩
  mul := by
    rintro a b c d ⟨P,rfl,h⟩ ⟨Q,rfl,j⟩
    exact ⟨P*Q,rfl,by rw [(translated one hd).mul];exact h.mul one hd j⟩
  neg := by
    rintro a b ⟨P,rfl,h⟩
    exact ⟨-P,rfl,by rw [(translated one hd).neg];exact h.neg one hd⟩

/-- For the actual even singleton the initial polynomial on the chart y=θX,
expressed in Y=1−X, has precisely the Lucas order q(C−B(C)). -/
theorem origin_singleton (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (C : Nat) :
    let q:=A.elems.length
    let g:=cutoffCoeff (mapNodes constants (nodes one hd hq)) (scaledNode one hd q 0) ((q-1)*C)
    ∃ P : Poly K,P.val=firstPolynomial q C ∧ HasXOrder P.val (Terminal.terminalOrder p q C) ∧
      Reduction one hd g ((translated one hd).cast P) := by
  let q:=A.elems.length
  let N:=mapNodes constants (nodes one hd hq)
  let y:=scaledNode one hd q 0
  have rec (i : Nat) : originRelation one hd (g N y (i+1)) (X (q^(i+1))) := by
    refine ⟨powK Polynomial.Z (q^(i+1)),?_,?_⟩
    · change Polynomial.incl.cast (powK Polynomial.Z (q^(i+1)))=_
      rw [Polynomial.incl.pow];change powK (X 1) _=_
      rw [Xpow,Nat.one_mul]
    · rw [(translated one hd).pow,translated_X]
      exact origin_g_reduction one hd A hp size hq (i+1)
  have ch:=characteristic_of_prime_power A one hd hp size
  have hq' : 1<p^f:=size ▸ hq
  have ord:=firstPolynomial_order hp.1 hq' ch one hd C
  rw [←size] at ord
  have image:=singleton_specializes hp.1 hq' ch one hd (originRelation_laws one hd)
  rw [←size] at image
  obtain ⟨P,eq,red⟩:=image N y rec C
  exact ⟨P,eq,eq ▸ ord,red⟩

end MZV.ThakurGauss
