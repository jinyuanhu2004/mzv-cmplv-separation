import SheatsTheorem
import PrimeSuffix
import CarlitzVisibilityReduction

namespace MZV.Joint
open Thakur WordCuts FieldMoments
variable {K : Type u} [CutoffRing K]

/-- Arbitrary-depth two-term separation over any finite field, provided the
two nonempty residual words after their common prefix have depth at most two. -/
theorem finite_field_last_two (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (one : (1:K)≠0) (hd : DomainLaw K) (U I J : Word) (pu : Positive U)
    (ni : I≠[]) (nj : J≠[]) (pi : Positive I) (pj : Positive J)
    (di : I.length≤2) (dj : J.length≤2) (c : K) (hc : c≠0) :
    zeta A (U++I) = scale c (zeta A (U++J)) ↔ I=J ∧ c=1 := by
  have hf : 0<f := by cases f with
                       | zero => simp [size] at hq
                       | succ => omega
  exact finite_field_last_two_of_growth A hp hf size one hd (SheatsExchange.degree_growth A hp size hq one hd)
    U I J pu ni nj pi pj di dj c hc

end MZV.Joint

namespace MZV.ValueAlgebra.Context
open Thakur WordCuts Joint
variable {K : Type u} [CutoffRing K]

noncomputable def mzv (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f) :
    C.Indexed (zeta C.A) := C.thakur (SheatsExchange.degree_growth C.A hp size C.large C.one C.domain)

/-- Both unrestricted conclusions. The two explicit Thakur-specific hypotheses
cover vanishing-class suffixes and longer opposing tails. The remaining
algebraic hypotheses concern the actual value algebra. -/
theorem joint_from_value_relations (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (lspan : C.carlitz.spans) (lrel : C.carlitz.preserves h)
    (zspan : (C.mzv hp size).spans) (zrel : (C.mzv hp size).preserves h)
    (tails : ∀ {w u t}, Positive w → (C.mzv hp size).hidden w → w=u++t → t≠[] → (C.mzv hp size).hidden t)
    (long : LongerThakurTails C.A ((C.mzv hp size).cuts_of_relations h zspan zrel tails)) :
    Separation (zeta C.A) ∧ Separation (Carlitz.li (K:=K) C.A.elems.length) := by
  refine ⟨?_,C.carlitz_separation_from_published_inputs hp size h lspan lrel⟩
  have hf : 0<f := by
    by_cases nz : f=0
    · have hh := C.large; simp [size,nz] at hh
    · omega
  let growth := SheatsExchange.degree_growth C.A hp size C.large C.one C.domain
  let Z := (C.mzv hp size).cuts_of_relations h zspan zrel tails
  exact separation_of_residuals Z (thakur_residuals_of_comparisons C.A C.one C.domain growth Z
    (finite_field_packet_bound C.A hp hf size C.one C.domain) long) C.domain
    (fun w nw pw => ⟨_,(zeta_order C.A C.one C.domain growth w nw pw).2⟩)

end MZV.ValueAlgebra.Context
