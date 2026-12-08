import JointAllFiniteFields
import PublishedCoaction
import PublishedWeight
import PublishedGeneratorSpan

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Joint CutoffRing FieldMoments WordCuts
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat}
variable (hp : PrimeBase p) (size : C.A.elems.length=p^f)

/-- The all-fields separation theorem from weight directness for Thakur
MZV monomials (Chang), same-weight spanning by the common small words
(Chang–Chen–Mishiba), and the common coaction (Tsui). -/
theorem joint_from_weight_spaces (chang : C.PureWeightDirect)
    (span : C.WeightwiseSmallSpan) (delta : C.TsuiCoaction hp size) :
    Separation (zeta C.A) ∧ Separation (li (K:=K) C.A.elems.length) := by
  have direct := C.direct_of_pure_and_smallSpan hp size chang span
  obtain ⟨mz,li⟩ := delta.preserves_both direct
  exact C.joint_all_finite_fields hp size direct (C.smallSpan_of_weightwise span) mz li

/-- The weightwise spanning conclusion of Chang–Chen–Mishiba, Corollary
3.7, for the indicated evaluation. A nonempty Thakur basis word has
entries at most q and its final entry is strictly smaller than q. -/
def ThakurBasisSpans {e : Evaluation K} (V : C.Indexed e) : Prop :=
  ∀ w : {u : Word // Positive u}, w.val≠[] → ∃ s : Indexed.Letters C,
    (∀ t∈s, t.2.val.sum=w.val.sum ∧ C.Small t.2.val ∧ t.2.val.getLastD 0<C.A.elems.length) ∧
    V.value s=V.val w.val

/-- The full separation result from three cited results on the actual
values. The two spanning statements are the two instances of the same
corollary, with each expansion evaluated in its own realization. -/
theorem joint_from_literature (chang : C.PureWeightDirect)
    (ccm : C.ThakurBasisSpans (C.mzv hp size) ∧ C.ThakurBasisSpans C.carlitz)
    (tsui : C.TsuiCoaction hp size) :
    Separation (zeta C.A) ∧ Separation (li (K:=K) C.A.elems.length) := by
  apply C.joint_from_weight_spaces hp size chang _ tsui
  apply C.weightwiseSmallSpan_of_words
  · intro w pw ne
    obtain ⟨s,hs,eq⟩ := ccm.1 ⟨w,pw⟩ ne
    have small := fun t ht => (hs t ht).2.1
    refine ⟨s,fun t ht => ⟨(hs t ht).1,small t ht⟩,?_⟩
    rw [←C.small_linear_values hp size s small,eq,(C.mzv hp size).word_embedding pw]
  · intro w pw ne
    obtain ⟨s,hs,eq⟩ := ccm.2 ⟨w,pw⟩ ne
    refine ⟨s,fun t ht => ⟨(hs t ht).1,(hs t ht).2.1⟩,?_⟩
    rw [eq,C.carlitz.word_embedding pw]

/-- The equivalent two-summand formulation with the same literature inputs. -/
theorem two_term_from_literature (chang : C.PureWeightDirect)
    (ccm : C.ThakurBasisSpans (C.mzv hp size) ∧ C.ThakurBasisSpans C.carlitz)
    (tsui : C.TsuiCoaction hp size) :
    TwoTermRelations (zeta C.A) ∧ TwoTermRelations (li (K:=K) C.A.elems.length) := by
  obtain ⟨mz,li⟩ := C.joint_from_literature hp size chang ccm tsui
  exact ⟨C.two_term_of_separation mz,C.two_term_of_separation li⟩

end MZV.ValueAlgebra.Context
