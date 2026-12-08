import UnconditionalOrders

/-! The two deconcatenation maps agree on every value using the common
small-index spanning family of Chang–Chen–Mishiba. In particular the
generator law proved by the Carlitz harmonic product holds for Thakur MZVs. -/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor Carlitz Carlitz.Stuffle FieldMoments
variable {K : Type u} [CutoffRing K] (C : Context K)

def Small (w : Word) := ∀ a∈w, a≤C.A.elems.length

def SmallSpan := ∀ x : C.Z, ∃ s : Indexed.Letters C,
    (∀ t∈s, C.Small t.2.val) ∧ C.carlitz.value s=x

theorem li_spans (sp : C.SmallSpan) : C.carlitz.spans := fun x => by
  obtain ⟨l,_,eq⟩ := sp x; exact ⟨l,eq⟩

section
variable {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
include hp size

theorem small_values {w : Word} (pw : Positive w) (small : C.Small w) :
    (C.mzv hp size).val w=C.carlitz.val w := by
  apply Subtype.ext
  rw [(C.mzv hp size).word_embedding pw,C.carlitz.word_embedding pw]
  apply congrArg
  exact zeta_eq_li_of_degreeFactors C.A _ _ (fun a ha d =>
    CarlitzSubspace.actual_small_power C.A C.one C.domain hp size C.large d a (pw a ha) (small a ha))

theorem small_linear_values (s : Indexed.Letters C) (small : ∀ t∈s, C.Small t.2.val) :
    (C.mzv hp size).value s=C.carlitz.value s := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨r,w⟩
    simp only [Indexed.value]
    rw [C.small_values hp size w.property (small _ (List.mem_cons_self ..)),ih (fun a ha => small _ (List.mem_cons_of_mem _ ha))]

theorem mzv_spans (sp : C.SmallSpan) : (C.mzv hp size).spans := fun x => by
  obtain ⟨l,small,eq⟩ := sp x; exact ⟨l,(C.small_linear_values hp size l small).trans eq⟩

private theorem small_cut (h : C.Direct) {w : Word} (pw : Positive w) (sm : C.Small w) :
    CoactionSupport.deconcat ((C.mzv hp size).grading h).tensor [] w=
    CoactionSupport.deconcat (C.carlitz.grading h).tensor [] w := by
  have toCut (k : Kernel C.T) : CoactionSupport.deconcat k [] w=cutSum k w := by
    simpa using (as_deconcat k [] w).symm
  rw [toCut,toCut]
  apply cut_agree
  intro l r eq
  have left {i : Nat} (hi : i∈l) : i∈w := eq ▸ List.mem_append_left r hi
  have right {i : Nat} (hi : i∈r) : i∈w := eq ▸ List.mem_append_right l hi
  have el := C.small_values hp size (w:=l) (fun i hi => pw i (left hi)) (fun i hi => sm i (left hi))
  have er := C.small_values hp size (w:=r) (fun i hi => pw i (right hi)) (fun i hi => sm i (right hi))
  change C.tensor ((C.mzv hp size).val l) (C.π.cast ((C.mzv hp size).val r))=_
  rw [el,er]; rfl

theorem common_coaction (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h) :
    (C.mzv hp size).descended h (C.mzv_spans hp size sp)=C.carlitz.descended h (C.li_spans sp) := by
  funext x
  obtain ⟨l,small,eq⟩ := sp x
  rw [←(C.small_linear_values hp size l small).trans eq,(C.mzv hp size).descended_value h _ zr,
    C.small_linear_values hp size l small,C.carlitz.descended_value h _ lr]
  clear eq x
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨r,w⟩
    simp only [Indexed.decomp]
    rw [C.small_cut hp size h w.property (small _ (List.mem_cons_self ..))]
    congr 1
    exact ih (fun t ht => small _ (List.mem_cons_of_mem _ ht)) 

theorem mzv_generator_law (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h) :
    Indexed.GeneratorLaw (C:=C) ((C.mzv hp size).descended h (C.mzv_spans hp size sp)) := by
  rw [C.common_coaction hp size h sp zr lr]; exact C.carlitz_generator_law hp size h _ lr

end
end MZV.ValueAlgebra.Context
