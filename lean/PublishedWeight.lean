import PublishedSmallSpan

/-!
Chang, *Linear independence of monomials of multizeta values in positive
characteristic*, Theorem 2.2.1, gives directness for the algebra generated
by Thakur MZVs over the rational function field. Chang–Chen–Mishiba,
*On Thakur's basis conjecture*, Corollary 3.7, places each unit-argument
CMPLV in the MZV span of the same weight. This file transfers both inputs
to the joint algebra.
-/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts GradedPieces FieldMoments
variable {K : Type u} [CutoffRing K] (C : Context K)

/-- Rational homogeneous expressions formed from Thakur MZVs alone. -/
inductive MZVWeight : Nat → Ambient K C.domain → Prop
  | zero (n) : MZVWeight n (embed C.one C.domain 0)
  | rational {x} : IsRational C.domain x → MZVWeight 0 x
  | word (w) : Positive w → MZVWeight w.sum (embed C.one C.domain (zeta C.A w))
  | add {n x y} : MZVWeight n x → MZVWeight n y → MZVWeight n (plus C.domain x y)
  | neg {n x} : MZVWeight n x → MZVWeight n (opp C.domain x)
  | mul {n m x y} : MZVWeight n x → MZVWeight m y → MZVWeight (n+m) (times C.domain x y)

/-- Chang's direct-sum statement restricted to rational coefficients. -/
def PureWeightDirect : Prop := by
  letI := ambientRing C.one C.domain
  exact ∀ s : Terms (Ambient K C.domain), (∀ t∈s, C.MZVWeight t.1 t.2) →
    total s=0 → ∀ n, part n s=0

/-- The same-weight containment in Chang–Chen–Mishiba, Corollary 3.7. -/
def CMPLVInMZVWeight : Prop :=
  ∀ w, Positive w → C.MZVWeight w.sum (embed C.one C.domain (Carlitz.li C.A.elems.length w))

theorem mzvWeight_of_joint (cm : C.CMPLVInMZVWeight) {n x}
    (h : Weight C.A C.one C.domain n x) : C.MZVWeight n x := by
  induction h with
  | zero => exact .zero _
  | rational nv hu hv => exact .rational ⟨_,_,nv,hu,hv,rfl⟩
  | mz w pw => exact .word w pw
  | cm w pw => exact cm w pw
  | add _ _ a b => exact .add a b
  | neg _ a => exact .neg a
  | mul _ _ a b => exact .mul a b

theorem direct_of_mzvWeight (pure : C.PureWeightDirect) (cm : C.CMPLVInMZVWeight) :
    C.Direct := by
  intro s typed zero n
  exact pure s (fun t ht => C.mzvWeight_of_joint cm (typed t ht)) zero n

/-- Weightwise spanning on the pure Thakur algebra suffices after the
same-weight containment for unit-argument CMPLVs. -/
def PureWeightwiseSmallSpan : Prop :=
  ∀ n, 0<n → ∀ x : C.Z, C.MZVWeight n x.val →
    ∃ s : Indexed.Letters C, (∀ t∈s, t.2.val.sum=n ∧ C.Small t.2.val) ∧ C.carlitz.value s=x

theorem weightwiseSmallSpan_of_pure (sp : C.PureWeightwiseSmallSpan) (cm : C.CMPLVInMZVWeight) :
    C.WeightwiseSmallSpan := fun n pn x hx => sp n pn x (C.mzvWeight_of_joint cm hx)

/-- Homogeneous rational sums of individual MZVs lie in the pure piece. -/
theorem mzvWeight_of_sum {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (n : Nat) (s : Indexed.Letters C) (wt : ∀ t∈s, t.2.val.sum=n) :
    C.MZVWeight n (((C.mzv hp size).value s).val) := by
  induction s with
  | nil => exact .zero n
  | cons t s ih =>
    obtain ⟨r,w⟩ := t
    have wh := wt (r,w) (List.mem_cons_self ..)
    have hw : C.MZVWeight n (((C.mzv hp size).val w.val).val) := by
      rw [(C.mzv hp size).word_embedding w.property,←wh]
      exact .word w.val w.property
    have term := MZVWeight.mul (C:=C) (MZVWeight.rational r.property) hw
    rw [Nat.zero_add] at term
    exact .add term (ih fun v hv => wt v (List.mem_cons_of_mem _ hv))

/-- Corollary 3.7 formulated literally as a rational same-weight expansion
of each CMPLV in individual strict MZVs. -/
def CMPLVWeightExpansion {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f) : Prop :=
  ∀ w : {v : Word // Positive v}, ∃ s : Indexed.Letters C,
    (∀ t∈s, t.2.val.sum=w.val.sum) ∧ (C.mzv hp size).value s=C.carlitz.val w.val

theorem cmplvInMZVWeight_of_expansion {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (span : C.CMPLVWeightExpansion hp size) :
    C.CMPLVInMZVWeight := by
  intro w pw
  obtain ⟨s,wt,eq⟩ := span ⟨w,pw⟩
  have h := C.mzvWeight_of_sum hp size w.sum s wt
  rw [eq,C.carlitz.word_embedding pw] at h
  exact h

theorem joint_grading_and_spanning {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (chang : C.PureWeightDirect) (cm : C.CMPLVWeightExpansion hp size)
    (sp : C.PureWeightwiseSmallSpan) : C.Direct ∧ C.SmallSpan := by
  have h := C.cmplvInMZVWeight_of_expansion hp size cm
  exact ⟨C.direct_of_mzvWeight chang h,C.smallSpan_of_weightwise (C.weightwiseSmallSpan_of_pure sp h)⟩

/-- The existing weightwise spanning interface yields the required MZV
expansions: all indices in a small expansion have identical Thakur and
Carlitz values. At weight zero the empty word represents one. -/
theorem cmplvWeightExpansion_of_smallSpan {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (sp : C.WeightwiseSmallSpan) :
    C.CMPLVWeightExpansion hp size := by
  intro w
  obtain ⟨w,pw⟩ := w
  cases w with
  | nil =>
    let k : {r : C.Z // C.rat r} := ⟨1,C.scalar_field.one⟩
    let empty : {v : Word // Positive v} := ⟨[],pw⟩
    refine ⟨[(k,empty)],?_,?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      rfl
    · change 1*(C.mzv hp size).val []+0=C.carlitz.val []
      rw [show (C.mzv hp size).val []=1 from (C.mzv hp size).empty,
        show C.carlitz.val []=1 from C.carlitz.empty,mul_one,add_zero]
  | cons a w =>
    have ha := pw a (List.mem_cons_self ..)
    have pn : 0<(a::w).sum := by simp only [List.sum_cons];omega
    obtain ⟨s,typed,eq⟩ := sp _ pn _ (C.carlitz.val_weight (a::w))
    exact ⟨s,fun t ht => (typed t ht).1,
      (C.small_linear_values hp size s (fun t ht => (typed t ht).2)).trans eq⟩

theorem direct_of_pure_and_smallSpan {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (chang : C.PureWeightDirect) (sp : C.WeightwiseSmallSpan) :
    C.Direct := C.direct_of_mzvWeight chang
      (C.cmplvInMZVWeight_of_expansion hp size (C.cmplvWeightExpansion_of_smallSpan hp size sp))


end MZV.ValueAlgebra.Context

