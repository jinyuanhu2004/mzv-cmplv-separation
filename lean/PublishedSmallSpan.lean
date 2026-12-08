import CommonBasis

namespace MZV.ValueAlgebra.Context
open CutoffRing GradedPieces WordCuts Thakur
variable {K : Type u} [CutoffRing K] (C : Context K)

/-- Positive-weight spanning by small words of that weight. Rational coefficients
and positivity of every index are part of the type `Indexed.Letters`. -/
def WeightwiseSmallSpan : Prop :=
  ∀ (n : Nat), 0<n → ∀ x : C.Z, Weight C.A C.one C.domain n x.val →
    ∃ s : Indexed.Letters C, (∀ t∈s, t.2.val.sum=n ∧ C.Small t.2.val) ∧ C.carlitz.value s=x

private theorem append_values (s t : Indexed.Letters C) :
    C.carlitz.value (s++t)=C.carlitz.value s+C.carlitz.value t := by
  induction s with
  | nil => exact (zero_add _).symm
  | cons a s ih =>
    obtain ⟨r,w⟩:=a
    simp only [List.cons_append,Indexed.value,ih,add_assoc]

/-- Finite homogeneous decomposition turns positive-weight spanning into
spanning of the generated algebra. A weight-zero coefficient multiplies the
empty word, whose Carlitz value is one. -/
theorem smallSpan_of_weightwise (hw : C.WeightwiseSmallSpan) : C.SmallSpan := by
  letI := ambientRing C.one C.domain
  have piece (n : Nat) (x : C.Z) (hx : Weight C.A C.one C.domain n x.val) :
      ∃ s : Indexed.Letters C, (∀ t∈s, C.Small t.2.val) ∧ C.carlitz.value s=x := by
    cases n with
    | zero =>
      have rat : C.rat x := rational_of_weight_zero C.A C.one C.domain hx rfl
      let empty : {w : Word // Positive w} := ⟨[],by simp [Positive]⟩
      refine ⟨[(⟨x,rat⟩,empty)],?_,?_⟩
      · intro t ht;obtain rfl:=List.mem_singleton.mp ht;simp [Small,empty]
      · change x*C.carlitz.val []+0=x
        rw [show C.carlitz.val []=1 from C.carlitz.empty,mul_one,add_zero]
    | succ n =>
      obtain ⟨s,typed,eq⟩:=hw (n+1) (by omega) x hx
      exact ⟨s,fun t ht=>(typed t ht).2,eq⟩
  intro x
  obtain ⟨s,typed,eq⟩:=represents_all C.A C.one C.domain x
  have liftTerms (l : Terms (Ambient K C.domain)) (hl : Typed (pieces C.A C.one C.domain) l) :
      ∃ t : Indexed.Letters C, (∀ a∈t, C.Small a.2.val) ∧ (C.carlitz.value t).val=total l := by
    induction l with
    | nil => exact ⟨[],by simp,rfl⟩
    | cons a l ih =>
      have ha:=hl a (List.mem_cons_self ..)
      let z : C.Z:=⟨a.2,weight_in_algebra C.A C.one C.domain ha⟩
      obtain ⟨u,su,vu⟩:=piece a.1 z ha
      obtain ⟨v,sv,vv⟩:=ih (fun t ht=>hl t (List.mem_cons_of_mem _ ht))
      refine ⟨u++v,fun t ht=>(List.mem_append.mp ht).elim (su t) (sv t),?_⟩
      rw [append_values,vu]
      change a.2+(C.carlitz.value v).val=a.2+total l
      rw [vv]
  obtain ⟨t,small,val⟩:=liftTerms s typed
  exact ⟨t,small,Subtype.ext (val.trans eq)⟩

end MZV.ValueAlgebra.Context
