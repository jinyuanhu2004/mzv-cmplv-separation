import ResidualConcrete

/-! Eulerianity and suffix descent in the concrete value algebra. -/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor Carlitz Carlitz.Analytic
variable {K : Type u} [CutoffRing K] {C : Context K} {e : Evaluation K}

namespace Indexed
variable (V : C.Indexed e)

theorem word_embedding {w : Word} (pw : Positive w) :
    (V.val w).val=embed C.one C.domain (e w) := by
  rw [V.val_positive pw,←V.faithful_val,V.realization.val_eq _ pw,V.into_series]

theorem terminal_tensor (h : C.Direct) (w : Word) :
    (V.grading h).tensor w []=C.tensor (V.val w) 1 := by
  change C.tensor _ (C.π.cast (V.realization.val []))=_
  rw [V.empty,C.π.one]

theorem period_primitive (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) {w : Nat} {x : C.Z}
    (period : C.PeriodPower w x) : C.Primitive (V.descended h spans) x := by
  have unit : C.Primitive (V.descended h spans) 1 := by
    have eq := V.descended_index h spans rel [] (by simp [Positive])
    change _=C.tensor (V.realization.val []) (C.π.cast (V.realization.val [])) at eq
    rw [V.empty,C.π.one] at eq
    exact eq
  have powers (k : Nat) : C.Primitive (V.descended h spans) (FieldMoments.powK C.generator k) := by
    induction k with
    | zero => exact unit
    | succ k ih =>
      change V.descended h spans (C.generator*FieldMoments.powK C.generator k)=_
      change V.descended h spans _=C.tensor _ 1 at ih
      rw [gen,ih]; rfl
  rcases period with rfl|⟨_,r,hr,rfl⟩
  · have e0 := V.descended_value h spans rel []
    change V.descended h spans 0=0 at e0
    exact e0.trans (simple_left_zero ..).symm
  · change V.descended h spans (r*_)=_
    rw [V.descended_linear h spans rel r hr,powers _]; rfl

theorem word_primitive_iff (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (w : Word) (pw : Positive w) :
    C.Primitive (V.descended h spans) (V.val w) ↔
      CoactionSupport.deconcat (V.grading h).tensor [] w=(V.grading h).tensor w [] := by
  have expn : V.descended h spans (V.val w)=CoactionSupport.deconcat (V.grading h).tensor [] w := by
    rw [V.val_positive pw,V.descended_index h spans rel _ pw]
  unfold Primitive
  rw [expn,V.terminal_tensor h]

/-- A suffix of a coinvariant indexed value is itself coinvariant, since each
nonterminal cut of the suffix is also a cut of the original word. -/
theorem primitive_suffix (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    {w U T : Word} (pw : Positive w) (cut : w=U++T)
    (prim : C.Primitive (V.descended h spans) (V.val w)) :
    C.Primitive (V.descended h spans) (V.val T) := by
  have pt : Positive T := fun a ha => pw a (cut ▸ List.mem_append_right _ ha)
  apply (V.word_primitive_iff h spans rel _ pt).2
  have all {l t : Word} (eq : w=l++t) (ne : t≠[]) := hidden_suffix_of_primitive
    (V.grading h) pw eq ne ((V.word_primitive_iff h spans rel _ pw).1 prim)
  apply Eq.trans (only_terminal (V.grading h) [] T ?_) (by simp)
  intro l t eq ne
  exact all (l:=U++l) (by rw [cut,eq,List.append_assoc]) ne

end Indexed

theorem period_of_analytic {p f : Nat} (C : Context K) (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (w : Nat) (x : C.Z) (F : Series K)
    (emb : x.val=embed C.one C.domain F) (line : Jets.PeriodLine C.A.elems.length w F) :
    C.PeriodPower w x := by
  rcases line with rfl|⟨dv,m⟩
  · exact Or.inl (Subtype.ext emb)
  let k := w/(C.A.elems.length-1)
  let G := li (K:=K) C.A.elems.length [C.A.elems.length-1]
  have ep (n : Nat) : (FieldMoments.powK C.generator n).val=embed C.one C.domain (seriesPow G n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change times C.domain C.generator.val (FieldMoments.powK C.generator n).val=_
      rw [show C.generator.val=embed C.one C.domain G from generator_li C hp size,ih,mul_embed]
      rfl
  obtain ⟨r,hr,eq⟩ := rational_multiple_to_ambient C.one C.domain F (seriesPow G k) m
  exact Or.inr ⟨dv,⟨r,rational_in_algebra C.A hr⟩,hr,Subtype.ext (emb.trans (eq.trans
    (congrArg (times C.domain r) (ep k).symm)))⟩

theorem carlitz_eulerian_iff {p f : Nat} (C : Context K) (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h) (gen : Indexed.GeneratorLaw (C:=C) (C.carlitz.descended h spans))
    {w : Word} (pw : Positive w) : Geometric.Eulerian K C.A.elems.length w ↔
    C.Primitive (C.carlitz.descended h spans) (C.carlitz.val w) := by
  constructor
  · intro he
    exact C.carlitz.period_primitive h spans rel gen
      (C.period_of_analytic hp size _ _ _ (C.carlitz.word_embedding pw) (Or.inr he))
  · intro prim
    have line := C.analytic_period hp size _ _ _ (C.carlitz.word_embedding pw)
      (C.carlitz.primitive_period h spans rel gen _ (C.carlitz.val_weight w) prim)
    rcases line with zero|he
    · exact False.elim (C.carlitz.val_nz w (Subtype.ext ((C.carlitz.word_embedding pw).trans
        (congrArg (embed C.one C.domain) zero))))
    · exact he

section
variable {p f : Nat} (C : Context K) (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h) (gen : Indexed.GeneratorLaw (C:=C) (C.carlitz.descended h spans))
include hp size h spans rel gen

theorem carlitz_eulerian_suffix {w u t : Word} (pw : Positive w) (eq : w=u++t)
    (ew : Geometric.Eulerian K C.A.elems.length w) : Geometric.Eulerian K C.A.elems.length t := by
  have pt : Positive t := fun a ha => pw a (eq ▸ List.mem_append_right _ ha)
  exact (C.carlitz_eulerian_iff hp size h spans rel gen pt).2 (C.carlitz.primitive_suffix
    h spans rel pw eq ((C.carlitz_eulerian_iff hp size h spans rel gen pw).1 ew))

theorem carlitz_eulerian_suffixes {w : Word} (pw : Positive w)
    (ew : Geometric.Eulerian K C.A.elems.length w) : Jets.EulerianSuffixes K C.A.elems.length w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    exact ⟨ew,ih (fun z hz => pw z (List.mem_cons_of_mem _ hz))
      (C.carlitz_eulerian_suffix hp size h spans rel gen pw (u:=[a]) rfl ew)⟩

theorem carlitz_local_coinvariant {a : Nat} {E : Word} (pw : Positive (a::E))
    (es : E≠[] → Geometric.Eulerian K C.A.elems.length E) (hid : C.carlitz.hidden (a::E)) :
    Geometric.Eulerian K C.A.elems.length (a::E) := by
  let V := C.carlitz
  let act := fun w => CoactionSupport.deconcat (V.grading h).tensor [] w
  apply local_coinvariant_of_coaction (V.grading h) act (fun _ _ => rfl) _ pw es hid
  intro w _ pos
  exact (C.carlitz_eulerian_iff hp size h spans rel gen pos).trans
    (C.carlitz.word_primitive_iff h spans rel _ pos)

theorem carlitz_hidden_suffix_of_euler {w u t : Word} (pw : Positive w) (eq : w=u++t) (ne : t≠[])
    (ew : Geometric.Eulerian K C.A.elems.length w) : C.carlitz.hidden t :=
  hidden_suffix_of_primitive (C.carlitz.grading h) pw eq ne ((C.carlitz.word_primitive_iff h spans rel _ pw).1
    ((C.carlitz_eulerian_iff hp size h spans rel gen pw).1 ew))

/-- The full strict weight estimate for every classified suffix follows from
the first analytic chart and the concrete coinvariant criterion. -/
theorem carlitz_family_weight {a i n : Nat} {E : Word} (ha : 0<a)
    (ew : Geometric.Eulerian K C.A.elems.length (a::E)) (shape : Family p C.A.elems.length i n E) :
    (a::E).sum≤C.A.elems.length^(n+1)*p^i := by
  let q := C.A.elems.length
  have pp : 0<p := Nat.lt_trans (by decide) hp.1
  have tail := family_tail pp C.large shape
  have unroll {s : Nat} {x : Word} (ht : Tail q s x) : (∃ z, x=s::z) ∧ Positive x := by
    induction ht with
    | single s hs => exact ⟨⟨[],rfl⟩,by simpa [Positive] using hs⟩
    | duplicate s hs _ => exact ⟨⟨_,rfl⟩,by simpa [Positive] using hs⟩
    | step ht ih =>
      obtain ⟨z,xx⟩ := ih.1
      refine ⟨⟨_,rfl⟩,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact Nat.mul_pos (Nat.lt_trans (by decide) C.large) (ih.2 _ (xx ▸ List.mem_cons_self ..))
      · exact ih.2 _ mem
  obtain ⟨⟨v,ve⟩,pe⟩ := unroll tail
  have val : q^n*((q-1)*p^i)=(q-1)*p^(f*n+i) := by
    rw [Nat.pow_add,Nat.pow_mul,←size]; dsimp only [q]; ac_rfl
  rw [val] at ve
  have ee : E=v.reverse++[(q-1)*p^(f*n+i)] := by simpa using congrArg List.reverse ve
  have posE : Positive E := fun x mem => pe x (List.mem_reverse.mpr mem)
  have pos : Positive (a::E) := fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ ha) (posE x)
  have allE := C.carlitz_eulerian_suffixes hp size h spans rel gen pos ew
  rw [ee] at allE posE ⊢
  have ub := Jets.strict_weight_bound C.A hp C.large size C.one C.domain ha v.reverse
    (fun x hx => posE x (List.mem_append_left _ hx)) allE
  have rhs : C.A.elems.length*p^(f*n+i)=C.A.elems.length^(n+1)*p^i := by
    rw [Nat.pow_add,Nat.pow_mul,←size,Nat.pow_succ]; ac_rfl
  exact rhs ▸ ub

end
end MZV.ValueAlgebra.Context
