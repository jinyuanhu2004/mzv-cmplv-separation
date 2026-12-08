import ThakurLargerVisibility
import ThakurTwoNodeObstruction

namespace MZV.Thakur.FrobeniusDescent
open Carlitz.Analytic FieldMoments FiniteFieldAverage Joint WordCuts
variable {K : Type u} [CutoffRing K]

theorem node_rigidity (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length) :
    NodeRigidity A p := by
  intro P k c N j h L
  dsimp only
  intro data power scale head gap pert wt div
  have result:=ThakurGauss.mixed_double_rigidity one hd A hp size hq P data.positive k c N j h L
    data.terminal data.prefixPeriods data.tail data.mixed power scale head gap pert wt div
  exact ⟨result.1,result.2.1⟩

/-- Necessary classification directly from the actual Eulerian suffixes,
without a grading, coaction or two-node comparison hypothesis. -/
theorem strict_families (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 2<A.elems.length)
    {W : Word} (pos : Positive W) (ne : W≠[])
    (all : ∀U T : Word,W=U++T → T≠[] → Weak.Eulerian A T) : LargerFamily p A.elems.length W := by
  cases f with
  | zero=>simp at size;omega
  | succ f=>exact strict_family A one hd hp size hq (node_rigidity A one hd hp size hq) pos ne all

end MZV.Thakur.FrobeniusDescent

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

/-- Individual visibility for Thakur MZVs over every field with q>2. -/
theorem mzv_larger_visibility (hq : 2<C.A.elems.length) {W : Word} (pos : Positive W) (ne : W≠[]) :
    (C.mzv hp size).hidden W ↔ Weak.Eulerian C.A W := by
  cases f with
  | zero=>simp at size;omega
  | succ f=>
    exact C.mzv_larger_visibility_of_nodes hp size h sp zr lr hq (node_rigidity C.A C.one C.domain hp size hq) pos ne

theorem mzv_larger_family (hq : 2<C.A.elems.length) {W : Word} (pos : Positive W) (ne : W≠[])
    (eu : Weak.Eulerian C.A W) : LargerFamily p C.A.elems.length W := by
  exact strict_families C.A C.one C.domain hp size hq pos ne
    (fun _ _ split _=>C.mzv_eulerian_suffix hp size h sp zr lr pos split eu)

theorem mzv_larger_hidden_suffix (hq : 2<C.A.elems.length) {W U T : Word} (pos : Positive W)
    (hid : (C.mzv hp size).hidden W) (split : W=U++T) (ne : T≠[]) : (C.mzv hp size).hidden T := by
  have wn : W≠[]:=fun z=>ne (List.append_eq_nil_iff.mp (split.symm.trans z)).2
  exact C.mzv_hidden_suffix_of_euler hp size h sp zr lr pos split ne
    ((C.mzv_larger_visibility hp size h sp zr lr hq pos wn).mp hid)

/-- The only residual comparison needed for the larger-field joint theorem
concerns pairs of explicit families. -/
theorem joint_larger_of_family_comparison (hq : 2<C.A.elems.length)
    (compare : ∀ {u : Word} {a b : Nat} {E F : Word},Positive u → 0<a → a<b → Positive E → Positive F →
      (a::E).sum=(b::F).sum → E≠[] → F≠[] → (1<E.length ∨ 1<F.length) →
      LargerFamily p C.A.elems.length E → LargerFamily p C.A.elems.length F →
      ¬Linked (zeta C.A) (u++a::E) (u++b::F)) :
    Separation (zeta C.A) ∧ Separation (Carlitz.li (K:=K) C.A.elems.length) := by
  apply C.joint_from_value_relations hp size h (C.li_spans sp) lr (C.mzv_spans hp size sp) zr
    (C.mzv_larger_hidden_suffix hp size h sp zr lr hq)
  intro u a b E F pu pa ab pe pf wt ne nf deep he hf
  have fam {W : Word} (pw : Positive W) (nz : W≠[]) (hi : (C.mzv hp size).hidden W) :=
    C.mzv_larger_family hp size h sp zr lr hq pw nz ((C.mzv_larger_visibility hp size h sp zr lr hq pw nz).mp hi)
  exact compare pu pa ab pe pf wt ne nf deep (fam pe ne he.2) (fam pf nf hf.2)

end MZV.ValueAlgebra.Context
