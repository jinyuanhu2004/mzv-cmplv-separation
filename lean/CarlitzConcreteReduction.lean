import EulerConcrete

/-! The unrestricted Carlitz separation theorem from stated inputs on the
actual values and three explicit higher-node or weak-prefix inequalities. -/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor Carlitz Carlitz.Analytic Geometric
variable {K : Type u} [CutoffRing K]

structure GaugeEstimates (C : Context K) (p : Nat) : Prop where
  strict {i n a : Nat} {E : Word} : 0<a → Eulerian K C.A.elems.length (a::E) →
    Family p C.A.elems.length i n E → ∃ j, C.A.elems.length-1∣a ∧ p^j∣a ∧
      (C.A.elems.length-1)*(C.A.elems.length^n*p^i)+1≤C.A.elems.length^(E.length+1)*p^j
  singleton {P : Word} {a : Nat} : Positive P → 0<P.sum → 0<a → ¬Eulerian K C.A.elems.length [a] →
    ShortestPrefix C.carlitz.hidden P [a] → ∃ j, C.A.elems.length-1∣a ∧ p^j∣a ∧ ¬p^(j+1)∣a ∧
      P.sum+a≤C.A.elems.length*p^j
  extension {P E : Word} {a i n : Nat} : Positive P → 0<P.sum → 0<a →
    ¬Eulerian K C.A.elems.length (a::E) → Eulerian K C.A.elems.length E →
    Family p C.A.elems.length i n E → ShortestPrefix C.carlitz.hidden P (a::E) →
    ∃ j, C.A.elems.length-1∣a ∧ p^j∣a ∧ P.sum+a+E.sum≤C.A.elems.length^(n+1)*p^i ∧
      (C.A.elems.length-1)*(C.A.elems.length^n*p^i)+1≤C.A.elems.length^(E.length+1)*p^j

theorem carlitz_separation_from_estimates (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h) (gen : Indexed.GeneratorLaw (C:=C) (C.carlitz.descended h spans))
    (family : ∀ {i n E}, Family p C.A.elems.length i n E → Eulerian K C.A.elems.length E)
    (estimates : GaugeEstimates C p) : Separation (li (K:=K) C.A.elems.length) := by
  have bounds : FamilyDegreeBounds p C.A.elems.length (Eulerian K C.A.elems.length) := {
    suffix := fun {a b xs} pw ew => C.carlitz_eulerian_suffix hp size h spans rel gen pw (u:=[a]) rfl ew
    singleton := Jets.singleton_degree_bound C.A hp C.large size C.one C.domain
    extension := by
      intro i n a E ha he sh
      obtain ⟨j,div,divp,order⟩ := estimates.strict ha he sh
      exact ⟨j,div,divp,C.carlitz_family_weight hp size h spans rel gen ha he sh,order⟩ }
  have gauge : ShortestGaugeBounds p C.A.elems.length (Eulerian K C.A.elems.length) C.carlitz.hidden :=
    ⟨C.carlitz_local_coinvariant hp size h spans rel gen,estimates.singleton,estimates.extension⟩
  have vis := eulerian_of_hidden hp.1 C.large size bounds family gauge
  have tails {w u t : Word} (pw : Positive w) (hw : C.carlitz.hidden w) (eq : w=u++t) (ne : t≠[]) :
      C.carlitz.hidden t := by
    have nw : w≠[] := by intro zz; exact ne (List.append_eq_nil_iff.mp (eq.symm.trans zz)).2
    exact C.carlitz_hidden_suffix_of_euler hp size h spans rel gen pw eq ne (vis w nw pw hw)
  let cuts := C.carlitz.cuts_of_relations h spans rel tails
  exact carlitz_separation_of_period_residuals C.A hp C.large size C.one C.domain cuts bounds
    (fun w nw pw hw => vis w nw pw hw.2) (C.carlitz_residual_period hp size h spans rel gen tails)

theorem carlitz_separation_from_estimates_of_two_lt (C : Context K) {p f : Nat}
    (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f) (hq : 2<C.A.elems.length)
    (h : C.Direct) (spans : C.carlitz.spans) (rel : C.carlitz.preserves h)
    (gen : Indexed.GeneratorLaw (C:=C) (C.carlitz.descended h spans))
    (estimates : GaugeEstimates C p) : Separation (li (K:=K) C.A.elems.length) :=
  C.carlitz_separation_from_estimates hp size h spans rel gen
    (fun sh => family_euler_of_two_lt C.A hp hq size C.one C.domain sh) estimates

end MZV.ValueAlgebra.Context

