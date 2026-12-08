import WeakPeriods

/-! Unrestricted separation for the actual strict Carlitz series, relative
only to the published grading, rational spanning and coaction descent. -/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts Carlitz Carlitz.Analytic Geometric
variable {K : Type u} [CutoffRing K]
section
variable (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (spans : C.carlitz.spans) (rel : C.carlitz.preserves h)
include hp size h spans rel

theorem carlitz_gauge_estimates : GaugeEstimates C p := by
  let gen := C.carlitz_generator_law hp size h spans rel
  have desc {a b : Nat} {E : Word} (pos : Positive (a::b::E)) (e : Eulerian K C.A.elems.length (a::b::E)) :
      Eulerian K C.A.elems.length (b::E) :=
    C.carlitz_eulerian_suffix hp size h spans rel gen pos (u:=[a]) rfl e
  have bounds := ProductCharts.degree_bounds_of_suffix C.A hp C.large size C.one C.domain desc
  constructor
  · intro i n a E ha e sh
    obtain ⟨j,div,pow,_,root⟩ := bounds.extension ha e sh
    exact ⟨j,div,pow,root⟩
  · intro P a pos _ ha _ short
    have pt : Positive [a] := by simpa [Positive] using ha
    have es : ([]:Word)≠[] → Eulerian K C.A.elems.length [] := fun no => False.elim (no rfl)
    have pref := C.weak_prefix_periods hp size h spans rel pos pt short
    have mix := C.weak_mixed_period hp size h spans rel pos pt short es
    have div := C.weak_divisibilities hp size h spans rel pos pt short es
    exact Weak.singleton_bound C.A hp C.large size C.one C.domain ha pos pref div.1 div.2 mix
  · intro P E a i n pp _ ha _ ee shape short
    have geom (q z d : Nat) (hq : 0<q) (hz : 0<z) : Positive (geometric q z d) := by
      induction d generalizing z with
      | zero => simpa only [geometric,Positive,List.mem_singleton,forall_eq] using hz
      | succ d ih =>
        intro x hx;rcases List.mem_cons.mp hx with rfl|hx
        · exact hz
        · exact ih (q*z) (Nat.mul_pos hq hz) x hx
    have p0 := Nat.lt_trans (by decide : 0<1) hp.1
    have pe : Positive E := by
      cases shape with
      | ordinary =>
        exact geom _ _ _ (Nat.lt_trans (by decide) C.large) (Nat.mul_pos (by have := C.large;omega) (Nat.pow_pos p0))
      | binary _ =>
        intro x hx;rcases List.mem_cons.mp hx with rfl|hx
        · exact Nat.pow_pos p0
        · exact geom _ _ _ (by decide) (Nat.pow_pos p0) x hx
    have pt : Positive (a::E) := fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq ▸ ha) (pe s)
    have pref := C.weak_prefix_periods hp size h spans rel pp pt short
    have mix := C.weak_mixed_period hp size h spans rel pp pt short (fun _ => ee)
    have div := C.weak_divisibilities hp size h spans rel pp pt short (fun _ => ee)
    exact Weak.extension_bound C.A hp C.large size C.one C.domain ha pp pref div.1 div.2 mix desc ee shape

/-- No remaining gauge, chart, Eulerian classification, multiplicativity or
common-prefix comparison hypotheses. -/
theorem carlitz_separation_from_published_inputs : Separation (li (K:=K) C.A.elems.length) :=
  C.carlitz_separation_all_fields hp size h spans rel (C.carlitz_gauge_estimates hp size h spans rel)

theorem carlitz_hidden_iff_eulerian {w : Word} (nw : w≠[]) (pw : Positive w) :
    C.carlitz.hidden w ↔ Eulerian K C.A.elems.length w := by
  let gen := C.carlitz_generator_law hp size h spans rel
  let e := C.carlitz_gauge_estimates hp size h spans rel
  constructor
  · apply eulerian_of_hidden hp.1 C.large size
      (ProductCharts.degree_bounds_of_suffix C.A hp C.large size C.one C.domain
        (fun {a b E} pos ew => C.carlitz_eulerian_suffix hp size h spans rel gen pos (u:=[a]) rfl ew))
      (fun sh => BaseChange.family_euler C.A hp size C.large C.one C.domain sh)
      ⟨C.carlitz_local_coinvariant hp size h spans rel gen,e.singleton,e.extension⟩ _ nw pw
  · exact fun ew => C.carlitz_hidden_suffix_of_euler hp size h spans rel gen pw (u:=[]) rfl nw ew

end
end MZV.ValueAlgebra.Context
