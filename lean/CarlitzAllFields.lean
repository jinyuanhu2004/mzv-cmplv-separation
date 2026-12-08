import CarlitzGeneratorLaw
import CarlitzBaseChange
import CarlitzAnalyticLeading

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts Carlitz Carlitz.Analytic
variable {K : Type u} [CutoffRing K]

/-- Uniform reduction over all finite fields. The three algebraic premises
are direct weight grading, rational spanning, and descent on rational value
relations. The three remaining analytic estimates are listed in GaugeEstimates. -/
theorem carlitz_separation_all_fields (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h) (estimates : GaugeEstimates C p) :
    Separation (li (K:=K) C.A.elems.length) :=
  C.carlitz_separation_via_stuffle hp size h spans rel
    (fun sh => BaseChange.family_euler C.A hp size C.large C.one C.domain sh) estimates

theorem carlitz_eulerian_double (C : Context K) {p f a b : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h) (ha : 0<a) (hb : 0<b) :
    Geometric.Eulerian K C.A.elems.length [a,b] ↔ ∃ i n, Family p C.A.elems.length i n [a,b] := by
  constructor
  · intro e
    have pos : Positive [a,b] := by simpa [Positive] using And.intro ha hb
    have tail := C.carlitz_eulerian_suffix hp size h spans rel (C.carlitz_generator_law hp size h spans rel)
      pos (u:=[a]) (t:=[b]) rfl e
    exact Leading.double_eulerian_family C.A hp C.large size ha hb C.one C.domain e tail
  · rintro ⟨i,n,sh⟩; exact BaseChange.family_euler C.A hp size C.large C.one C.domain sh

end MZV.ValueAlgebra.Context
