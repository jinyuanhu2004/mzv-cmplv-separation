import ThakurLargerSecondHead
import ThakurEvenSecondHead

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical ThakurGauss CutoffRing Joint WordCuts FieldMoments
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p)
  (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
  (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr

/-- Joint two-term separation for every field of cardinality greater than
two under the common grading, spanning, and two coaction descent theorems. -/
theorem joint_larger (large:2<C.A.elems.length):
    Separation (zeta C.A) ∧ Separation (li (K:=K) C.A.elems.length):=by
  apply C.joint_larger_of_second_head hp size h sp zr lr large
  intro even;subst p
  exact even_second_head_law C.one C.domain C.A hp size C.large
end MZV.ValueAlgebra.Context
