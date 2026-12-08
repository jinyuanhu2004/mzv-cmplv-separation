import UnconditionalOrders

/-! Consequence of the common coaction in Tsui, Theorem 4.2, equation (33),
with rational coefficient field F_q(θ). The tensor product is over that
field and the second factor is the quotient by ζ_A(q−1). -/
namespace MZV.ValueAlgebra.Context
open WordCuts Thakur Joint CutoffRing BalancedTensor FieldMoments

variable {K : Type u} [CutoffRing K] (C : Context K)

/-- The right hand side of the published formula on an indexed value. -/
noncomputable def Indexed.publishedCuts {e : Evaluation K} (V : C.Indexed e) (w : Word) : C.T :=
  CoactionSupport.deconcat (fun u v => C.tensor (V.val u) (C.π.cast (V.val v))) [] w

/-- The rational linearity and the two generator formulas of the single
map in Tsui's Theorem 4.2. Multiplicativity and coassociativity are not
needed to transport rational relations. -/
structure TsuiCoaction {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f) where
  map : C.Z → C.T
  map_zero : map 0=0
  map_add : ∀ x y, map (x+y)=map x+map y
  map_rational : ∀ r : C.Z, C.rat r → ∀ x,
    map (r*x)=mapLeft C.π.cast (C.leftMul r) (map x)
  mzv_word : ∀ w, Positive w →
    map ((C.mzv hp size).realization.val w)=(C.mzv hp size).publishedCuts C w
  carlitz_word : ∀ w, Positive w →
    map (C.carlitz.realization.val w)=C.carlitz.publishedCuts C w

namespace TsuiCoaction

variable {C} {p f : Nat} {hp : PrimeBase p} {size : C.A.elems.length=p^f}
variable (D : C.TsuiCoaction hp size)

/-- Rational linearity extends a word formula to every finite sum. -/
theorem map_value {e : Evaluation K} (V : C.Indexed e) (h : C.Direct)
    (word : ∀ w, Positive w → D.map (V.realization.val w)=V.publishedCuts C w)
    (a : Indexed.Letters C) : D.map (V.value a)=V.decomp h a := by
  induction a with
  | nil => exact D.map_zero
  | cons pair rest ih =>
    obtain ⟨r,w⟩ := pair
    change D.map (r.val*V.val w.val+V.value rest) =
      mapLeft C.π.cast (C.leftMul r.val) (V.publishedCuts C w.val)+V.decomp h rest
    rw [D.map_add,D.map_rational _ r.property,V.val_positive w.property,word _ w.property,ih]

include D in
/-- Tsui's single map transports both sets of actual rational relations. -/
theorem preserves_both (h : C.Direct) :
    (C.mzv hp size).preserves h ∧ C.carlitz.preserves h := by
  have transport {e : Evaluation K} (V : C.Indexed e)
      (word : ∀ w, Positive w → D.map (V.realization.val w)=V.publishedCuts C w) :
      V.preserves h := by
    intro a b eq
    rw [←D.map_value V h word a,←D.map_value V h word b,eq]
  exact ⟨transport _ D.mzv_word,transport _ D.carlitz_word⟩

end TsuiCoaction
end MZV.ValueAlgebra.Context
