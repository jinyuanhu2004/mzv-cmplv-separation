import ThakurBinaryAdjacentOrdinary
import ThakurBinaryDeepComparison
import ThakurBinaryVisibilityTheorem

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
include size h sp zr lr

private theorem binary_one_tail {P I J:Word} {a b:Nat} (pi:Positive I) (pj:Positive J)
    (fi:I.length=1) (fj:DyadicFamily J) (deep:2≤J.length) (term:lastOrder I=lastOrder J)
    (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b):False:=by
  cases I with
  | nil=>simp at fi
  | cons c U=>
    have z:U=[]:=List.length_eq_zero_iff.mp (by simp only[List.length_cons] at fi;omega)
    subst U
    have pc:=pi c (by simp)
    by_cases far:3≤J.length
    · exact C.binary_singleton_versus_deep size pc fj far term col
    · exact C.binary_singleton_double_impossible size h sp zr lr pc pj ej fj (by omega) term col

/-- All distinct binary residual depths are separated under an arbitrary common prefix. -/
theorem binary_unequal_depth {P I J:Word} {a b:Nat} (fi:DyadicFamily I) (fj:DyadicFamily J)
    (pi:Positive I) (pj:Positive J) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (ni:I≠[]) (depth:I.length<J.length) (term:lastOrder I=lastOrder J)
    (col:FamilyCollision C P I J a b):False:=by
  have pos:=List.length_pos_iff.mpr ni
  by_cases shallow:I.length=1
  · exact C.binary_one_tail size h sp zr lr pi pj shallow fj (by omega) term ej col
  · exact C.binary_deep_unequal size h sp zr lr fi fj (by omega) depth term pi pj ei ej col

/-- For the binary field only the equal-depth saturated rows remain in this assembly. -/
theorem joint_binary_of_saturated_equal
    (saturated:∀{P I J:Word} {a b:Nat},a<b→DyadicFamily I→SaturatedTerminal I→PositiveFamily J→
      2≤I.length→I.length=J.length→lastOrder I=lastOrder J→Positive I→Positive J→
      Weak.Eulerian C.A I→Weak.Eulerian C.A J→FamilyCollision C P I J a b→False):
    Separation (zeta C.A) ∧ Separation (Carlitz.li (K:=K) C.A.elems.length) := by
  apply C.joint_binary_of_deficit_comparisons size h sp zr lr (fun pw ne=>(C.mzv_binary_visibility size h sp zr lr pw ne).mp)
  intro P I J a b ab pi pj ni nj deep fi forms ei ej term _ col
  have fj:=C.mzv_binary_family size h sp zr lr pj nj ej
  rcases Nat.lt_trichotomy I.length J.length with short|same|long
  · exact C.binary_unequal_depth size h sp zr lr fi fj pi pj ei ej ni short term col
  · have di:2≤I.length:=by omega
    have pos:PositiveFamily J:=forms.resolve_left (by omega)
    rcases dyadic_tail_cases fi di with sat|pf
    · exact saturated ab fi sat pos di same term pi pj ei ej col
    · exact C.binary_positive_same_depth size ab pf pos same col
  · exact C.binary_unequal_depth size h sp zr lr fj fi pj pi ej ei nj long term.symm col.swap

end MZV.ValueAlgebra.Context
