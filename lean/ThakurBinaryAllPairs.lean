import ThakurBinaryFilledPairs
import ThakurBinaryFivePairs
import ThakurBinaryFamilyAssembly

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
include size h sp zr lr

/-- No positive-deficit binary tail can collide with any classified tail
of the same depth, after any common prefix and a smaller first head. -/
theorem binary_all_equal_depth {P I J:Word} {a b:Nat} (ab:a<b)
    (fi:DyadicFamily I) (op:PositiveFamily J) (deep:2≤I.length) (len:I.length=J.length)
    (tm:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b) : False := by
  have ni:I≠[]:=List.length_pos_iff.mp (by omega)
  have nj:J≠[]:=List.length_pos_iff.mp (by omega)
  apply C.binary_equal_depth_except_isolated size h sp zr lr ab pi pj ni nj ei ej fi op deep tm len col
  intro i form
  exact C.binary_five_same_depth size h sp zr lr form len op pi pj ei ej tm col

/-- Joint separation of the actual binary zeta and unit Carlitz
polylogarithm evaluations, under the ambient comparison inputs. -/
theorem joint_binary_all_pairs :
    Separation (zeta C.A) ∧ Separation (Carlitz.li (K:=K) C.A.elems.length) := by
  apply C.joint_binary_of_saturated_equal size h sp zr lr
  intro P I J a b ab fi _ op deep len tm pi pj ei ej col
  exact C.binary_all_equal_depth size h sp zr lr ab fi op deep len tm pi pj ei ej col

end MZV.ValueAlgebra.Context
