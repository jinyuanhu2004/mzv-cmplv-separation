import ThakurBinaryQuarticReduction
import ThakurBinaryQuarticFinal
namespace MZV.ValueAlgebra.Context
open Thakur ThakurVisibility.BinaryShape ThakurVisibility.BinaryPole ThakurVisibility.BinaryPrime CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K] (C : Context K)
    (size : C.A.elems.length=2^1) (h:C.Direct) (sp:C.SmallSpan)
    (zr:(C.mzv prime_two size).preserves h) (lr:C.carlitz.preserves h)
include h sp zr lr

/-- In the binary alphabet the values having a hidden right cut are
precisely the Eulerian values. This applies at every weight and depth. -/
theorem mzv_binary_visibility {W:Word} (pos:Positive W) (ne:W≠[]) :
    (C.mzv prime_two size).hidden W ↔ Weak.Eulerian C.A W:=by
  constructor
  · intro hid;apply Classical.byContradiction;intro bad
    obtain ⟨n,large,van⟩:=C.mzv_binary_quartic_obstruction size h sp zr lr pos ne hid bad
    obtain ⟨P,live⟩:=Quartic.large_nonzero C.A C.one C.domain (by simpa using size) large
    exact live (van P)
  · exact C.mzv_hidden_suffix_of_euler prime_two size h sp zr lr pos (u:=[]) rfl ne

theorem mzv_binary_hidden_suffix {W U T:Word} (pos:Positive W) (hid:(C.mzv prime_two size).hidden W)
    (split:W=U++T) (ne:T≠[]) : (C.mzv prime_two size).hidden T:=by
  have wn:W≠[]:=fun z=>ne (List.append_eq_nil_iff.mp (split.symm.trans z)).2
  exact C.mzv_hidden_suffix_of_euler prime_two size h sp zr lr pos split ne
    ((C.mzv_binary_visibility size h sp zr lr pos wn).mp hid)

end MZV.ValueAlgebra.Context
