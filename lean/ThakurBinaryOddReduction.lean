import ThakurBinaryDeficitTwo

namespace MZV.ValueAlgebra.Context
open Thakur ThakurVisibility.BinaryShape CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K] (C : Context K)
/-- A failure of binary visibility must give an odd-excess obstruction.
A singleton must saturate the bound, and no prefix can have deficit two. -/
theorem mzv_binary_odd_obstruction (size : C.A.elems.length=2^1) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
    {W : Word} (pos : Positive W) (ne : W≠[]) (hid : (C.mzv prime_two size).hidden W) (bad : ¬Weak.Eulerian C.A W) :
    ∃P a c n b e,Minimal C.A P a c ∧ ReducedPrefix P ∧ b<n ∧ a+2^b=2^n ∧ c=2^n+e ∧
      0<e ∧ P.sum+e≤2^b ∧ ¬2∣e ∧ P.sum+e+2≠2^b ∧
      (P.length=1 → P.sum+e=2^b) := by
  obtain ⟨P,a,c,n,b,e,m,fam,bn,ah,ct,ep,cap,_⟩:=
    C.mzv_binary_reduced_obstruction size h sp zr lr pos ne hid bad
  have q : C.A.elems.length=2:=by simpa using size
  refine ⟨P,a,c,n,b,e,m,fam,bn,ah,ct,ep,cap,m.odd_excess C.one C.domain C.A q fam bn ah ct ep cap,
    fun eq=>m.no_deficit_two C.A C.one C.domain q fam bn ah ct ep eq,?_⟩
  intro len
  cases P with
  | nil=>simp at len
  | cons p t=>cases t with
    | nil=>simpa using m.singleton_saturated C.A C.one C.domain q bn ah ct ep (by simpa using cap)
    | cons=>simp at len
end MZV.ValueAlgebra.Context

