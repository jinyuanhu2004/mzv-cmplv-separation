import ThakurBinaryInduction
import ThakurBinaryDoubleClassification

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K]

theorem binary_family (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    (size : A.elems.length=2) (W : Word) (pos : Positive W) (ne : W≠[])
    (all : ∀U T : Word,W=U++T → T≠[] → Weak.Eulerian A T) : DyadicFamily W := by
  rcases binary_family_or_saturated_pair A one hd size W pos ne all with fam|⟨s,k,hk,eq⟩
  · exact fam
  · have eu:=all [] W rfl ne
    rw [eq] at eu
    have p : 0<2^k-1:=by
      have : 2^1≤2^k:=Nat.pow_le_pow_right (by decide) (by omega);omega
    have pt : Positive [2^k-1,2^k+1]:=by simp [Positive];omega
    have lifted:=(Thakur.FrobeniusDescent.eulerian_frobenius A one hd prime_two
      (f:=1) (by simpa using size) (by omega) [2^k-1,2^k+1] pt s).mp
    exact False.elim (BinaryDouble.odd_obstruction one hd A size k hk (lifted eu))

end MZV.ThakurVisibility.BinaryShape
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (C : Context K) (size : C.A.elems.length=2^1)
    (h : C.Direct) (sp : C.SmallSpan)
variable (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

theorem mzv_binary_family {W : Word} (pos : Positive W) (ne : W≠[])
    (eu : Weak.Eulerian C.A W) : DyadicFamily W :=
  binary_family C.A C.one C.domain size W pos ne
    (fun _ _ cut _=>C.mzv_eulerian_suffix prime_two size h sp zr lr pos cut eu)

end MZV.ValueAlgebra.Context

