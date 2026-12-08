import ThakurBinaryPrimitivePrefixes
import ThakurBinaryDoublePrefixObstruction

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
include one hd size

/-- After Frobenius descent and finite-place comparison, a minimum binary
obstruction of positive even excess below saturation has only two possible
prefix forms. The singleton and all nondiagonal positive-deficit doubles
have been eliminated. -/
theorem Minimal.even_strict_prefix {P : Word} {a c n b e : Nat} (m : Minimal A P a c)
    (fam : ReducedPrefix P) (bn : b<n) (ah : a+2^b=2^n) (ct : c=2^n+e)
    (ep : 0<e) (ev : 2∣e) (strict : P.sum+e<2^b) :
    (∃d,P=1::geometric 2 1 d) ∨ P=[3,5] := by
  have pos:=m.obstruction.prefix_weight
  have pb : 0<b:=by cases b <;> simp_all <;> omega
  obtain ⟨z,ez⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
  have nn : n=z+2:=by omega
  by_cases long : 1<P.length
  · rcases m.even_prefix_cases A one hd size fam long bn ah ct ep ev (Nat.le_of_lt strict) with d|⟨k,pk,cut⟩|s
    · exact Or.inl d
    · subst P
      have bad:=m.obstruction.no_strict_exceptional_prefix A one hd size pk (by omega : b≤z+1)
        (nn ▸ ah) (nn ▸ ct) ep ev (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using strict)
      exact False.elim bad
    · exact Or.inr s
  · cases P with
    | nil=>exact False.elim (Nat.not_lt_zero 0 pos)
    | cons x T=>cases T with
      | nil=>
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at strict
        have eq:=m.singleton_even_excess A one hd size bn ah ct ep ev (Nat.le_of_lt strict)
        omega
      | cons=>simp at long
end MZV.ThakurVisibility.BinaryShape
