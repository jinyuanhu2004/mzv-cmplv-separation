import ThakurBinaryThreeFiveAssembly
import ThakurBinaryThreeFiveIncrements
import ThakurBinaryEvenPrefix

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CutoffRing Joint WordCuts FieldMoments CarlitzInterpolationAmbient
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local instance : CutoffRing (Coefficient one hd) := ValueAlgebra.ambientRing one hd

include one hd size

theorem three_five_actual : ThreeFive.IncrementIdentities one hd A size := by
  have tt : powK (theta one hd) 2=theta one hd*theta one hd:=by simp only [powK,mul_one]
  constructor <;> intro n
  · simpa only [tt] using (three_five_increments one hd A size n).1
  · simpa only [tt] using (three_five_increments one hd A size n).2

theorem Minimal.no_even_three_five {a c : Nat} (m : Minimal A [3,5] a c) (ea : 2∣a) (ec : 2∣c) : False :=
  ThreeFive.exclude one hd A size (three_five_actual one hd A size) m ea ec

/-- Every reduced minimum obstruction has odd excess, including
when the prefix weight attains the dyadic bound. -/
theorem Minimal.odd_excess {P : Word} {a c n b e : Nat} (m : Minimal A P a c)
    (fam : ReducedPrefix P) (bn : b<n) (ah : a+2^b=2^n) (ct : c=2^n+e)
    (ep : 0<e) (cap : P.sum+e≤2^b) : ¬2∣e := by
  intro ev
  have eq:=m.even_three_five A one hd size fam bn ah ct ep ev cap
  subst P
  have pb : 0<b:=by cases b <;> simp_all <;> omega
  have db : 2∣2^b:=Nat.pow_dvd_pow 2 pb
  have dn : 2∣2^n:=Nat.pow_dvd_pow 2 (by omega : 1≤n)
  exact m.no_even_three_five one hd A size (by omega) (by omega)

end MZV.ThakurVisibility.BinaryShape
