import ThakurBinarySaturatedWeakTest
import ThakurBinarySmallQuartic
import ThakurBinaryStrictExcluded

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint WordCuts BinaryPole BinaryPrime
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size:A.elems.length=2)
include one hd size in
theorem Obstruction.saturated_test_all {P : Word} {a c n b e : Nat} (o : Obstruction A P a c)
    (bn : b<n) (head : a+2^b=2^n) (tail : c=2^n+e) (ep : 0<e)
    (odd : ¬2∣e) (sat : P.sum+e=2^b) : 7≤n ∧ ∀D : Place K n,quarticTest D.α (2^(n-2))=0:=by
  have pw:=o.prefix_weight
  have pb:0<b:=by cases b <;> simp_all <;> omega
  have half:2*2^b≤2^n:=by have f:=Nat.pow_le_pow_right (by decide:0<2) (show b+1≤n by omega);rwa [Nat.pow_succ'] at f
  have ht:2≤n:=by omega
  have large:3≤n:=by
    by_cases small:n=2
    · have bh:b=1:=by omega
      rw [small,bh] at head;rw [small] at tail;rw [bh] at sat
      have h:a=2:=by omega
      have t:c=5:=by omega
      exact False.elim (o.not_exceptional A one hd size (by decide:0<1) h t)
    · omega
  have b2:2∣2^b:=Nat.pow_dvd_pow 2 pb
  have n2:2∣2^n:=Nat.pow_dvd_pow 2 (by omega : 1≤n)
  have op:¬2∣P.sum:=by omega
  have ba:2∣a:=by omega
  have eight:8≤2^n:=Nat.pow_le_pow_right (by decide:0<2) large
  have cap:e+1<2^n-1:=by omega
  have ps:P.sum<2^n-1:=by omega
  have atAll (D:Place K n):quarticTest D.α (2^(n-2))=0:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
    have ob:Obstruction A P a (2^(k+1)+e):=tail ▸ o
    exact saturated_weak_test one hd A size (by omega) D (by omega) ob odd op ba cap ps bn head sat
  refine ⟨?_,atAll⟩
  by_cases good:7≤n
  · exact good
  · let D:=finite_place A one hd size n ht
    exact False.elim (Certificate.small_nonzero D large (by omega) (atAll D))

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur ThakurVisibility.BinaryShape ThakurVisibility.BinaryPole ThakurVisibility.BinaryPrime CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K] (C : Context K)

/-- Binary visibility now reduces to a single universal polynomial test in degree at least seven. -/
theorem mzv_binary_quartic_obstruction (size:C.A.elems.length=2^1) (h:C.Direct) (sp:C.SmallSpan)
    (zr:(C.mzv prime_two size).preserves h) (lr:C.carlitz.preserves h)
    {W:Word} (pos:Positive W) (ne:W≠[]) (hid:(C.mzv prime_two size).hidden W) (bad:¬Weak.Eulerian C.A W) :
    ∃n,7≤n ∧ ∀D:Place K n,quarticTest D.α (2^(n-2))=0:=by
  obtain ⟨P,a,c,n,b,e,m,_,bn,head,tail,ep,sat,odd⟩:=C.mzv_binary_saturated_obstruction size h sp zr lr pos ne hid bad
  exact ⟨n,m.obstruction.saturated_test_all C.one C.domain C.A (by simpa using size) bn head tail ep odd sat⟩
end MZV.ValueAlgebra.Context
