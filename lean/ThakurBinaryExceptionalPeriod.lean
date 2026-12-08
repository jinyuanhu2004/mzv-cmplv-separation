import ThakurExceptionalValues
import ThakurBinaryMinimalRange

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CutoffRing Joint WordCuts Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
include one hd size

/-- The binary exceptional family with positive deficit is Eulerian, at
all dyadic scales, without a coaction or grading assumption. -/
theorem exceptional_double_eulerian {b k : Nat} (lt : b<k) :
    Weak.Eulerian A [2^k,3*2^k-2^b] := by
  let j:=k-b-1
  let B:=2^(j+1)
  have scale : B*2^b=2^k:=by dsimp only [B];rw [←Nat.pow_add];congr 1;dsimp only [j];omega
  have small : 2^b≤2^k:=Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)
  have pz : 0<2^k:=Nat.pow_pos (by decide)
  have pB : 0<B:=Nat.pow_pos (by decide)
  have num : (2^(j+1+2)-1-(2-1)*2^(j+1))*2^b=3*2^k-2^b:=by
    have e : 2^(j+1+2)=4*B:=by rw [Nat.pow_add];dsimp only [B];simp;omega
    rw [e];change (4*B-1-1*B)*2^b=_
    rw [Nat.one_mul,Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_assoc,scale];omega
  have fam:=LargerFamily.exceptional (p:=2) (q:=2) b j
  simp only [Nat.reduceSub,Nat.one_mul] at fam num
  change LargerFamily 2 2 [B*2^b,(2^(j+1+2)-1-2^(j+1))*2^b] at fam
  rw [scale,num] at fam
  apply ThakurGauss.larger_family_eulerian one hd A prime_two (f:=1) (by simpa using size) (by omega)
  · intro x hx;rcases List.mem_cons.mp hx with h|h
    · exact h ▸ pz
    · rw [List.mem_singleton.mp h];omega
  · simpa only [size] using fam

theorem Obstruction.not_exceptional {P : Word} {a c i k : Nat} (o : Obstruction A P a c)
    (lt : i<k) (ha : a=2^k) (hc : c=3*2^k-2^i) : False := by
  subst a;subst c;exact o.fails (exceptional_double_eulerian A one hd size lt)

end MZV.ThakurVisibility.BinaryShape
