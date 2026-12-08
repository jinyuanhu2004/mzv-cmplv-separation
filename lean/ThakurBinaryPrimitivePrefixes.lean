import ThakurBinaryWeakReplacements
import ThakurBinarySingletonObstruction

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Carlitz Carlitz.Analytic Joint WordCuts
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)

private theorem geometric_double (x d : Nat) : (geometric 2 x d).map (2*·)=geometric 2 (2*x) d := by
  induction d generalizing x with
  | zero=>simp [geometric]
  | succ d ih=>simp only [geometric,List.map_cons,ih (2*x)]

private theorem geometric_wt (B d : Nat) : (geometric 2 B d).sum+B=2*(2^d*B) := by
  simpa only [Nat.reduceSub,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] using geometric_weight (q:=2) (by decide) B d

/-- Every odd nonsingleton weight on the reduced prefix list is one less
than a power of two. -/
theorem ReducedPrefix.odd_weight {P : Word} (fam : ReducedPrefix P) (odd : ¬2∣P.sum) (long : 1<P.length) :
    ∃i,P.sum+1=2^i := by
  cases fam with
  | singleton=>simp at long
  | diagonal b d=>
    have eq:=geometric_wt (2^b) d
    change ¬2∣2^b+(geometric 2 (2^b) d).sum at odd
    exact False.elim (odd ⟨2^d*2^b,by omega⟩)
  | three_five b=>simp at odd;exact False.elim (odd ⟨4*2^b,by omega⟩)
  | exceptional b k lt=>
    have small:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt lt)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at odd ⊢
    cases b with
    | zero=>refine ⟨k+2,?_⟩;rw [Nat.pow_add];simp;omega
    | succ b=>
      rw [Nat.pow_succ' (m:=2) (n:=b)] at odd small
      exact False.elim (odd ⟨2*2^k-2^b,by omega⟩)

/-- If the saturated odd excess has its last possible value three, the
surviving prefix must be a singleton once the dyadic deficit is at least eight. -/
theorem ReducedPrefix.saturated_three {P : Word} {i : Nat} (fam : ReducedPrefix P) (large : 3≤i)
    (wt : P.sum+3=2^i) : P.length=1 := by
  obtain ⟨r,rr⟩:=Nat.exists_eq_add_of_le large
  have cap : 8≤2^i:=Nat.pow_le_pow_right (by decide : 0<2) large
  have multiple : 2^i=8*2^r:=by rw [rr,Nat.pow_add]
  have odd:¬2∣P.sum:=by intro e;obtain ⟨z,eq⟩:=e;omega
  by_cases long : 1<P.length
  · obtain ⟨k,e⟩:=fam.odd_weight odd long
    cases k with
    | zero=>simp at e;omega
    | succ k=>
      cases k with
      | zero=>simp at e;omega
      | succ k=>rw [show 2^(k+1+1)=4*2^k by rw [Nat.pow_succ',Nat.pow_succ'];omega] at e;omega
  have nz : P≠[]:=by intro z;rw [z] at wt;change 0+3=2^i at wt;omega
  have pos:=List.length_pos_iff.mpr nz;omega

include one hd size
/-- Positive even excess forces saturation for a singleton prefix of any
minimal obstruction. The oddness required by the jet comparison follows
from Frobenius descent. -/
theorem Minimal.singleton_even_excess {s a c n b D : Nat} (m : Minimal A [s] a c) (bn : b<n)
    (ah : a+2^b=2^n) (ct : c=2^n+D) (pd : 0<D) (ev : 2∣D) (bound : s+D≤2^b) : s+D=2^b := by
  have ps:=m.obstruction.data.positive s (by simp)
  have two : 2≤D:=Nat.le_of_dvd pd ev
  have pb : 0<b:=by cases b <;> simp_all <;> omega
  obtain ⟨u,eu⟩:=Nat.exists_eq_add_of_le pb
  have he : 2^b=2*2^u:=by rw [eu,Nat.pow_add,Nat.pow_one]
  have nn : 2≤n:=by omega
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le nn
  have nk : n=k+2:=by omega
  have p : 2^n=2*(2*2^k):=by rw [nk,Nat.pow_succ',Nat.pow_succ']
  have odd : ¬2∣s:=by
    rintro ⟨z,ez⟩
    obtain ⟨e,ee⟩:=ev
    apply m.primitive A one hd size
    exact ⟨[z],a/2,c/2,by simp [ez],by omega,by omega⟩
  apply Nat.le_antisymm bound;apply Nat.le_of_not_gt
  intro strict
  exact m.obstruction.no_strict_odd_singleton A one hd size odd (by omega : b≤k+1) (nk ▸ ah) (nk ▸ ct) pd ev strict


/-- With an even excess the normalized terminal entries are even, so a
minimal nonsingleton prefix must have an odd entry. This fixes the common
Frobenius multiplier in both the diagonal and exceptional families. -/
theorem Minimal.even_prefix_cases {P : Word} {a c n b e : Nat} (m : Minimal A P a c) (fam : ReducedPrefix P)
    (long : 1<P.length) (bn : b<n) (ah : a+2^b=2^n) (ct : c=2^n+e)
    (ep : 0<e) (ev : 2∣e) (cap : P.sum+e≤2^b) :
    (∃d,P=1::geometric 2 1 d) ∨ (∃k,0<k ∧ P=[2^k,3*2^k-1]) ∨ P=[3,5] := by
  have pe:=m.obstruction.prefix_weight
  have bp : 0<b:=by cases b <;> simp_all <;> omega
  obtain ⟨u,eu⟩:=Nat.exists_eq_add_of_le bp
  obtain ⟨z,ez⟩:=Nat.exists_eq_add_of_le (show 0<n by omega)
  have h2:2^b=2*2^u:=by rw [eu,Nat.pow_add,Nat.pow_one]
  have n2:2^n=2*2^z:=by rw [ez,Nat.pow_add,Nat.pow_one]
  obtain ⟨j,ej⟩:=ev
  have primitive (Q : Word) (eq : P=Q.map (2*·)) : False :=
    m.primitive A one hd size ⟨Q,a/2,c/2,eq,by omega,by omega⟩
  cases fam with
  | singleton=>simp at long
  | diagonal i d=>
    cases i with
    | zero=>exact Or.inl ⟨d,rfl⟩
    | succ i=>
      apply False.elim (primitive ((2^i)::geometric 2 (2^i) d) _)
      simp only [List.map_cons,geometric_double,Nat.pow_succ']
  | three_five i=>
    cases i with
    | zero=>exact Or.inr (Or.inr rfl)
    | succ i=>
      apply False.elim (primitive [3*2^i,5*2^i] _)
      simp only [Nat.pow_succ',List.map_cons,List.map_nil]
      simp only [List.cons.injEq,and_true];constructor <;> omega
  | exceptional i k ik=>
    cases i with
    | zero=>exact Or.inr (Or.inl ⟨k,ik,rfl⟩)
    | succ i=>
      cases k with
      | zero=>omega
      | succ k=>
        apply False.elim (primitive [2^k,3*2^k-2^i] _)
        simp only [Nat.pow_succ',List.map_cons,List.map_nil,Nat.mul_sub]
        congr 2 <;> omega

end MZV.ThakurVisibility.BinaryShape
