import ThakurBinaryBudgetProfiles

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments WordCuts Packets BinaryGrowth
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
include one dom size

/-- The first necessary integer condition from the four-term comparison.
For any nonsaturated singleton, the number of occupied units of h−e
strictly exceeds the number of occupied units of h−p. -/
theorem Obstruction.more_terminal_units {p b c i n e : Nat} (o : Obstruction A [p] b c)
    (less : i<n) (head : b+2^i=2^n) (tail : c=2^n+e) (ep : 0<e) (strict : p+e<2^i)
    (xs ds : List Nat) (xsort : xs.Pairwise (·<·)) (dsort : ds.Pairwise (·<·))
    (xsum : raw 2 xs=2^i-p) (dsum : raw 2 ds=2^i-e)
    (xlo : ∀j∈xs,j<i) (dlo : ∀j∈ds,j<i) : xs.length<ds.length := by
  let h:=2^i;let N:=2^n;let w:=p+b+c;let k:=n-i;let U:=xs.length;let V:=ds.length
  let X:=raw 2 xs;let D:=raw 2 ds
  have pp:=o.data.positive p (by simp)
  have hp:0<h:=Nat.pow_pos (by decide);have np:0<N:=Nat.pow_pos (by decide)
  have hp2:2*h≤N:=by
    have q:=Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤n by omega)
    rw [Nat.pow_succ'] at q;exact q
  change p+e<h at strict;change b+h=N at head;change c=N+e at tail
  change X=h-p at xsum;change D=h-e at dsum
  have xpositive:0<X:=by omega
  have dpositive:0<D:=by omega
  have nx:xs≠[]:=by intro eq;change 0<raw 2 xs at xpositive;rw [eq] at xpositive;exact Nat.not_lt_zero _ xpositive
  have nd:ds≠[]:=by intro eq;change 0<raw 2 ds at dpositive;rw [eq] at dpositive;exact Nat.not_lt_zero _ dpositive
  have up:0<U:=List.length_pos_iff.mpr nx;have vp:0<V:=List.length_pos_iff.mpr nd
  have xb:=rise_bounds xs xsort nx;have db:=rise_bounds ds dsort nd
  change X≤rise xs ∧ rise xs<2*X at xb;change D≤rise ds ∧ rise ds<2*D at db
  have pro:=budget_profiles (p:=p) (e:=e) pp ep less (by omega : p<h) (by omega : e<h) xs ds xsort dsort xsum dsum xlo dlo
  let s:=U+k;let r:=V+(k-1)
  change after p s=N ∧ 2*after (N+e) r=3*N ∧ cost p s+2*h=U*p+rise xs+2*N ∧
    cost (N+e) r+2*h=V*(N+e)+rise ds+k*N at pro
  rw [←tail] at pro
  have kp:0<k:=by dsimp[k];omega
  have n2:2≤n:=by
    by_cases ip:0<i
    · omega
    · have eq:i=0:=by omega
      have id:h=1:=by simp[h,eq]
      omega
  let l:=n-2
  have nl:n=l+2:=by dsimp[l];omega
  have half:N=2*2^(l+1):=by dsimp[N];rw [nl,Nat.pow_succ']
  have tie:=o.singleton_minima_tie A one dom size (k:=l) (i:=i) (e:=e) (by omega)
    (nl ▸ head : b+2^i=2^(l+2)) (nl ▸ tail : c=2^(l+2)+e) ep strict
    (show after c r=3*2^(l+1) by have:=pro.2.1;omega)
    (show after p s=2^(l+2) by rw [pro.1];dsimp[N];rw [nl])
  change adjusted c w r-(w:Int)=adjusted p w s at tie
  have re:r+1=V+k:=by dsimp[r];omega
  have rt:r*w+w=V*w+k*w:=by rw [←Nat.succ_mul,show r.succ=V+k from re,Nat.add_mul]
  have st:s*w=U*w+k*w:=Nat.add_mul .. 
  dsimp only [adjusted] at tie
  have bal:cost c r+U*w=cost p s+V*w:=by omega
  have p1:w+D=p+2*N:=by dsimp[w];omega
  have p2:w+X=c+N:=by dsimp[w];omega
  have m1:U*w+U*D=U*p+(U*N+U*N):=calc
    _=U*(w+D):=(Nat.mul_add ..).symm
    _=U*(p+(N+N)):=congrArg (U*·) (by omega)
    _=_:=by simp only [Nat.mul_add]
  have m2:V*w+V*X=V*c+V*N:=calc
    _=V*(w+X):=(Nat.mul_add ..).symm
    _=V*(c+N):=congrArg (V*·) p2
    _=_:=Nat.mul_add ..
  have sums : 2*(U*N)+k*N+V*X+rise ds=2*N+V*N+U*D+rise xs:=by omega
  change U<V
  by_cases ok:U<V
  · exact ok
  have ge:V≤U:=by omega
  have nle:=Nat.mul_le_mul_right N ge
  have kn:=Nat.le_mul_of_pos_left N kp
  have ex:(U-1)*N+N=U*N:=by rw [←Nat.succ_mul,show (U-1).succ=U by omega]
  have ed:(U-1)*D+D=U*D:=by rw [←Nat.succ_mul,show (U-1).succ=U by omega]
  have small:(U-1)*N+V*X<(U-1)*D+2*X:=by omega
  by_cases two:2≤V
  · have b1:=Nat.mul_le_mul_right X two
    have b2:=Nat.mul_le_mul_left (U-1) (show D≤N by omega)
    omega
  have v1:V=1:=by omega
  by_cases many:2≤U
  · rw [v1,Nat.one_mul] at small
    have dlo:=Nat.mul_le_mul_left (U-1) (show D≤h by omega)
    have nlo:=Nat.mul_le_mul_left (U-1) hp2
    have du:h≤(U-1)*h:=Nat.le_mul_of_pos_left _ (by omega)
    rw [show 2*h=h+h by omega,Nat.mul_add] at nlo
    omega
  have u1:U=1:=by omega
  have eqx:rise xs=X:=rise_one u1
  have eqd:rise ds=D:=rise_one v1
  simp only [v1,u1,eqx,eqd,Nat.one_mul] at sums
  have eq:k*N=1*N:=by omega
  have k1:k=1:=Nat.eq_of_mul_eq_mul_right np eq
  have nrel:n=i+1:=by dsimp[k] at k1;omega
  have g:N=2*h:=by dsimp[N,h];rw [nrel,Nat.pow_succ']
  have bh:b=h:=by omega
  obtain ⟨j,exD⟩:∃j,j<i ∧ D=2^j:=by
    cases ds with
    | nil=>exact False.elim (nd rfl)
    | cons j ds=>cases ds with
      | nil=>refine ⟨j,dlo j (by simp),?_⟩;change 2^j+0=2^j;omega
      | cons a ds=>change (ds.length+1+1)=1 at v1;omega
  have cval:c=3*h-2^j:=by omega
  exact False.elim (o.not_exceptional A one dom size exD.1 bh cval)

end MZV.ThakurVisibility.BinaryShape
