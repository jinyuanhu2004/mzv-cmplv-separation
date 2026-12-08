import ThakurBinaryMixedWeakReduced
import ThakurBinaryForcingValues
import ThakurBinaryOddReduction

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint WordCuts FieldMoments CarlitzCanonical BinaryPole BinaryPrime
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K) (A:Alphabet K) (size:A.elems.length=2)

include one hd size
/-- A strict odd-excess obstruction forces deficit two before imposing
minimality or any classification on its prefix. -/
theorem Obstruction.strict_odd_deficit_two {P:Word} {a c n b e:Nat} (o:Obstruction A P a c)
    (bn:b<n) (head:a+2^b=2^n) (tail:c=2^n+e) (ep:0<e) (odd:¬2∣e) (strict:P.sum+e<2^b):
    P.sum+e+2=2^b:=by
  let d:=2^b-(P.sum+e+1)
  have gap:P.sum+e+(d+1)=2^b:=by dsimp only [d];omega
  have pw:=o.prefix_weight
  have four:2≤b:=by
    by_cases z:b=0
    · subst b;simp at strict;omega
    by_cases zz:b=1
    · subst b;simp at strict;omega
    omega
  have np:3≤n:=by omega
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let N:=2^(k+1)
  have hcap:2*2^b≤N:=by
    have v:=Nat.pow_le_pow_right (by decide:0<2) (show b+1≤k+1 by omega)
    rwa [Nat.pow_succ' (m:=2) (n:=b)] at v
  have small:2*d<2^(k+1):=by change 2*d<N;omega
  have large:8≤N:=Nat.pow_le_pow_right (by decide:0<2) np
  let hq:1<A.elems.length:=by omega
  have hp:0<2^b:=Nat.pow_pos (by decide)
  have bs:a<N:=by change a<2^(k+1);omega
  have ww:P.sum+a+(N+e)+(d+1)=2*N:=by change a+2^b=N at head;omega
  have wide:N≤P.sum+a+(N+e):=by omega
  have claim:d=1:=by
    apply strict_two A one hd size np small
    intro bad π
    have nonres:¬(N-1)∣P.sum+a+(N+e):=by
      rintro ⟨v,eq⟩
      have lo:2≤v:=by
        cases v with
        | zero=>simp at eq;omega
        | succ v=>cases v with
          | zero=>rw [Nat.mul_one] at eq;omega
          | succ v=>omega
      have hi:v≤2:=by
        by_cases h:v≤2
        · exact h
        · have p:=Nat.mul_le_mul_left (N-1) (show 3≤v by omega);omega
      rw [show v=2 by omega] at eq;omega
    have o':Obstruction A P a (N+e):=tail ▸ o
    obtain ⟨W,U,B,G,S,rep,rU,rB,rG,bS,eq⟩:=mixed_weak_reduced one hd A size hq π (by omega)
      o' odd (by change e+1<N-1;omega) (by change P.sum<N-1;omega) bs nonres wide
    obtain ⟨F,fv,bf,nz,van,root⟩:=regular_forcing one hd A size hq size π (by omega) bn head P pw gap W rep B G U rB rG rU
    have expo:P.sum+a+(N+e)-(N-1)=N-d:=by omega
    change Carlitz.Analytic.Bounded S (P.sum+a+(N+e)-(N-1)) at bS
    change spread 2 S+powK (nodeFactor 1 π.α) (P.sum+a+(N+e)-(N-1))*S=B*(G*U) at eq
    rw [expo] at bS eq
    exact ⟨S,F,bS,bf,nz,van,fun _=>root,eq.trans fv.symm⟩
  omega

/-- Every reduced minimal odd-excess obstruction must saturate its bound. -/
theorem Minimal.odd_saturated {P:Word} {a c n b e:Nat} (m:Minimal A P a c) (fam:ReducedPrefix P)
    (bn:b<n) (head:a+2^b=2^n) (tail:c=2^n+e) (ep:0<e) (odd:¬2∣e) (cap:P.sum+e≤2^b) :
    P.sum+e=2^b:=by
  apply Classical.byContradiction
  intro failure
  have h:P.sum+e<2^b:=by omega
  exact m.no_deficit_two A one hd size fam bn head tail ep (m.obstruction.strict_odd_deficit_two one hd A size bn head tail ep odd h)

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur ThakurVisibility.BinaryShape CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K] (C:Context K)

/-- The strict-bound branches are all excluded for actual binary MZVs. -/
theorem mzv_binary_saturated_obstruction (size:C.A.elems.length=2^1) (h:C.Direct) (sp:C.SmallSpan)
    (zr:(C.mzv prime_two size).preserves h) (lr:C.carlitz.preserves h)
    {W:Word} (pos:Positive W) (ne:W≠[]) (hid:(C.mzv prime_two size).hidden W) (bad:¬Weak.Eulerian C.A W) :
    ∃P a c n b e,Minimal C.A P a c ∧ ReducedPrefix P ∧ b<n ∧ a+2^b=2^n ∧ c=2^n+e ∧
      0<e ∧ P.sum+e=2^b ∧ ¬2∣e:=by
  obtain ⟨P,a,c,n,b,e,m,fam,bn,head,tail,ep,cap,odd,_,_⟩:=C.mzv_binary_odd_obstruction size h sp zr lr pos ne hid bad
  exact ⟨P,a,c,n,b,e,m,fam,bn,head,tail,ep,
    m.odd_saturated C.one C.domain C.A (by simpa using size) fam bn head tail ep odd cap,odd⟩
end MZV.ValueAlgebra.Context
