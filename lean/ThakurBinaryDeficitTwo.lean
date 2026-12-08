import ThakurBinaryEvenExcluded

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CutoffRing Joint WordCuts BinaryPlace
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
include one hd size
/-- The first nonconstant coefficient identifies the exact dyadic
valuation of the terminal index plus one in the exceptional family. -/
theorem Obstruction.strict_exceptional_valuation {d a c b k e : Nat} (dp : 0<d)
    (o : Obstruction A [2^d,3*2^d-1] a c) (bn : b≤k+1) (ah : a+2^b=2^(k+2))
    (ct : c=2^(k+2)+e) (ep : 0<e) (cap : 2^d+(3*2^d-1)+e<2^b) : lowExp (c+1)=d := by
  obtain ⟨r,lr,data⟩:=o.strict_exceptional_jet A one hd size dp bn ah ct ep cap
  let T:=2^d
  have gt : 1<T:=by simpa [T] using Nat.pow_lt_pow_of_lt (by decide:1<2) dp
  have nz:=data (T-1) (by change T-1<T;omega)
  rw [if_pos (Or.inr rfl)] at nz
  have odd : ¬2∣c:=by
    intro ev
    obtain ⟨u,eu⟩:=(Nat.pow_dvd_pow 2 dp : 2∣T)
    have z: (normalizedSum one hd A c r).coeff (T-1)=0:=by
      rw [show T-1=2*(u-1)+1 by omega];exact even_normalized_odd_zero A one hd size o.data.terminal ev r _
    exact one (nz.symm.trans z)
  let l:=lowExp (c+1)
  obtain ⟨u,ou,eq⟩:=low_exp (by omega : 0<c+1)
  have pl : 0<l:=by
    by_cases z:l=0
    · change c+1=2^l*u at eq
      rw [z,Nat.pow_zero,Nat.one_mul] at eq;omega
    · omega
  have hl : 1<2^l:=by simpa using Nat.pow_lt_pow_of_lt (by decide : 1<2) pl
  have form : c+1=2^l*(2*(u/2)+1):=by rw [show 2*(u/2)+1=u by omega];exact eq
  let L:=2^l
  have actual (j : Nat) (hj : j<L) : (normalizedSum one hd A c r).coeff j=(if j=0 ∨ j=L-1 then 1 else 0):=by
    obtain ⟨s,rs⟩:=Nat.exists_eq_add_of_le lr
    change (powerSum A r c).coeff (degreeOrder A one hd c r+j)=_
    rw [show r=s+2 by omega];exact Carlitz.BaseChange.binary_odd_jet A one hd size o.data.terminal form hl s j hj
  have eqpow : L=T:=by
    rcases Nat.lt_trichotomy L T with lt|same|lt
    · have z:=data (L-1) (by change L-1<T;omega)
      have y:=actual (L-1) (by change _<2^l;omega)
      rw [if_pos (Or.inr rfl)] at y
      rw [if_neg (by change ¬(L-1=0 ∨ L-1=T-1);change 1<L at hl;omega)] at z
      exact False.elim (one (y.symm.trans z))
    · exact same
    · have y:=actual (T-1) (by omega)
      rw [if_neg (by omega)] at y
      exact False.elim (one (nz.symm.trans y))
  exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_eq eqpow))
    ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_eq eqpow.symm))

omit one hd size [CutoffRing K] in
private theorem odd_long {P : Word} (fam : ReducedPrefix P) (odd : ¬2∣P.sum) (long : 1<P.length) :
    ∃d,0<d ∧ P=[2^d,3*2^d-1] := by
  cases fam with
  | singleton=>simp at long
  | diagonal i d=>
    rw [binary_weight] at odd
    rw [Nat.pow_succ'] at odd
    exact False.elim (odd ⟨_,Nat.mul_assoc ..⟩)
  | three_five i=>simp at odd;exact False.elim (odd ⟨4*2^i,by omega⟩)
  | exceptional i d il=>
    cases i with
    | zero=>exact ⟨d,il,rfl⟩
    | succ i=>
      have small:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt il)
      rw [Nat.pow_succ'] at small
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_succ' (m:=2) (n:=i)] at odd
      exact False.elim (odd ⟨2*2^d-2^i,by omega⟩)

/-- A deficit of two is impossible. Oddness forces either a singleton
or a primitive exceptional double. The singleton saturates, while the
terminal index of the double has the wrong dyadic valuation. -/
theorem Minimal.no_deficit_two {P : Word} {a c n b e : Nat} (m : Minimal A P a c)
    (fam : ReducedPrefix P) (bn : b<n) (ah : a+2^b=2^n) (ct : c=2^n+e)
    (ep : 0<e) (deficit : P.sum+e+2=2^b) : False := by
  have cap : P.sum+e≤2^b:=by omega
  have oe:=m.odd_excess one hd A size fam bn ah ct ep cap
  have pb : 0<b:=by cases b <;> simp_all <;> omega
  have eb : 2∣2^b:=Nat.pow_dvd_pow 2 pb
  have odd : ¬2∣P.sum:=by omega
  by_cases long : 1<P.length
  · obtain ⟨d,dp,rfl⟩:=odd_long fam odd long
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at deficit
    have pd : 0<2^d:=Nat.pow_pos (by decide)
    have h4 : 2^(d+2)=4*2^d:=by rw [Nat.pow_add,Nat.mul_comm]
    have big : d+2<b:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (by rw [h4];omega)
    obtain ⟨k,nk⟩:=Nat.exists_eq_add_of_le (show 2≤n by omega)
    have nn : n=k+2:=by omega
    have val:=m.obstruction.strict_exceptional_valuation A one hd size dp (by omega : b≤k+1)
      (nn ▸ ah) (nn ▸ ct) ep (by omega)
    obtain ⟨u,ou,cp⟩:=low_exp (by omega : 0<c+1)
    rw [val] at cp
    obtain ⟨B,bB⟩:=(Nat.pow_dvd_pow 2 (by omega : d+1≤b))
    obtain ⟨N,nN⟩:=(Nat.pow_dvd_pow 2 (by omega : d+1≤n))
    have eq : 2^d*(u+4)=2^d*(2*N+2*B):=by
      rw [Nat.mul_add,Nat.mul_add,←cp,Nat.mul_comm (2^d) 4]
      rw [Nat.pow_succ,Nat.mul_assoc] at bB nN
      omega
    have ueq:=Nat.eq_of_mul_eq_mul_left pd eq;omega
  · cases P with
    | nil=>exact Nat.not_lt_zero 0 m.obstruction.prefix_weight
    | cons p U=>cases U with
      | nil=>
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at cap deficit
        have eq:=m.singleton_saturated A one hd size bn ah ct ep cap;omega
      | cons=>simp at long
end MZV.ThakurVisibility.BinaryShape
