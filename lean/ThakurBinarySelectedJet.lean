import ThakurBinaryPermutationBoundary
import ThakurBinaryTerminalJet

namespace MZV.BinaryGrowth
open Thakur CutoffRing Joint Packets ThakurVisibility.BinaryShape

/-- At a critical degree, the low coefficients of both adjacent actual
power sums are the normalized full polynomial in the selected missing units. -/
theorem selected_jet {a Q R : Nat} (ap : 0<a) (qr : Q<R) (es : List Nat)
    (sort : es.Pairwise (·<·)) (low : ∀i∈es,i<Q)
    (budget : a+raw 2 es+2^Q=2^R) (j : Nat) (small : 2*j<2^Q) :
    let A:=Thakur.Binary.alphabet;let d:=es.length
    let v:=degreeOrder A (by decide) (by decide : DomainLaw B) a
    (powerSum A d a).coeff (v d+j)=fullJet (unitsOf es) j ∧
    (powerSum A (d+1) a).coeff (v (d+1)+j)=fullJet (unitsOf es) j := by
  let A:=Thakur.Binary.alphabet;let d:=es.length;let pre:=unitsOf es;let v:=degreeOrder A (by decide) (by decide : DomainLaw B) a
  have plen:pre.length=d:=by simp [pre,d,unitsOf]
  let t:=v d+v (d+1)+j+a+2;let M:=R+t
  have large:t<2^M:=Nat.lt_of_le_of_lt (by dsimp[M];omega) (Nat.lt_two_pow_self (n:=M))
  let tail:=interval R t;let E:=es++Q::tail;let W:=unitsOf E
  have ww:W=pre++2^Q::unitsOf tail:=by simp [W,E,pre,unitsOf]
  have sumW:W.sum=2^M-a:=by
    have total:=interval_raw R t;change 2^R+raw 2 tail=2^M at total
    rw [units_sum,raw_join];change raw 2 es+(2^Q+raw 2 tail)=_;omega
  have exps:E.Pairwise (·<·):=List.pairwise_append.mpr ⟨sort,List.pairwise_cons.mpr
    ⟨fun b hb=>Nat.lt_of_lt_of_le qr (interval_mem _ _ hb),interval_sorted _ _⟩,by
      intro i hi z hz;have b:=low i hi
      rcases List.mem_cons.mp hz with eq|h
      · omega
      · have m:=interval_mem _ _ h;change R≤z at m;omega⟩
  have pw:∀i∈W,0<i:=by intro i hi;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hi;exact Nat.pow_pos (by decide)
  have sw:W.Pairwise (·<·):=List.pairwise_map.mpr (exps.imp (fun h=>Nat.pow_lt_pow_of_lt (by decide : 1<2) h))
  have gs:Gaps 0 0 W:=pair_gaps _ _ sw (by simp)
  have endp:lastDigit 0 pre≤2^Q/2:=lastBound _ 0 pre (Nat.zero_le _) (by
    intro x mem;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
    have le:=Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤Q from low i hi)
    rw [Nat.pow_succ] at le;omega)
  have qp:0<2^Q:=Nat.pow_pos (by decide)
  have sep:=Nat.pow_le_pow_right (by decide : 0<2) (show Q+1≤R from qr)
  rw [Nat.pow_succ] at sep
  have gap:Gaps (j+1) (lastDigit 0 pre) (2^Q::unitsOf tail):=⟨by omega,interval_gaps _ _ _ (by omega) _ (by omega)⟩
  have he (s : List B) : seriesPow (denominator s) (2^M-a)=digitProduct s W:=by rw [←sumW];exact digits_of_exponents E s
  have sm:a≤2^M:=by dsimp[t] at large;omega
  have formul (i : Nat) (hv:v i+j<2^M) :
      (powerSum A i a).coeff (v i+j)=(digitSum i W).coeff (cost W (greedy i W.length)+j) := by
    have ord:HasXOrder (powerSum A i a) (v i):=degreeOrder_spec A (by decide) (by decide : DomainLaw B) ap i
    have val:=degree_order_formula sm (by omega : v i<2^M) ord pw sw he
    rw [val,Nat.add_assoc];exact powerSum_jet sm W he _ (cost W (greedy i W.length)+j) (by omega)
  change (powerSum A d a).coeff (v d+j)=fullJet pre j ∧ (powerSum A (d+1) a).coeff (v (d+1)+j)=fullJet pre j
  rw [formul d (by dsimp[t] at large;omega),formul (d+1) (by dsimp[t] at large;omega),ww,←plen]
  have lo:=isolated_digit_jet pre (2^Q) (unitsOf tail) (Nat.lt_succ_self j) (ww ▸ gs) gap
  have both:=stable_digit_jet pre (2^Q) (unitsOf tail) (Nat.lt_succ_self j) (ww ▸ gs) gap
  exact ⟨lo,both.symm.trans lo⟩

end MZV.BinaryGrowth
