import ThakurBinaryOddTransfer
import ThakurBinaryExceptionalPeriod

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzResidues CutoffRing Joint WordCuts FieldMoments FiniteFieldAverage
open Thakur.FrobeniusDescent CarlitzInterpolationAmbient ValueAlgebra WordConvolution
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
local notation "S" => Series K
local notation "R" => Coefficient one hd
local notation "I" => incl one hd
local instance : CutoffRing R := ambientRing one hd
include one hd size

private theorem neg_same_series (x:S) : -x=x := by
  have both : x+x=0:=by
    apply embed_injective one hd
    change (I).cast (x+x)=(I).cast 0
    rw [ScalarMap.add,ScalarMap.zero];exact BinaryPlace.char_two one hd A size _
  calc
    -x = -x+(x+x) := by rw [both,add_zero]
    _ = x := by rw [←add_assoc,left_neg,zero_add]

private theorem four_prefixes : Thakur.Weak.PrefixPeriods A [4,4] := by
  have sz : A.elems.length=2^1:=by simpa using size
  have e4 : Thakur.Weak.Eulerian A [4]:=EvenSingleton.singleton_eulerian one hd A prime_two sz (by omega) (by decide) (by simp [size])
  have pp : Positive [4,4]:=by simp [Positive]
  have e44 : Thakur.Weak.Eulerian A [4,4]:=by
    apply ThakurGauss.larger_family_eulerian one hd A prime_two sz (by omega) pp
    rw [size];exact LargerFamily.diagonal 2
  let z:=zeta A
  let G:=li (K:=K) 2 [1]
  have p4 : Geometric.RationalMultiple (z [4]) (seriesPow G 4):=by simpa only [size,List.sum_cons,List.sum_nil,Nat.zero_add,Nat.add_zero,Nat.reduceSub,Nat.div_one] using e4.2
  have p44 : Geometric.RationalMultiple (z [4,4]) (seriesPow G 8):=by simpa only [size,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.reduceAdd,Nat.reduceSub,Nat.div_one] using e44.2
  have sq : Geometric.RationalMultiple (z [4]*z [4]) (seriesPow G 8):=by
    rw [show (8:Nat)=4+4 from rfl,Analytic.pow_sum]
    simpa only [powK,mul_one] using multiple_power p4 2
  have inv4 : inverse z [4]=z [4]:=by
    rw [inverse,if_neg (by simp)]
    simp only [before,inv_nil,one_mul,add_zero,neg_same_series A one hd size]
  have inv44 : inverse z [4,4]=z [4,4]+z [4]*z [4]:=by
    rw [inverse,if_neg (by simp)]
    simp only [before,inv_nil,inv4,one_mul,add_zero,neg_same_series A one hd size]
  have lim:=Thakur.Weak.inclusive_limit A [4,4] pp
  have ss : (Analytic.Weak.sign [4,4].length : S)=1:=by
    change -(-(1:S))=1;rw [negneg]
  change Analytic.Weak.Limit _ (Analytic.Weak.sign [4,4].length*inverse z [4,4]) at lim
  rw [ss,one_mul,inv44] at lim
  have full : ∃x,Analytic.Weak.Limit (fun n=>Thakur.Weak.inclusive A n [4,4]) x ∧ Jets.PeriodLine A.elems.length [4,4].sum x:=by
    refine ⟨_,lim,Or.inr ⟨by simp [size],?_⟩⟩
    simpa only [size,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.reduceAdd,Nat.reduceSub,Nat.div_one] using sum_multiples p44 sq
  intro U V eq ne
  cases U with
  | nil=>contradiction
  | cons x U=>
    obtain ⟨h,rest⟩:=List.cons.inj eq;subst x
    cases U with
    | nil=>exact singleton_prefix_periods A (by decide) e4 [4] [] rfl (by decide)
    | cons y U=>
      obtain ⟨h,last⟩:=List.cons.inj rest;subst y
      rw [(List.append_eq_nil_iff.mp last.symm).1];exact full

/-- Replacing the exceptional binary prefix by [4,4] at equal weight
enables Frobenius descent and contradicts minimality. -/
theorem Minimal.no_three_five_of_mixed_four {a c : Nat} (m : Minimal A [3,5] a c)
    (ea : 2∣a) (ec : 2∣c) (h : Thakur.Weak.MixedPeriod A [4,4] a [c]) : False := by
  have d:=m.obstruction.data
  have q : Minimal A [4,4] a c:=⟨⟨⟨by simp [Positive],d.head,d.terminal,four_prefixes A one hd size,d.tail,h⟩,
    m.obstruction.fails,by decide⟩,m.least⟩
  exact q.primitive A one hd size ⟨[2,2],a/2,c/2,rfl,by omega,by omega⟩

end MZV.ThakurVisibility.BinaryShape
