import ThakurBinaryFilledCoefficients
namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CarlitzCanonical WordCuts

theorem positive_dyadic {J:Word} (p:PositiveFamily J) : DyadicFamily J := by
  rcases p with ⟨b,k,d,lt,rfl⟩|⟨b,k,lt,rfl⟩
  · exact .canonical b k d lt
  · exact .exceptional b k lt

/-- The first positive chart of every classified tail of length at least
two attains at least the common value V−B. -/
theorem binary_level_floor {I:Word} (fam:DyadicFamily I) (deep:2≤I.length)
    {B V:Nat} (term:lastOrder I=V) (band:V=B*2^(I.length-1)) : V-B≤level I := by
  obtain ⟨i,r,g,fill,tab⟩:=binary_tail_table fam deep
  have a:=tab.terminal;have b:=tab.first
  have len:=tab.length
  rw [len,show r+2-1=r+1 by omega,Nat.mul_comm B] at band
  have same:2^i=B:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide:0<2)) (a.symm.trans (term.trans band))
  rw [←a,term,same] at b
  cases fill <;> simp at b <;> omega

/-- Proportional words with equal terminal order and tail depth have
the same initial scale B. -/
theorem binary_scale_unique {I J:Word} {B C:Nat} (tm:lastOrder I=lastOrder J) (len:I.length=J.length)
    (x:lastOrder I=B*2^(I.length-1)) (y:lastOrder J=C*2^(J.length-1)) : B=C:=by
  rw [x,y,len] at tm
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide:0<2)) tm

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length
local notation "R" => Coefficient C.one C.domain
local instance {T:Type u} [CutoffRing T] (o:(1:T)≠0) (d:DomainLaw T) : CutoffRing (Coefficient o d) := ambientRing o d
include h sp zr lr

/-- The filled and quarter families lose at or before V−B against every
positive-deficit tail of the same length. -/
theorem binary_filled_positive {P I J:Word} {a b:Nat}
    (pi:Positive I) (pj:Positive J) (ni:I≠[]) (nj:J≠[]) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (fam:DyadicFamily I) (op:PositiveFamily J) (sat:I.sum=lastOrder I) (tm:lastOrder I=lastOrder J)
    (len:I.length=J.length) (col:FamilyCollision C P I J a b) (i k r:Nat) (small:k≤1)
    (shape:let g:=2^i;let B:=2^k*g;I=g::word 2 (2*B) g r) : False := by
  let g:=2^i;let B:=2^k*g;let V:=2*B*2^r
  have pg:0<g:=Nat.pow_pos (by decide)
  have pb:0<B:=Nat.mul_pos (Nat.pow_pos (by decide)) pg
  have gb:g≤B:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<2))
  have wide:2*B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide:0<2))
  have wt:I.sum=V:=by
    rw [shape,List.sum_cons,canonical_word_sum (by decide:0<2) (show g≤2*B by omega)]
    change g+(V-g)=V;omega
  have dep:I.length=r+2:=by rw [shape,List.length_cons,word_length]
  have ti:lastOrder I=V:=sat.symm.trans wt
  have band:lastOrder I=B*2^(I.length-1):=by
    rw [ti,dep,show r+2-1=r+1 by omega,Nat.pow_succ'];dsimp only [V];ac_rfl
  obtain ⟨B',g',s,pg',gb',bandJ,_,cond,Q,rq,jet⟩:=binary_positive_tail_jet C.one C.domain C.A size C.large op
  have same:B=B':=binary_scale_unique tm len band bandJ
  subst B'
  have all (U T:Word) (z:I=U++T) (_:T≠[]):Weak.Eulerian C.A T:=
    C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pi z ei
  obtain ⟨S,rs⟩:=strict_cutoffs C.one C.domain C.A prime_two (f:=1) size C.large I pi all
  have clear:=filled_head_coefficient C.one C.domain C.A size C.large ⟨i,rfl⟩ k small r a S
    (show Represents C.one C.domain C.large V (fun n=>cutoff (powerSum C.A) n (g::word 2 (2*B) g r)) S from by rw [←shape,←wt];exact rs)
  have emb:=filled_coefficient_embedding C.one C.domain C.A size (B:=B) (V:=V) (by omega) _ clear
  have tj:lastOrder J=V:=tm.symm.trans ti
  have right:=jet b;rw [tj] at right
  have agr:=C.binary_tail_jet_agreement size h sp zr lr pi pj ni nj ei ej S Q rs rq (by omega:V<a+1+I.sum) col
    (filledCoefficient V B) _ emb right
  have deep:2≤I.length:=by omega
  have li:=binary_level_floor fam deep ti (ti ▸ band)
  have lj:=binary_level_floor (positive_dyadic op) (by omega) tj (tj ▸ bandJ)
  have an:0<next (a+1):=Nat.lt_of_lt_of_le (by omega:0<a+1) (Nat.le_add_right ..)
  have bn:0<next (b+1):=Nat.lt_of_lt_of_le (by omega:0<b+1) (Nat.le_add_right ..)
  exact filled_jet_distinct C.one pb wide gb' s (fun e=>(cond e).2)
    (fun n hn=>agr n (by omega))

/-- All equal-depth classified comparisons reduce to the two isolated
families on the zero-deficit side. -/
theorem binary_equal_depth_except_isolated {P I J:Word} {a b:Nat} (lt:a<b)
    (pi:Positive I) (pj:Positive J) (ni:I≠[]) (nj:J≠[]) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (fam:DyadicFamily I) (op:PositiveFamily J) (deep:2≤I.length) (tm:lastOrder I=lastOrder J)
    (len:I.length=J.length) (col:FamilyCollision C P I J a b)
    (isolated:∀i,I=[3*2^i,5*2^i] ∨ I=[2^i,2*2^i,5*2^i] → False) : False := by
  by_cases p:PositiveFamily I
  · exact C.binary_positive_same_depth size lt p op len col
  have sat:I.sum=lastOrder I:=by
    rcases dyadic_tail_cases fam deep with s|s
    · exact saturated_mass s
    · exact False.elim (p s)
  have run:=C.binary_filled_positive size h sp zr lr pi pj ni nj ei ej fam op sat tm len col
  cases fam with
  | singleton a=>simp at deep
  | canonical b k d low=>exact p (Or.inl ⟨b,k,d,low,rfl⟩)
  | exceptional b k low=>exact p (Or.inr ⟨b,k,low,rfl⟩)
  | filled k d=>
    apply run k 0 d (by decide)
    simp only [Nat.pow_zero,Nat.one_mul]
    rw [geometric_suffix,word,suffix]
  | quarter k d=>
    apply run k 1 (d+1) (by decide)
    simp only [Nat.pow_one,word]
    rw [geometric_suffix]
    have eq:2*(2*2^k)=4*2^k:=by omega
    rw [eq,show 4*2^k-2^k=3*2^k by omega]
  | one_three k=>
    apply run k 1 0 (by decide)
    simp only [Nat.pow_one,word,suffix];congr 2;omega
  | three_five k=>exact isolated k (Or.inl rfl)
  | triple k=>exact isolated k (Or.inr rfl)

end MZV.ValueAlgebra.Context
