import ThakurBinaryOrdinaryCap

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open ThakurGauss ThakurVisibility ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length

private theorem last_pair {W:Word} (deep:2≤W.length):∃L b c,W=L++[b,c]:=by
  obtain ⟨T,c,wt⟩:=Thakur.FrobeniusDescent.snoc_of_nonempty (List.length_pos_iff.mp (by omega:0<W.length))
  have nz:T≠[]:=by intro e;rw [wt,e] at deep;simp at deep
  obtain ⟨L,b,z⟩:=Thakur.FrobeniusDescent.snoc_of_nonempty nz
  exact ⟨L,b,c,by rw [wt,z,List.append_assoc];rfl⟩

private theorem next_le_level (L:Word) (b c:Nat):next b≤level (L++[b,c]):=by
  induction L with
  | nil=>change next b≤next b+0;omega
  | cons a L ih=>change next b≤level (a::(L++[b,c]));rw [level_cons (by simp)];omega

private theorem below_round {b t:Nat} (lt:next b<2^t) : Terminal.terminalOrder 2 2 (next b)≤2^t:=by
  have p:0<next b:=by have h:=after_step b 0;change b<next b at h;omega
  obtain ⟨j,lo,hi⟩:=highest_unit (p:=2) (by decide) p
  have jt:j<t:=by
    apply Nat.lt_of_not_ge;intro e
    have h:=Nat.pow_le_pow_right (by decide:0<2) e;omega
  rw [terminal_binary lo hi,←Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

include size h sp zr lr
/-- Above the common terminal order, a nonempty prefix forces equal initial
levels for two ordinary tails of depth at least two. -/
theorem binary_ordinary_rank_one_equal {P I J:Word} {a b i r g j s d:Nat}
    (np:P≠[]) (short:MeasuredTail I i r g false) (long:MeasuredTail J j s d false)
    (term:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b)
    (above:lastOrder I<a+1+I.sum) : level ((a+1)::I)=level ((b+1)::J) :=by
  have oneSide {I J:Word} {a b i r g:Nat} (table:MeasuredTail I i r g false) (nj:J≠[])
      (pI:Positive I) (pJ:Positive J) (eI:Weak.Eulerian C.A I) (eJ:Weak.Eulerian C.A J)
      (pair:FamilyCollision C P I J a b)
      (large:lastOrder I<a+1+I.sum) (lt:level ((a+1)::I)<level ((b+1)::J)):False:=by
    have len:=table.length
    obtain ⟨L,e,c,p⟩:=last_pair (by omega:2≤I.length)
    have rg:=C.binary_retained_penultimate size h sp zr lr np p pI pJ nj eI eJ lt pair
    have lv:=table.first;change level I+2^i=2^(r+1)*2^i at lv
    have top:=table.terminal
    rw [←Nat.pow_add] at lv top
    have nx:=next_le_level L e c;rw [←p] at nx
    have pwr:=Nat.pow_pos (by decide:0<2) (n:=i)
    have cap:=below_round (by omega:next e<2^(r+1+i))
    omega
  have iL:=short.length;have jL:=long.length
  have ni:I≠[]:=List.length_pos_iff.mp (by omega)
  have nj:J≠[]:=List.length_pos_iff.mp (by omega)
  rcases Nat.lt_trichotomy (level ((a+1)::I)) (level ((b+1)::J)) with lo|e|hi
  · exact False.elim (oneSide short nj pi pj ei ej col above lo)
  · exact e
  · exact False.elim (oneSide long ni pj pi ej ei col.swap (by rw[←term,←col.weight];exact above) hi)

end MZV.ValueAlgebra.Context
