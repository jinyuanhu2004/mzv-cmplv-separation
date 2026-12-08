import ThakurBinaryAdjacentCost

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage Joint WordCuts
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
include size h sp zr lr

/-- For positive excess, adjacent ordinary binary tails are separated
after every common prefix, including the empty one. -/
theorem binary_adjacent_above {P I J:Word} {a b i r g j s d:Nat}
    (short:MeasuredTail I i r g false) (long:MeasuredTail J j s d false)
    (depth:J.length=I.length+1) (term:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b)
    (above:lastOrder I<a+1+I.sum) : False:=by
  let V:=lastOrder I;let B:=2^i;let H:=2^j;let t:=a+1+I.sum-V
  have il:=short.length;have jl:=long.length
  have ss:s=r+1:=by omega
  subst s
  have ni:I≠[]:=List.length_pos_iff.mp (by omega)
  have nj:J≠[]:=List.length_pos_iff.mp (by omega)
  have vi:2^(r+1)*B=V:=short.terminal.symm
  have vj:2^(r+2)*H=V:=long.terminal.symm.trans term.symm
  have bh:B=2*H:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide:0<2) (n:=r+1)) (vi.trans (by rw [←vj,Nat.pow_succ 2 (r+1),Nat.mul_assoc]))
  have hp:0<H:=Nat.pow_pos (by decide)
  have wt:=col.weight
  have wi:I.sum+g=V:=short.mass.trans vi
  have wj:J.sum+d=V:=long.mass.trans vj
  have x:a+1=t+g:=by dsimp[t,V];omega
  have y:b+1=t+d:=by dsimp[t,V];omega
  have cap:=C.binary_ordinary_depth_cap size h sp zr lr short long (by omega) term pi pj ei ej col
  have tc:t≤H:=by change a+1+I.sum≤V+H at cap;dsimp[t];omega
  have gs:=short.small;have ds:=long.small;change 2*g≤B at gs;change 2*d≤H at ds
  have vl:=long.valuation;change stairs J=(r+1)*(2^(r+2)*H)+H at vl;rw [vj,Nat.succ_mul] at vl
  have vs:=short.valuation;change stairs I=r*(2^(r+1)*B)+B at vs;rw [vi] at vs
  have bare:=binary_bare_order C.A C.one C.domain size (I:=(a+1)::I) (J:=(b+1)::J) (by simp only[List.length_cons];omega) col.link
  have sx:stairs ((a+1)::I)=cost (a+1) (r+2)+r*V+B:=by rw [stairs_cons,il,vs];omega
  have sy:stairs ((b+1)::J)=cost (b+1) (r+3)+r*V+V+H:=by rw [stairs_cons,jl,vl,show r+1+2=r+3 by omega];omega
  rw [sx,sy] at bare
  apply adjacent_head_obstruction j r t (a+1) (b+1) (by omega) (by omega) tc (by change a+1≤H+t;omega) (by omega)
    (by rw [Nat.pow_succ'];change b+1<2*H;omega)
  · have w:=bare.1;change cost (b+1) (r+3)+2^(r+2)*H≤cost (a+1) (r+2)+H;rw [vj];omega
  · by_cases emp:P=[]
    · left;have z:=bare.2.1 emp;change cost (b+1) (r+3)+2^(r+2)*H=cost (a+1) (r+2)+H;rw [vj];omega
    · right
      have lv:=C.binary_ordinary_rank_one_equal size h sp zr lr emp short long term pi pj ei ej col above
      rw [level_cons ni,level_cons nj] at lv
      have ls:=short.first;change level I+B=2^(r+1)*B at ls;rw [vi] at ls
      have ll:=long.first;change level J+H=2^(r+2)*H at ll;rw [vj] at ll
      change next (a+1)=next (b+1)+H;omega

/-- A collision of two ordinary positive-excess tails of unequal
depth is impossible. -/
theorem binary_ordinary_above {P I J:Word} {a b i r g j s d:Nat}
    (short:MeasuredTail I i r g false) (long:MeasuredTail J j s d false)
    (depth:I.length<J.length) (term:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b)
    (above:lastOrder I<a+1+I.sum) : False:=by
  by_cases far:I.length+2≤J.length
  · exact C.binary_ordinary_far_impossible size h sp zr lr short long far term pi pj ei ej col
  · exact C.binary_adjacent_above size h sp zr lr short long (by omega) term pi pj ei ej col above

end MZV.ValueAlgebra.Context
