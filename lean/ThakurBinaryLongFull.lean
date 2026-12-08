import ThakurBinaryOrbitOffset
namespace MZV.ValueAlgebra.Context
open Thakur Carlitz CutoffRing Joint WordCuts ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K)

private theorem two_width (r:Nat):r+2≤2^(r+1):=by
  induction r with
  | zero=>decide
  | succ r ih=>rw [Nat.pow_succ];omega

/-- A collision between two proper tails of different depths forces a
strictly positive deficit on the longer tail. This includes all exceptional
zero-deficit shapes in the binary classification. -/
theorem binary_long_deficit_pos (size:C.A.elems.length=2) {P I J:Word} {a b i r g j s d:Nat}
    {fill gain:Bool} (short:MeasuredTail I i r g fill) (long:MeasuredTail J j s d gain)
    (depth:I.length<J.length) (term:lastOrder I=lastOrder J)
    (col:FamilyCollision C P I J a b) : 0<d:=by
  apply Nat.pos_of_ne_zero;intro dz;subst d
  let B:=2^i;let V:=2^(r+1)*B
  have order:2^(s+1)*2^j=V:=long.terminal.symm.trans (term.symm.trans short.terminal)
  have si:I.sum+g=V:=short.mass
  have lj:=long.mass;rw [Nat.add_zero,order] at lj
  have wt:=col.weight
  have head:a+1=b+1+g:=by omega
  have gn:0<g:=by have h:=col.unequal;omega
  have tag:fill=false:=by cases fill with | false=>rfl | true=>exact False.elim ((Nat.ne_of_gt gn) (short.filled_gap rfl))
  have ⟨t,pow⟩:∃t,g=2^t:=short.deficit.resolve_left (Nat.ne_of_gt gn)
  have sr:=short.length;have sl:=long.length
  have extra:r+1≤s:=by omega
  have st:=short.valuation;rw [tag] at st;change stairs I=r*V+B at st
  have val:s*V≤stairs J:=by
    have v:=long.valuation;rw [order] at v
    cases gain with
    | false=>change stairs J=s*V+2^j at v;rw [v];exact Nat.le_add_right ..
    | true=>change stairs J=(s+1)*V at v;rw [Nat.succ_mul] at v;omega
  have hwidth:2*((r+2)*g)≤V:=by
    have a:=Nat.mul_le_mul_right (2*g) (two_width r)
    have b:=Nat.mul_le_mul_left (2^(r+1)) short.small
    change 2*((r+2)*g)≤2^(r+1)*B
    rw [show 2*((r+2)*g)=(r+2)*(2*g) by ac_rfl];exact Nat.le_trans a b
  have widthB:2*B≤V:=Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide:0<2) (show 1≤r+1 by omega))
  have gainV:=Nat.mul_le_mul_right V extra;rw [Nat.succ_mul] at gainV
  have shift:=cost_dyadic_offset (x:=b+1) (by omega) t (r+2)
  rw [←pow,←head] at shift
  have add:=cost_mono (b+1) (show r+2+1≤s+2 by omega)
  have inc:0<next (b+1):=by have z:=after_step (b+1) 0;change b+1<next (b+1) at z;omega
  have le:((a+1)::I).length<((b+1)::J).length:=by simp only [List.length_cons];omega
  have lo:=(binary_bare_order C.A C.one C.domain size le col.link).1
  rw [stairs_cons,stairs_cons,sr,sl,st] at lo;omega

end MZV.ValueAlgebra.Context
