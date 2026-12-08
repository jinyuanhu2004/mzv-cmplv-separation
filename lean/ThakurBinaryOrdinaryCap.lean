import ThakurBinaryOriginWord

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length
include size h sp zr lr

/-- For two ordinary binary tails of unequal depths, the positive excess of
the total weight over the rounded last letter is at most the longer tail's scale.
Either deficit may vanish. -/
theorem binary_ordinary_depth_cap {P I J:Word} {a b i r g j s d:Nat}
    (short:MeasuredTail I i r g false) (long:MeasuredTail J j s d false)
    (depth:I.length<J.length) (term:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b) :
    a+1+I.sum≤lastOrder I+2^j := by
  let V:=lastOrder I;let B:=2^i;let H:=2^j;let w:=a+1+I.sum
  by_cases low:w≤V
  · exact Nat.le_trans low (Nat.le_add_right V H)
  let t:=w-V
  have tp:0<t:=Nat.sub_pos_of_lt (by omega)
  have il:=short.length;have jl:=long.length;have rs:r<s:=by omega
  have ni:I≠[]:=List.length_pos_iff.mp (by omega)
  have nj:J≠[]:=List.length_pos_iff.mp (by omega)
  have vi:2^(r+1)*B=V:=short.terminal.symm
  have vj:2^(s+1)*H=V:=long.terminal.symm.trans term.symm
  have exp:r+1+i=s+1+j:=by
    have zz:2^(r+1+i)=2^(s+1+j):=by rw [Nat.pow_add 2 (r+1) i,Nat.pow_add 2 (s+1) j];exact vi.trans vj.symm
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt=>Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide:1<2) gt) zz.symm)) (Nat.le_of_not_gt (fun lt=>Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide:1<2) lt) zz))
  let k:=s-r-1
  have scales:B=H*q₀^(k+1):=by
    change 2^i=2^j*q₀^(k+1);rw [size,←Nat.pow_add];congr 1;dsimp[k];omega
  have wi:I.sum+g=V:=short.mass.trans vi
  have wj:J.sum+d=V:=long.mass.trans vj
  have ai:a+1=t+g:=by dsimp [t,w];omega
  have aj:b+1=t+d:=by have:=col.weight;dsimp[t,w];omega
  have wt:a+1+I.sum=V+t:=by dsimp [t,w];omega
  have allI (L U:Word) (z:I=L++U) (_:U≠[]):Weak.Eulerian C.A U:=C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pi z ei
  have allJ (L U:Word) (z:J=L++U) (_:U≠[]):Weak.Eulerian C.A U:=C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pj z ej
  obtain ⟨S,sr⟩:=strict_cutoffs C.one C.domain C.A prime_two (f:=1) size C.large I pi allI
  obtain ⟨T,tr⟩:=strict_cutoffs C.one C.domain C.A prime_two (f:=1) size C.large J pj allJ
  obtain ⟨x,sx,sm⟩:=binary_word_origin_model C.one C.domain C.A size ni pi allI S sr
  obtain ⟨y,ty,tm⟩:=binary_word_origin_model C.one C.domain C.A size nj pj allJ T tr
  have shiftI:2*g+x=B:=by
    have f:=short.first;change level I+B=2^(r+1)*B at f;rw [vi] at f
    have ht:=short.heights;rw [vi] at ht;omega
  have shiftJ:2*d+y=H:=by
    have f:=long.first;change level J+H=2^(s+1)*H at f;rw [vj] at f
    have ht:=long.heights;rw [vj] at ht;omega
  rw [←term] at tm
  obtain ⟨lam,lz,per⟩:=col.forward
  rw [wt,ai,aj] at per
  have lim:=monomial_tail_cap_of_positive_heads C.one C.domain C.A prime_two (f:=1) size C.large (B:=H) (k:=k) (v:=V) (t:=t)
    ⟨j,rfl⟩ (by omega:0<t+g) (by omega:0<t+d)
    (show q₀*g+(q₀-1)*x=H*q₀^(k+1) by rw [←scales,size];change 2*g+1*x=B;simpa only [Nat.one_mul] using shiftI)
    (show q₀*d+(q₀-1)*y=H by rw [size];change 2*d+1*y=H;simpa only [Nat.one_mul] using shiftJ)
    I J ni nj (by omega) (by omega) lam 1 1 lz C.one C.one S T
    (by rw [show V-g=I.sum by omega];exact sr) (by rw [show V-d=J.sum by omega];exact tr) sm tm per
  change a+1+I.sum≤V+H;omega

/-- Once two ordinary depths differ by at least two, the longer tail's
valuation already exceeds the whole shorter residual. -/
theorem binary_ordinary_far_impossible {P I J:Word} {a b i r g j s d:Nat}
    (short:MeasuredTail I i r g false) (long:MeasuredTail J j s d false)
    (depth:I.length+2≤J.length) (term:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b) : False :=by
  let V:=lastOrder I;let B:=2^i;let H:=2^j
  have il:=short.length;have jl:=long.length;have rs:r+2≤s:=by omega
  have vi:2^(r+1)*B=V:=short.terminal.symm
  have vj:2^(s+1)*H=V:=long.terminal.symm.trans term.symm
  have exp:r+1+i=s+1+j:=by
    have zz:2^(r+1+i)=2^(s+1+j):=by rw [Nat.pow_add 2 (r+1) i,Nat.pow_add 2 (s+1) j];exact vi.trans vj.symm
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt=>Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide:1<2) gt) zz.symm)) (Nat.le_of_not_gt (fun lt=>Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide:1<2) lt) zz))
  have big:4*H≤B:=by
    have w:=Nat.pow_le_pow_right (by decide:0<2) (by omega:j+2≤i)
    rw [Nat.pow_add] at w;change 2^j*4≤B at w;change 4*2^j≤B;omega
  have cap:=C.binary_ordinary_depth_cap size h sp zr lr short long (by omega) term pi pj ei ej col
  have mass:I.sum+g=V:=short.mass.trans vi
  have small:=short.small;have hp:0<H:=Nat.pow_pos (by decide)
  have ab:a+1<B:=by change a+1+I.sum≤V+H at cap;change 2*g≤B at small;omega
  have val:stairs J≤stairs I+cost (a+1) I.length:=by
    have fj:=(binary_bare_order C.A C.one C.domain size (I:=(a+1)::I) (J:=(b+1)::J) (by simp only [List.length_cons];omega) col.link).1
    rw [stairs_cons,stairs_cons] at fj;omega
  rw [il] at val
  have below:=cost_bound_below (k:=i) (a:=a+1) (by omega) ab (r+2)
  have toV:2^(r+2)*2^i=2*V:=by rw [←vi,Nat.pow_succ' (m:=2) (n:=r+1),Nat.mul_assoc]
  rw [toV] at below
  have vs:=short.valuation;change stairs I=r*(2^(r+1)*B)+B at vs;rw [vi] at vs
  have vl:=long.valuation;change stairs J=s*(2^(s+1)*H)+H at vl;rw [vj] at vl
  have mul:=Nat.mul_le_mul_right V rs;rw [Nat.succ_mul,Nat.succ_mul] at mul
  change cost (a+1) (r+2)+B≤2*V at below;omega

end MZV.ValueAlgebra.Context
