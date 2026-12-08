import ThakurBinaryLongFull
import ThakurBinarySingletonDoubleComparison
import ThakurBinaryDiagonalEuler
namespace MZV.ValueAlgebra.Context
open Thakur Carlitz CutoffRing Joint WordCuts ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K)

/-- A nonpositive excess in unequal depths forces the short head to equal
the full half-step deficit and the total weight to equal the common terminal order. -/
theorem binary_nonpositive_edge (size:C.A.elems.length=2) {P I J:Word} {a b i r g j s d:Nat}
    {fill gain:Bool} (short:MeasuredTail I i r g fill) (long:MeasuredTail J j s d gain)
    (depth:I.length<J.length) (term:lastOrder I=lastOrder J) (col:FamilyCollision C P I J a b)
    (below:a+1+I.sum≤lastOrder I) : a+1=g ∧ 2*g=2^i ∧ a+1+I.sum=lastOrder I:=by
  let B:=2^i;let V:=2^(r+1)*B
  have tt: lastOrder I=V:=short.terminal
  have order:2^(s+1)*2^j=V:=long.terminal.symm.trans (term.symm.trans tt)
  have si:I.sum+g=V:=short.mass
  have li:=short.length;have lj:=long.length;have rs:r+1≤s:=by omega
  have ap:a+1≤g:=by omega
  have bd:=short.small;have dpos:=C.binary_long_deficit_pos size short long depth term col
  have ix:0<i:=by apply Nat.pos_of_ne_zero;intro hh;rw [hh] at bd;change 2*g≤1 at bd;omega
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ix)
  let H:=2^k
  have B2:B=2*H:=Nat.pow_succ' ..
  have vv:2^(r+2)*H=V:=by dsimp only [V];rw [B2,Nat.pow_succ' (m:=2) (n:=r+1)];ac_rfl
  have cap:g≤H:=by change 2*g≤B at bd;omega
  have tag:fill=false:=by cases fill with | false=>rfl | true=>have h:=short.filled_gap rfl;omega
  have tg:gain=false:=by cases gain with | false=>rfl | true=>have h:=long.filled_gap rfl;omega
  have st:=short.valuation;rw [tag] at st;change stairs I=r*V+B at st
  have lv:=long.valuation;rw [tg,order] at lv;change stairs J=s*V+2^j at lv
  have tail:(r+1)*V+H≤stairs J:=by
    by_cases adj:s=r+1
    · rw [adj,show 2^(r+1+1)=2^(r+2) from rfl,←vv] at order
      have same:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide:0<2)) order
      rw [lv,adj,same];exact Nat.le_refl _
    · have grow:=Nat.mul_le_mul_right V (show r+1+1≤s by omega)
      have hv:H≤V:=vv ▸ Nat.le_mul_of_pos_left H (Nat.pow_pos (by decide:0<2))
      rw [Nat.succ_mul] at grow;rw [lv];exact Nat.le_trans (by omega : (r+1)*V+H≤s*V) (Nat.le_add_right ..)
  have impossible:a+1<H→False:=by
    intro small
    have upper:=cost_bound_below (a:=a+1) (by omega) small (r+2)
    change cost (a+1) (r+2)+H≤2^(r+2)*H at upper;rw [vv] at upper
    have pos:0<cost (b+1) (s+2):=cost_strict (b+1) (show 0<s+2 by omega)
    have le:((a+1)::I).length<((b+1)::J).length:=by simp only [List.length_cons];omega
    have ord:=(binary_bare_order C.A C.one C.domain size le col.link).1
    rw [stairs_cons,stairs_cons,li,lj,st] at ord;rw [Nat.succ_mul] at tail;omega
  have lb:H≤a+1:=Nat.le_of_not_gt impossible
  have aeq:a+1=H:=by omega
  exact ⟨by omega,by change 2*g=B;omega,by omega⟩

/-- The half-gap row of the classified table is necessarily the pure
geometric tail. The exceptional double row has strictly smaller gap. -/
theorem half_gap_shape {I:Word} {i r g:Nat} {fill:Bool} (fam:DyadicFamily I) (tab:MeasuredTail I i r g fill)
    (gp:0<g) (half:2*g=2^i):∃k,g=2^k ∧ I=geometric 2 (2^k) (r+1):=by
  have tt:=tab.terminal;have ma:=tab.mass;have ll:=tab.length
  have gl (b d:Nat):(geometric 2 b d).length=d+1:=by
    induction d generalizing b with
    | zero=>rfl
    | succ d ih=>change (geometric 2 (2*b) d).length+1=d+1+1;rw [ih]
  have last (v B d:Nat): lastOrder (v::geometric 2 B d)=lastOrder (geometric 2 B d):=by cases d <;> rfl
  rcases dyadic_tail_cases fam (by omega) with sat|⟨b,k,u,lt,word⟩|⟨b,k,lt,word⟩
  · have sm:=saturated_mass sat;omega
  · subst I
    have len:(u+1)+1=r+2:=by simpa only [List.length_cons,gl] using ll
    have ur:u=r:=by omega
    subst u
    rw [last,(geometric_stairs k r).2.1] at tt
    have sc:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide:0<2)) tt
    have mass:=(geometric_stairs k r).1
    rw [List.sum_cons,←sc] at ma
    have g₀:2^b≤2^k:=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    have gb:g=2^b:=by omega
    refine ⟨b,gb,?_⟩
    change (2^k-2^b)::geometric 2 (2^k) r=2^b::geometric 2 (2*2^b) r
    rw [show 2*2^b=2^k by omega,show 2^k-2^b=2^b by omega]
  · subst I
    have r0:r=0:=by change 2=r+2 at ll;omega
    subst r
    have hl:2^b<2^k:=Nat.pow_lt_pow_of_lt (by decide) lt
    have lo:2^(k+1)≤3*2^k-2^b:=by rw [Nat.pow_succ];omega
    have hi:3*2^k-2^b<2^(k+1+1):=by have p:0<2^k:=Nat.pow_pos (by decide);have v:=Nat.sub_le (3*2^k) (2^b);rw [Nat.pow_succ,Nat.pow_succ];omega
    have ct:=terminal_binary lo hi
    change Terminal.terminalOrder 2 2 (3*2^k-2^b)=2*2^i at tt
    rw [ct,Nat.pow_succ] at tt
    change 2^k+(3*2^k-2^b+0)+g=2*2^i at ma
    omega

/-- Every unequal-depth binary collision with two proper tails of depth
at least two must have strictly positive excess over the terminal order. -/
theorem binary_unequal_positive_excess (size:C.A.elems.length=2^1) (h:C.Direct) (sp:C.SmallSpan)
    (zr:(C.mzv prime_two size).preserves h) (lr:C.carlitz.preserves h)
    {P I J:Word} {a b:Nat} (fi:DyadicFamily I) (fj:DyadicFamily J)
    (two:2≤I.length) (depth:I.length<J.length) (term:lastOrder I=lastOrder J)
    (col:FamilyCollision C P I J a b) : lastOrder I<a+1+I.sum:=by
  apply Nat.lt_of_not_ge;intro below
  obtain ⟨i,r,g,fill,sh⟩:=binary_tail_table fi two
  obtain ⟨j,s,d,gain,lo⟩:=binary_tail_table fj (by omega)
  obtain ⟨ag,half,_⟩:=C.binary_nonpositive_edge (by simpa using size) sh lo depth term col below
  obtain ⟨k,gk,shape⟩:=half_gap_shape fi sh (by omega) half
  have eu:Weak.Eulerian C.A ((a+1)::I):=by rw [ag,gk,shape];exact filled_diagonal_eulerian C.one C.domain C.A (by simpa using size) k (r+1)
  have posI:Positive ((a+1)::I):=fun t ht=>col.link.2.2.1 t (List.mem_append_right _ ht)
  have posJ:Positive ((b+1)::J):=fun t ht=>col.link.2.2.2.1 t (List.mem_append_right _ ht)
  have ej:=C.binary_eulerian_transfer size h sp zr lr posJ col eu
  have nd:2≤((a+1)::I).length:=by simp only [List.length_cons];omega
  have dl:((a+1)::I).length<((b+1)::J).length:=by simp only [List.length_cons];omega
  have full:lastOrder ((a+1)::I)=lastOrder ((b+1)::J):=by
    cases I with
    | nil=>simp at two
    | cons x I=>cases J with
                | nil=>simp at depth
                | cons y J=>exact term
  exact C.binary_eulerian_depths size h sp zr lr nd dl full posI posJ eu ej col.link

end MZV.ValueAlgebra.Context
