import ThakurBinaryFiveDiscrepancy
import ThakurBinaryPositiveTailJets

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra WordCuts OrdinaryGauge
open ThakurVisibility.BinaryShape ThakurGauss ThakurGauss.BinaryFive
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "R" => Coefficient C.one C.domain
local instance : CutoffRing R := ambientRing C.one C.domain

private theorem level_half {W:Word} {J:Nat} (fam:DyadicFamily W) (deep:2≤W.length) (endp:lastOrder W=8*J) :
    4*J≤level W:=by
  obtain ⟨k,r,g,fill,t⟩:=binary_tail_table fam deep
  have m:=t.terminal;have f:=t.first
  have z:2≤2^(r+1):=by rw [Nat.pow_succ'];have:=Nat.pow_pos (by decide:0<2) (n:=r);omega
  have b:=Nat.mul_le_mul_right (2^k) z
  cases fill <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at f <;> omega

private theorem double_stairs {T:Word} {J:Nat} (fam:DyadicFamily T) (len:T.length=2)
    (endp:lastOrder T=8*J) (small:T.sum<lastOrder T):stairs T=4*J:=by
  obtain ⟨k,r,g,fill,t⟩:=binary_tail_table fam (by omega)
  have l:=t.length;have m:=t.terminal;have v:=t.valuation;have w:=t.mass
  have rr:r=0:=by omega
  subst r
  have no:fill=false:=by cases fill with
                          | false=>rfl
                          | true=>have:=t.filled_gap rfl;omega
  rw [no] at v
  change lastOrder T=2*2^k at m
  change stairs T=0*(2*2^k)+2^k at v
  omega

include h sp zr lr
/-- The two saturated families ending in 5·2^i cannot collide with a
positive-deficit family of the same depth, after any common prefix. -/
theorem binary_five_same_depth {P I T:Word} {a b i:Nat}
    (form:I=[3*2^i,5*2^i] ∨ I=[2^i,2*2^i,5*2^i]) (len:I.length=T.length)
    (posT:PositiveFamily T) (pi:Positive I) (pt:Positive T)
    (ei:Weak.Eulerian C.A I) (et:Weak.Eulerian C.A T)
    (term:lastOrder I=lastOrder T) (col:FamilyCollision C P I T a b):False:=by
  let J:=2^i
  have jp:0<J:=Nat.pow_pos (by decide)
  have lenI:I.length=2 ∨ I.length=3:=by rcases form with rfl|rfl <;> simp
  have mass:I.sum=8*J:=by rcases form with rfl|rfl <;> simp only [List.sum_cons,List.sum_nil,Nat.add_zero] <;> dsimp only [J] <;> omega
  have endI:lastOrder I=8*J:=by
    have ed:Terminal.terminalOrder 2 2 (5*2^i)=8*2^i:=by
      rw [terminal_binary (n:=i+2) (by simp only [Nat.pow_succ];omega) (by simp only [Nat.pow_succ];omega)]
      simp only [Nat.pow_succ];omega
    rcases form with rfl|rfl <;> exact ed
  have endT:lastOrder T=8*J:=term.symm.trans endI
  have fi:DyadicFamily I:=by rcases form with rfl|rfl; exact .three_five i;exact .triple i
  have deepT:2≤T.length:=by omega
  have nt:T≠[]:=by intro e;rw [e] at deepT;contradiction
  have ft:=C.mzv_binary_family size h sp zr lr pt nt et
  have li:=level_half fi (by omega) endI
  have lt:=level_half ft (by omega) endT
  obtain ⟨W,fam,map⟩ : ∃W:Word,(W=[3,5] ∨ W=[1,2,5]) ∧ I=W.map (2^i*·):=by
    rcases form with rfl|rfl
    · exact ⟨[3,5],Or.inl rfl,by simp [Nat.mul_comm]⟩
    · exact ⟨[1,2,5],Or.inr rfl,by simp [Nat.mul_comm]⟩
  have all (u V:Word) (cut:I=u++V) (_:V≠[]):Weak.Eulerian C.A V:=
    C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pi cut ei
  obtain ⟨S,rs⟩:=strict_cutoffs C.one C.domain C.A prime_two (f:=1) size C.large I pi all
  have left:=scaled_five_coefficient C.one C.domain C.A size C.large W fam i a S
    (by rwa [←map]) (by rw [←map,←mass];exact rs)
  obtain ⟨B,g,s,pg,gb,terminal,weight,exceptional,Q,rq,right⟩:=binary_positive_tail_jet C.one C.domain C.A size C.large posT
  have right':=right b;rw [endT] at right'
  have agree:=C.binary_tail_jet_agreement size h sp zr lr pi pt
    (by intro e;rw [e] at lenI;simp at lenI)
    nt ei et S Q rs rq (by rw [mass];omega : 8*J<a+1+I.sum) col _ _ left right'
  have headA:=after_step (a+1) 0;change a+1<next (a+1) at headA
  have headB:=after_step (b+1) 0;change b+1<next (b+1) at headB
  have bound:B≤4*J:=by
    have d:2≤2^(T.length-1):=by
      have := Nat.pow_le_pow_right (by decide:0<2) (show 1≤T.length-1 by omega)
      simpa using this
    have :=Nat.mul_le_mul_left B d;omega
  cases s with
  | false=>exact five_vs_canonical C.one jp (by omega) (agree (2*J) (by omega))
  | true=>
    obtain ⟨two,_,_,gap⟩:=exceptional rfl
    have scale:B=4*J:=by rw [two] at terminal;change lastOrder T=B*2 at terminal;omega
    rw [scale,show 4*J/2=2*J by omega] at agree gap
    obtain ⟨u,gu⟩:=positive_mass posT
    have gu':g=2^u:=by omega
    have le:g≤J:=by
      apply Nat.le_of_not_gt;intro bad
      have ij:i<u:=by
        have l:2^i<2^u:=by change J<2^u;omega
        exact (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp l
      have :=Nat.pow_le_pow_right (by decide:0<2) (show i+1≤u by omega)
      rw [Nat.pow_succ'] at this
      change 2*J≤2^u at this;omega
    by_cases small:g<J
    · exact five_vs_small_exceptional C.one jp small (agree (3*J) (by omega))
    · have gj:g=J:=by omega
      rw [gj] at agree
      have shifted:a+1+2^i=b+1:=by have :=col.weight;change a+1+J=b+1;omega
      have stairsT:=double_stairs ft two endT (by omega)
      have stairsI:stairs I=4*J:=by
        rcases form with rfl|rfl
        · have low:=low_exp_eq (a:=3*2^i) (i:=i) (u:=3) (by omega) (by decide) (Nat.mul_comm ..)
          change (0+(3*2^i+2^lowExp (3*2^i)))+0=4*2^i;rw [low];omega
        · change 3=T.length at len;omega
      have ev:=same_depth_stairs C.A C.one C.domain size (I:=(a+1)::I) (J:=(b+1)::T) (by simp only [List.length_cons,len]) col.link
      rw [stairs_cons,stairs_cons,stairsI,stairsT,len,two] at ev
      have eq:=equal_cost_two (Nat.succ_pos a) (Nat.succ_pos b) (Nat.add_right_cancel ev)
      obtain ⟨ha,hb⟩:=equal_heads_above (Nat.succ_pos a) shifted eq
      change 2*J<next (a+1) at ha
      change 2*J<next (b+1) at hb
      exact five_vs_equal_exceptional C.one jp (agree (6*J) (by omega))

end MZV.ValueAlgebra.Context
