import ThakurBinaryStairTable
import ThakurBinaryPositivePairs

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Joint CutoffRing WordCuts

theorem cost_mono (a:Nat) {i j:Nat} (le:i≤j) : cost a i≤cost a j:=by
  induction le with
  | refl=>exact Nat.le_refl _
  | step _ ih=>rw [cost];omega

theorem cost_strict (a:Nat) {i j:Nat} (lt:i<j) : cost a i<cost a j:=by
  have b:=cost_mono a (show i+1≤j by omega)
  rw [cost] at b;have:=after_step a i;omega

theorem next_le_twice {a:Nat} (pa:0<a) : next a≤2*a:=by
  obtain ⟨u,_,eq⟩:=low_exp pa
  have pu:0<u:=by by_cases e:u=0;rw [e,Nat.mul_zero] at eq;omega;omega
  have h:=Nat.le_mul_of_pos_right (2^lowExp a) pu
  rw [←eq] at h;change a+2^lowExp a≤2*a;omega

theorem cost_double_gt (a n:Nat) (pn:2≤n) : 2*a<cost a n:=by
  have h:=cost_mono a pn
  change 0+after a 1+after a 2≤_ at h
  have na : a<after a 1:=after_step a 0
  have nb : after a 1<after a 2:=after_step a 1
  omega

theorem cost_bound_below {a k:Nat} (pa:0<a) (small:a<2^k) (r:Nat) :
    cost a r+2^k≤2^r*2^k := by
  induction r with
  | zero=>simp [cost]
  | succ r ih=>
    have nx:=next_le_dyadic pa small
    have cap:=after_bound (a:=next a) (by have:=after_step a 0;change a<next a at this;omega) nx r
    change after a (r+1)≤2^(k+r) at cap
    rw [Nat.pow_add,Nat.mul_comm (2^k)] at cap
    rw [cost,Nat.pow_succ' (m:=2),Nat.mul_assoc];omega

/-- Equality after a common prefix compares the two bare staircases
strictly when the prefix and the depth change are both nonempty. -/
theorem binary_bare_order {K:Type u} [CutoffRing K] (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (size:A.elems.length=2) {P I J:Word} (len:I.length<J.length)
    (rel:Linked (zeta A) (P++I) (P++J)) : stairs J≤stairs I ∧ (P=[]→stairs I=stairs J) ∧ (P≠[]→stairs J<stairs I) := by
  have grow:=SheatsExchange.degree_growth A prime_two (f:=1) size (by omega) one hd
  have o:=zeta_order A one hd grow _ rel.1 rel.2.2.1
  have p:=zeta_order A one hd grow _ rel.2.1 rel.2.2.2.1
  rw [stairs_real A one hd size rel.2.2.1] at o
  rw [stairs_real A one hd size rel.2.2.2.1] at p
  have eq:stairs (P++I)=stairs (P++J):=by
    rcases rel.2.2.2.2 with ⟨_,nz,eq⟩|⟨_,nz,eq⟩
    · exact order_eq_of_scaled hd nz o p eq
    · exact (order_eq_of_scaled hd nz p o eq).symm
  by_cases empty:P=[]
  · subst P;exact ⟨Nat.le_of_eq eq.symm,fun _=>eq,fun bad=>False.elim (bad rfl)⟩
  have keep (U:Word) (lo:stairs I≤stairs J) : stairs (U++I)≤stairs (U++J):=by
    induction U with
    | nil=>exact lo
    | cons a U ih=>
      change cost a (U++I).length+stairs (U++I)≤cost a (U++J).length+stairs (U++J)
      exact Nat.add_le_add (cost_mono a (by simp only [List.length_append];omega)) ih
  have strict:stairs J<stairs I:=by
    apply Nat.lt_of_not_ge;intro low
    cases P with
    | nil=>exact empty rfl
    | cons a P=>
      change cost a (P++I).length+stairs (P++I)=cost a (P++J).length+stairs (P++J) at eq
      have inc:=cost_strict a (show (P++I).length<(P++J).length by simp only [List.length_append];omega)
      have lo:=keep P low;omega
  exact ⟨Nat.le_of_lt strict,fun bad=>False.elim (empty bad),fun _=>strict⟩

theorem singleton_below {c:Nat} (pc:0<c) : lastOrder [c]≤2*c := by
  obtain ⟨i,lo,hi⟩:=highest_unit (p:=2) (by decide) pc
  change Terminal.terminalOrder 2 2 c≤2*c;rw [terminal_binary lo hi];omega

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz CutoffRing Joint WordCuts ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
include size

/-- In a binary collision a singleton tail can only oppose a double.
Three or more entries of the opposing tail already force a strictly
larger minimum-chain valuation, regardless of the prefix. -/
theorem binary_singleton_versus_deep {P J:Word} {a b c:Nat} (pc:0<c) (fam:DyadicFamily J)
    (deep:3≤J.length) (term:lastOrder [c]=lastOrder J) (col:FamilyCollision C P [c] J a b) : False := by
  obtain ⟨i,r,g,fill,tab⟩:=binary_tail_table fam (by omega)
  let V:=2^(r+1)*2^i
  have len:=tab.length
  have pr:0<r:=by omega
  have mass:=tab.mass
  change J.sum+g=V at mass
  have ct:V≤2*c:=Nat.le_trans (Nat.le_of_eq (tab.terminal.symm.trans term.symm)) (singleton_below pc)
  have ts:V≤stairs J:=by
    have lo:=Nat.le_mul_of_pos_left V pr
    have hi:=Nat.le_mul_of_pos_left V (Nat.succ_pos r)
    have o:=tab.valuation
    change stairs J=(if fill then (r+1)*V else r*V+2^i) at o
    cases fill with
    | false=>change stairs J=r*V+2^i at o;rw [o];exact Nat.le_trans lo (Nat.le_add_right ..)
    | true=>change stairs J=(r+1)*V at o;rw [o];exact hi
  have bare:=binary_bare_order C.A C.one C.domain size (I:=[a+1,c]) (J:=(b+1)::J) (by simp;omega) col.link
  have upper:=bare.1
  rw [stairs_cons] at upper
  change cost (b+1) J.length+stairs J≤0+next (a+1)+(0+0) at upper
  have sh:=next_le_twice (by omega:0<a+1)
  have ll:=cost_double_gt (b+1) J.length (by omega)
  have wt:=col.weight
  change a+1+(c+0)=b+1+J.sum at wt
  omega

end MZV.ValueAlgebra.Context
