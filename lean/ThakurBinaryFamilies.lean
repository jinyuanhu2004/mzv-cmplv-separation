import ThakurBinaryEndpoints
import ThakurHiddenDouble

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing Joint WordCuts

/-- All binary candidate words, including the three exceptional double types.
The terminal powers in the first three constructors are in increasing degree order. -/
inductive DyadicFamily : Word → Prop where
  | singleton (a : Nat) : DyadicFamily [a]
  | canonical (b k d : Nat) (less : b<k) :
      DyadicFamily ((2^k-2^b)::geometric 2 (2^k) d)
  | filled (k d : Nat) : DyadicFamily ((2^k)::geometric 2 (2^k) d)
  | quarter (k d : Nat) : DyadicFamily ((2^k)::(3*2^k)::geometric 2 (4*2^k) d)
  | exceptional (b k : Nat) (less : b<k) : DyadicFamily [2^k,3*2^k-2^b]
  | one_three (k : Nat) : DyadicFamily [2^k,3*2^k]
  | three_five (k : Nat) : DyadicFamily [3*2^k,5*2^k]
  | triple (k : Nat) : DyadicFamily [2^k,2*2^k,5*2^k]

def SaturatedTerminal (T : Word) : Prop :=
  ∃ I c,T=I++[c] ∧ T.sum=Terminal.terminalOrder 2 2 c

theorem geometric_last (N d : Nat) :
    ∃I : Word,geometric 2 N d=I++[2^d*N] ∧ I.length=d := by
  induction d generalizing N with
  | zero=>exact ⟨[],by simp [geometric],rfl⟩
  | succ d ih=>
    obtain ⟨I,eq,len⟩:=ih (2*N)
    exact ⟨N::I,by simp only [geometric,eq,Nat.pow_succ,Nat.mul_assoc,List.cons_append],by simp [len]⟩

private theorem geometric_sum (N d : Nat) : (geometric 2 N d).sum+N=2*(2^d*N) := by
  simpa only [Nat.reduceSub,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] using geometric_weight (q:=2) (by decide) N d

private theorem dyadic_order (i : Nat) : Terminal.terminalOrder 2 2 (2^i)=2*(2^i) := by
  apply terminal_binary (Nat.le_refl _)
  rw [Nat.pow_succ];have :=Nat.pow_pos (by decide : 0<2) (n:=i);omega

private theorem full_geometric {A N : Nat} (a : A=N) (k d : Nat) (np : N=2^k) :
    SaturatedTerminal (A::geometric 2 N d) := by
  obtain ⟨I,split,_⟩:=geometric_last N d
  refine ⟨A::I,2^d*N,by rw [split];rfl,?_⟩
  have z :=geometric_sum N d
  have exp : 2^d*N=2^(d+k):=by rw [np,Nat.pow_add]
  rw [exp,dyadic_order,←exp,List.sum_cons];omega

private theorem saturated_quarter (k d : Nat) :
    SaturatedTerminal ((2^k)::(3*2^k)::geometric 2 (4*2^k) d) := by
  let h:=2^k
  obtain ⟨I,split,_⟩:=geometric_last (4*h) d
  refine ⟨h::(3*h)::I,2^d*(4*h),by rw [split];rfl,?_⟩
  have z:=geometric_sum (4*h) d
  have exp : 2^d*(4*h)=2^(d+(2+k)):=by rw [Nat.pow_add,Nat.pow_add 2 2 k]
  change h+(3*h+(geometric 2 (4*h) d).sum)=_
  rw [exp,dyadic_order,←exp];omega

private theorem short_saturation (k : Nat) :
    SaturatedTerminal [2^k,3*2^k] ∧ SaturatedTerminal [3*2^k,5*2^k] ∧
    SaturatedTerminal [2^k,2*2^k,5*2^k] := by
  let h:=2^k
  have pos : 0<h:=Nat.pow_pos (by decide)
  have three : Terminal.terminalOrder 2 2 (3*h)=4*h:=by
    have lo : 2^(k+1)≤3*h:=by rw [Nat.pow_succ];dsimp [h];omega
    rw [terminal_binary lo (by rw [Nat.pow_succ,Nat.pow_succ];dsimp [h];omega),Nat.pow_succ];dsimp[h];omega
  have five : Terminal.terminalOrder 2 2 (5*h)=8*h:=by
    have lo : 2^(k+2)≤5*h:=by rw [Nat.pow_succ,Nat.pow_succ];dsimp [h];omega
    rw [terminal_binary lo (by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ];dsimp [h];omega),Nat.pow_succ,Nat.pow_succ];dsimp[h];omega
  refine ⟨⟨[h],3*h,rfl,?_⟩,⟨[3*h],5*h,rfl,?_⟩,⟨[h,2*h],5*h,rfl,?_⟩⟩
  · change h+(3*h+0)=_;rw [three];omega
  · change 3*h+(5*h+0)=_;rw [five];omega
  · change h+(2*h+(5*h+0))=_;rw [five];omega

/-- Among classified tails of depth at least two, only the positive-deficit
canonical family and the exceptional doubles have room for a new head. -/
theorem dyadic_tail_cases {T : Word} (family : DyadicFamily T) (deep : 2≤T.length) :
    SaturatedTerminal T ∨ (∃ b k d,b<k ∧ T=(2^k-2^b)::geometric 2 (2^k) d) ∨
      ∃ b k,b<k ∧ T=[2^k,3*2^k-2^b] := by
  cases family with
  | singleton a=>simp at deep
  | canonical b k d lt=>exact Or.inr (Or.inl ⟨b,k,d,lt,rfl⟩)
  | filled k d=>exact Or.inl (full_geometric rfl k d rfl)
  | quarter k d=>exact Or.inl (saturated_quarter k d)
  | exceptional b k less=>exact Or.inr (Or.inr ⟨b,k,less,rfl⟩)
  | one_three k=>exact Or.inl (short_saturation k).1
  | three_five k=>exact Or.inl (short_saturation k).2.1
  | triple k=>exact Or.inl (short_saturation k).2.2

end MZV.ThakurVisibility.BinaryShape
