import ThakurBinaryCritical
import ThakurOriginEndpoint

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing GeneralGrowth PrimeGrowth Joint FieldMoments ThakurGauss WordCuts
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K)
  (size : A.elems.length=2)

include one dom size
private theorem least_exists {a d : Nat} (ha : 0<a) : ∃ks,Least 2 2 a d ks := by
  have hq:1<A.elems.length:=by omega
  have ch:=characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size)
  have adm:=has_admissible A (by decide : 1<2) hq ch one dom a d ha
  rw [size] at adm
  exact least_from_finite (by decide) ha (finite_minimum (by decide)) adm
/-- The exact terminal weight and terminal-packet bounds for an actual double
with an arbitrary mixed prefix. The geometric bound holds at every suffix depth. -/
theorem mixed_bounds (P I : Word) (a c : Nat) (pp : Positive P) (pt : Positive (a::(I++[c])))
    (all : ∀u T,I++[c]=u++T→T≠[]→Weak.Eulerian A T)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a (I++[c])) :
    P.sum+(a::(I++[c])).sum≤Terminal.terminalOrder 2 2 c ∧
      c+1≤Terminal.terminalOrder 2 2 (after a (I.length+1)) := by
  have hq:1<A.elems.length:=by omega
  have origin:=origin_endpoint one dom A prime_two (f:=1) (by simpa using size) hq P I a c
  simp only [size,Nat.reduceSub,Nat.one_mul,Nat.one_dvd] at origin
  exact ⟨origin pp pt all pre mix trivial trivial,binary_critical_endpoint one dom A size P I a c pp pt all pre mix⟩

/-- This recursive assertion records both actual terminal inequalities at every
strict suffix, with the prefix weight counted only at the first step. -/
def TerminalBounds (c V : Nat) : Word→Prop
  | []=>True
  | a::I=>V+(a::(I++[c])).sum≤Terminal.terminalOrder 2 2 c ∧
      c+1≤Terminal.terminalOrder 2 2 (after a (I.length+1)) ∧ TerminalBounds c 0 I

theorem strict_bounds (I : Word) (c : Nat) (pt : Positive (I++[c]))
    (all : ∀u T,I++[c]=u++T→T≠[]→Weak.Eulerian A T) : TerminalBounds c 0 I := by
  induction I with
  | nil=>trivial
  | cons a I ih=>
    let E:=I++[c]
    have sub (u T : Word) (eq:E=u++T) (ne:T≠[]) : Weak.Eulerian A T :=
      all (a::u) T (by change a::E=a::(u++T);rw [eq]) ne
    have e:=all [] (a::E) rfl (by simp)
    have empty : Weak.PrefixPeriods A []:=fun U V h ne=>False.elim (ne (List.append_eq_nil_iff.mp h.symm).1)
    have b:=mixed_bounds A one dom size [] I a c (by simp [Positive]) pt sub empty
      (strict_mixed A (pt a (List.mem_cons_self ..)) e)
    exact ⟨b.1,b.2,ih (fun i hi=>pt i (List.mem_cons_of_mem a hi)) sub⟩

theorem mixed_terminal_bounds (P I : Word) (a c : Nat) (pp : Positive P) (pt : Positive (a::(I++[c])))
    (all : ∀u T,I++[c]=u++T→T≠[]→Weak.Eulerian A T)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a (I++[c])) :
    TerminalBounds c P.sum (a::I) := by
  have b:=mixed_bounds A one dom size P I a c pp pt all pre mix
  exact ⟨b.1,b.2,strict_bounds A one dom size I c (fun i hi=>pt i (List.mem_cons_of_mem a hi)) all⟩

/-- The exact binary double range follows for any prefix, including all strict
Eulerian doubles. The excess of the terminal and the prefix share the same bound. -/
theorem mixed_double_range (P : Word) (a c : Nat) (pp : Positive P) (pt : Positive [a,c])
    (all : ∀u T,[c]=u++T→T≠[]→Weak.Eulerian A T)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a [c]) :
    ∃n,2^n≤c ∧ c<2^(n+1) ∧ ((a=2^n ∧ P.sum=0 ∧ c=2^n) ∨
      ∃ b D, a+2^b=2^n ∧ 2*2^b≤2^n ∧ c=2^n+D ∧ P.sum+D≤2^b) := by
  obtain ⟨n,lo,hi⟩:=highest_unit (p:=2) (by decide) (pt c (by simp))
  have pa:=pt a (by simp)
  obtain ⟨ks,least⟩:=least_exists A one dom size (d:=1) pa
  have b:=mixed_bounds A one dom size P [] a c pp pt all pre mix
  refine ⟨n,lo,hi,double_range pa lo hi ?_ least ?_⟩
  · simpa [Nat.add_assoc] using b.1
  · rw [least_sum pa least];exact b.2

/-- Extending a strict canonical tail (or one with the same terminal, depth,
and deficit) permits only the half- and quarter-deficit cases. -/
theorem mixed_canonical_extension (P I : Word) (a b k d : Nat)
    (half : b<k) (len : I.length=d+1)
    (weight : (I++[2^d*2^k]).sum+2^b=2*(2^d*2^k))
    (pp : Positive P) (pt : Positive (a::(I++[2^d*2^k])))
    (all : ∀u T,I++[2^d*2^k]=u++T→T≠[]→Weak.Eulerian A T)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a (I++[2^d*2^k])) :
    P.sum+a≤2^b ∧ ((k=b+2 ∧ a=2^b) ∨
      (k=b+1 ∧ (a=2^b ∨ ∃i, a+2^i=2^b ∧ 2*2^i≤2^b))) := by
  let c:=2^d*2^k
  have pos:=pt a (List.mem_cons_self ..)
  have bd:=mixed_bounds A one dom size P I a c pp pt all pre mix
  have cl:c=2^(d+k):=(Nat.pow_add ..).symm
  have term:Terminal.terminalOrder 2 2 c=2*c:=by
    rw [cl];apply terminal_binary (Nat.le_refl _)
    rw [Nat.pow_succ];have h:=Nat.pow_pos (by decide : 0<2) (n:=d+k);omega
  have low:=bd.1;rw [term] at low
  change P.sum+(a+(I++[c]).sum)≤2*c at low
  change (I++[c]).sum+2^b=2*c at weight
  have cap:P.sum+a≤2^b:=by omega
  obtain ⟨ks,min⟩:=least_exists A one dom size (d:=d+2) pos
  refine ⟨cap,canonical_extension pos (by omega) half min ?_⟩
  rw [least_sum pos min];simpa only [len] using bd.2

/-- The only admissible extension of a positive-deficit exceptional double
has an empty prefix, head h and tail (2h,5h). -/
theorem mixed_exceptional_extension (P : Word) (a b k : Nat) (half : b<k)
    (pp : Positive P) (pt : Positive [a,2^k,3*2^k-2^b])
    (all : ∀u T,[2^k,3*2^k-2^b]=u++T→T≠[]→Weak.Eulerian A T)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a [2^k,3*2^k-2^b]) :
    k=b+1 ∧ a=2^b ∧ P.sum=0 := by
  let c:=3*2^k-2^b
  have pos:=pt a (List.mem_cons_self ..)
  have bd:=mixed_bounds A one dom size P [2^k] a c pp pt all pre mix
  have le:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt half)
  have bp:=Nat.pow_pos (by decide : 0<2) (n:=b)
  have term:Terminal.terminalOrder 2 2 c=2*2^(k+1):=by
    apply terminal_binary
    · dsimp [c];rw [Nat.pow_succ];omega
    · dsimp [c];rw [Nat.pow_succ,Nat.pow_succ];omega
  have low:=bd.1;rw [term,Nat.pow_succ] at low
  change P.sum+(a+(2^k+(c+0)))≤2*(2^k*2) at low
  dsimp [c] at low
  obtain ⟨ks,min⟩:=least_exists A one dom size (d:=2) pos
  have e:=exceptional_extension pos (by omega : a≤2^b) half min (by rw [least_sum pos min];exact bd.2)
  exact ⟨e.1,e.2,by omega⟩

end MZV.ThakurVisibility.BinaryShape
