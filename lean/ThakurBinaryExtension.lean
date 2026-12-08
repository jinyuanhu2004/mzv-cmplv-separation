import ThakurBinaryFamilies

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing Joint WordCuts
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
  (size : A.elems.length=2)
include one hd size

private theorem binary_canonical_period (b k d : Nat) (lt : b<k) :
    Weak.Eulerian A ((2^k-2^b)::geometric 2 (2^k) d) := by
  have sg (B n : Nat) : CarlitzCanonical.suffix 2 B (n+1)=geometric 2 B n:=by
    induction n generalizing B with
    | zero=>simp [suffix,geometric];omega
    | succ n ih=>change (2*B-B)::suffix 2 (2*B) (n+1)=B::geometric 2 (2*B) n
                 rw [ih];congr 1;omega
  have sk : A.elems.length=2^1:=by simpa using size
  have poweq : 2^k=A.elems.length^(k-b-1+1)*2^b:=by rw [size,←Nat.pow_add];congr 1;omega
  have gt : 2^b<2^k:=Nat.pow_lt_pow_of_lt (by decide) lt
  have eu:=canonical_eulerian one hd A prime_two sk (by omega) ⟨b,rfl⟩ (k-b-1) poweq gt (d+1)
  simpa only [size,word,sg] using eu

/-- A canonical tail with room for a further positive prefix can only
extend to another Eulerian canonical word. -/
theorem binary_deep_extension (P T : Word) (a : Nat) (family : DyadicFamily T) (deep : 2≤T.length)
    (pp : Positive P) (pt : Positive (a::T))
    (all : ∀u J,T=u++J→J≠[]→Weak.Eulerian A J)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a T) :
    DyadicFamily (a::T) ∧ (P.sum=0 ∨ Weak.Eulerian A (a::T)) := by
  have pa:=pt a (List.mem_cons_self ..)
  rcases dyadic_tail_cases family deep with ⟨I,c,eq,sat⟩|⟨b,k,d,lt,eq⟩|⟨b,k,lt,eq⟩
  · subst T
    have cap:=(mixed_bounds A one hd size P I a c pp pt all pre mix).1
    rw [List.sum_cons,sat] at cap;omega
  · subst T
    let N:=2^k
    let g:=2^b
    let T:=(N-g)::geometric 2 N d
    obtain ⟨J,split,len⟩:=geometric_last N d
    have eq : T=(N-g)::J++[2^d*N]:=by dsimp[T];rw [split]
    have ge : g≤N:=Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)
    have wt : T.sum+g=2*(2^d*N):=by
      have gs: (geometric 2 N d).sum+N=2*(2^d*N):=by
        simpa only [Nat.reduceSub,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] using geometric_weight (q:=2) (by decide) N d
      change (N-g+(geometric 2 N d).sum)+g=_;omega
    have cut : T=((N-g)::J)++[2^d*2^k]:=eq
    change Positive (a::T) at pt
    change Weak.MixedPeriod A P a T at mix
    change ∀u J,T=u++J→J≠[]→Weak.Eulerian A J at all
    rw [cut] at pt all mix wt
    obtain ⟨cap,choices⟩:=mixed_canonical_extension A one hd size P ((N-g)::J) a b k d lt
      (by simp [len]) wt pp pt all pre mix
    rcases choices with ⟨step,ah⟩|⟨step,ah⟩
    · have n4 : 2^k=4*2^b:=by rw [step,Nat.pow_succ',Nat.pow_succ'];omega
      have pd : 2^k-2^b=3*2^b:=by omega
      rw [ah,pd,n4]
      exact ⟨.quarter b d,Or.inl (by omega)⟩
    · have n2 : 2^k=2*2^b:=by rw [step,Nat.pow_succ']
      have pd : 2^k-2^b=2^b:=by omega
      rcases ah with same|⟨i,dif,small⟩
      · rw [same,pd,n2];exact ⟨.filled b (d+1),Or.inl (by omega)⟩
      · have ib : i<b:= (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
        have head : a=2^b-2^i:=by omega
        rw [head,pd,n2]
        exact ⟨.canonical i b (d+1) ib,Or.inr (binary_canonical_period A one hd size i b (d+1) ib)⟩
  · subst T
    obtain ⟨step,ah,zero⟩:=mixed_exceptional_extension A one hd size P a b k lt pp pt all pre mix
    have n2 : 2^k=2*2^b:=by rw [step,Nat.pow_succ']
    have last : 3*2^k-2^b=5*2^b:=by omega
    rw [ah,last,n2]
    exact ⟨.triple b,Or.inl zero⟩

end MZV.ThakurVisibility.BinaryShape
