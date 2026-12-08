import ThakurBinaryMinimality

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing Joint WordCuts Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    (size : A.elems.length=2)

private theorem positive_pair {a c : Nat} (ha : 0<a) (hc : 0<c) : Positive [a,c] := by
  intro i hi
  rcases List.mem_cons.mp hi with e|m
  · exact e ▸ ha
  · exact (List.mem_singleton.mp m) ▸ hc

include one hd size

/-- The terminal excess and the positive prefix share a single dyadic budget.
A zero excess would make the strict terminal double canonical. -/
theorem Obstruction.range {P : Word} {a c : Nat} (o : Obstruction A P a c) :
    ∃n b D, b<n ∧ a+2^b=2^n ∧ c=2^n+D ∧ 0<D ∧ P.sum+D≤2^b := by
  have all (u T : Word) (eq : [c]=u++T) (ne : T≠[]) : Weak.Eulerian A T := by
    cases u with
    | nil=>simpa using (eq ▸ o.data.tail : Weak.Eulerian A ([]++T))
    | cons i u=>have ht : u++T=[]:=(List.cons.inj eq).2.symm
                exact False.elim (ne (List.append_eq_nil_iff.mp ht).2)
  obtain ⟨n,_,_,cases⟩:=mixed_double_range A one hd size P a c o.data.positive
    (positive_pair o.data.head o.data.terminal) all o.data.prefixPeriods o.data.mixed
  rcases cases with ⟨_,z,_⟩|⟨b,D,ah,cap,ct,sum⟩
  · have :=o.prefix_weight;omega
  · have pb:=Nat.pow_pos (by decide : 0<2) (n:=b)
    have lt : 2^b<2^n:=by omega
    have bn: b<n:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
    refine ⟨n,b,D,bn,ah,ct,?_,sum⟩
    apply Nat.pos_of_ne_zero;intro dz
    have eq : 2^n=A.elems.length^(n-b-1+1)*2^b:=by rw [size,←Nat.pow_add];congr 1;omega
    have eu:=canonical_eulerian one hd A prime_two (f:=1) (by simpa using size) (by omega)
      ⟨b,rfl⟩ (n-b-1) eq lt 1
    have aa : 2^n-2^b=a:=by omega
    have cc : 2*2^n-2^n=c:=by omega
    apply o.fails
    simpa only [size,word,suffix,aa,cc] using eu

/-- Dividing all entries of a putative minimum obstruction by two yields a
smaller obstruction, so at least one entry is odd. -/
theorem Minimal.primitive {P : Word} {a c : Nat} (m : Minimal A P a c) :
    ¬∃ (Q : Word) (i j : Nat),P=Q.map (2*·) ∧ a=2*i ∧ c=2*j := by
  rintro ⟨Q,i,j,rfl,rfl,rfl⟩
  have d:=m.obstruction.data
  have hq : 1<A.elems.length:=by omega
  have sz : A.elems.length=2^1:=by simpa using size
  have pp : Positive Q:=by
    intro x hx
    have h:=d.positive (2*x) (List.mem_map.mpr ⟨x,hx,rfl⟩);omega
  have ha : 0<i:=by have :=d.head;omega
  have hc : 0<j:=by have :=d.terminal;omega
  have pc : Positive [j]:=fun x hx=>(List.mem_singleton.mp hx) ▸ hc
  have per:=(eulerian_frobenius A one hd prime_two sz hq [j] pc 1).mp d.tail
  have pre:=(prefixes_frobenius A one hd prime_two sz hq Q pp 1).mp d.prefixPeriods
  have mix:=(mixed_period_frobenius A one hd prime_two sz hq Q [j] i 1 pp (positive_pair ha hc)).mp d.mixed
  have bad : ¬Weak.Eulerian A [i,j]:=fun eu=>m.obstruction.fails
    ((eulerian_frobenius A one hd prime_two sz hq [i,j] (positive_pair ha hc) 1).mpr eu)
  have sum:=m.obstruction.prefix_weight
  rw [scaled_sum] at sum
  have small:= (m.least Q i j ⟨⟨pp,ha,hc,pre,per,mix⟩,bad,by omega⟩).1
  rw [scaled_sum] at small;omega

end MZV.ThakurVisibility.BinaryShape
