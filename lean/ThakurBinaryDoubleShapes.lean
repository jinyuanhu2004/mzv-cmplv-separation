import ThakurBinaryFiniteBalance
import ThakurFrobeniusPeriods

namespace MZV.ThakurVisibility.BinaryDouble
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra WordCuts BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)

inductive PrimitiveShape : Nat→Nat→Prop
  | diagonal : PrimitiveShape 1 1
  | canonical (k : Nat) (pos : 0<k) : PrimitiveShape (2^k-1) (2^k)
  | evenHead (k : Nat) (pos : 0<k) : PrimitiveShape (2^k) (3*2^k-1)
  | oneThree : PrimitiveShape 1 3
  | threeFive : PrimitiveShape 3 5

def PrimitiveCandidate (b c : Nat) : Prop :=
  PrimitiveShape b c ∨ ∃k,3≤k ∧ b=2^k-1 ∧ c=2^k+1

private theorem emptyPrefix (A : Alphabet K) : Weak.PrefixPeriods A [] :=
  fun _ _ e ne=>False.elim (ne (List.append_eq_nil_iff.mp e.symm).1)

private theorem singleton_suffix (A : Alphabet K) (c : Nat) (e : Weak.Eulerian A [c]) :
    ∀u T,[c]=u++T→T≠[]→Weak.Eulerian A T := by
  intro u T eq ne
  cases u with
  | nil=>change [c]=T at eq;exact eq ▸ e
  | cons d u=>exact False.elim (ne (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2)

include one dom
theorem primitive_candidates (A : Alphabet K) (size : A.elems.length=2) {b c : Nat} (bp : 0<b) (cp : 0<c)
    (eu : Weak.Eulerian A [b,c]) (primitive : ¬(2∣b ∧ 2∣c)) : PrimitiveCandidate b c := by
  have sz:A.elems.length=2^1:=by simpa using size
  have ce:=EvenSingleton.singleton_eulerian one dom A prime_two sz (by omega) cp (by rw [size];exact Nat.one_dvd _)
  obtain ⟨n,lo,hi,range⟩:=mixed_double_range A one dom size [] b c (by simp [Positive])
    (by simp [Positive];exact ⟨bp,cp⟩) (singleton_suffix A c ce) (emptyPrefix A) (strict_mixed A bp eu)
  rcases range with ⟨rfl,_,rfl⟩|⟨s,d,head,half,tail,deficit⟩
  · cases n with
    | zero=>exact Or.inl PrimitiveShape.diagonal
    | succ n=>
      have ev : 2∣2^(n+1):=⟨2^n,Nat.pow_succ' ..⟩
      exact False.elim (primitive ⟨ev,ev⟩)
  · change 0+d≤2^s at deficit
    have spos:=Nat.pow_pos (by decide : 0<2) (n:=s)
    cases n with
    | zero=>simp only [Nat.pow_zero] at half;omega
    | succ n=>
      let N:=2^(n+1)
      have ev:2∣N:=⟨2^n,Nat.pow_succ' ..⟩
      change b+2^s=N at head;change c=N+d at tail
      by_cases eb:2∣b
      · have oc:¬2∣c:=fun h=>primitive ⟨eb,h⟩
        have wo:¬2∣b+c:=by omega
        have fp:=BinaryPlace.odd_finite_part one dom A size bp cp eu wo
        have sn:s≤n:=by
          by_cases lt:n<s
          · have v:=Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤s by omega);omega
          · omega
        have sp:0<s:=by
          apply Nat.pos_of_ne_zero;intro z;rw [z,Nat.pow_zero] at head;omega
        have ed:2∣2^s:=Nat.dvd_trans (by decide : 2∣2^1) (Nat.pow_dvd_pow 2 sp)
        have dp:0<d:=by omega
        have gap:d<2^s:=by omega
        obtain ⟨exp,tc⟩:=even_head_double bp sn head tail dp gap oc fp
        have id:b=2^s:=by dsimp [N] at head;rw [←exp,Nat.pow_succ'] at head;omega
        exact Or.inl (by rw [tc,id];exact PrimitiveShape.evenHead s sp)
      · have small:s=0:=by
          by_cases e:s=0
          · exact e
          · have ed:2∣2^s:=Nat.dvd_trans (by decide : 2∣2^1) (Nat.pow_dvd_pow 2 (by omega : 1≤s))
            omega
        rw [small,Nat.pow_zero] at head deficit
        have bh:b=N-1:=by omega
        by_cases d0:d=0
        · rw [d0,Nat.add_zero] at tail
          exact Or.inl (by rw [bh,tail];exact PrimitiveShape.canonical (n+1) (by omega))
        · have ct:c=N+1:=by omega
          cases n with
          | zero=>exact Or.inl (by rw [bh,ct];exact PrimitiveShape.oneThree)
          | succ n=>
            cases n with
            | zero=>exact Or.inl (by rw [bh,ct];exact PrimitiveShape.threeFive)
            | succ n=>exact Or.inr ⟨n+3,by omega,bh,ct⟩

theorem strict_candidates (A : Alphabet K) (size : A.elems.length=2) {b c : Nat} (bp : 0<b) (cp : 0<c)
    (eu : Weak.Eulerian A [b,c]) :
    ∃s b₀ c₀, b=2^s*b₀ ∧ c=2^s*c₀ ∧ Weak.Eulerian A [b₀,c₀] ∧ PrimitiveCandidate b₀ c₀ := by
  induction b using Nat.strongRecOn generalizing c with
  | ind b ih=>
    by_cases both:2∣b ∧ 2∣c
    · obtain ⟨⟨u,bu⟩,⟨v,cv⟩⟩:=both
      have up:0<u:=by omega
      have vp:0<v:=by omega
      have pos:Positive [u,v]:=by simp [Positive];exact ⟨up,vp⟩
      have sz:A.elems.length=2^1:=by simpa using size
      have eq:=Thakur.FrobeniusDescent.eulerian_frobenius A one dom prime_two sz (by omega) [u,v] pos 1
      have us:Weak.Eulerian A [u,v]:=eq.mp (by simpa only [List.map_cons,List.map_nil,Nat.pow_one,←bu,←cv] using eu)
      obtain ⟨s,b₀,c₀,eb,ec,eu0,shape⟩:=ih u (by omega) up vp us
      refine ⟨s+1,b₀,c₀,?_,?_,eu0,shape⟩
      · rw [bu,eb,Nat.pow_succ',Nat.mul_assoc]
      · rw [cv,ec,Nat.pow_succ',Nat.mul_assoc]
    · exact ⟨0,b,c,by simp,by simp,eu,primitive_candidates one dom A size bp cp eu both⟩

/-- The single degree-k finite-prime obstruction needed to turn the
necessary list of primitive candidates into the five standard shapes. -/
def OddObstruction (A : Alphabet K) := ∀k,3≤k→¬Weak.Eulerian A [2^k-1,2^k+1]

theorem strict_shapes (A : Alphabet K) (size : A.elems.length=2) (odd : OddObstruction A) {b c : Nat}
    (bp : 0<b) (cp : 0<c) (eu : Weak.Eulerian A [b,c]) :
    ∃s b₀ c₀,b=2^s*b₀ ∧ c=2^s*c₀ ∧ PrimitiveShape b₀ c₀ := by
  obtain ⟨s,b₀,c₀,hb,hc,eu0,yes|⟨k,hk,rfl,rfl⟩⟩:=strict_candidates one dom A size bp cp eu
  · exact ⟨s,b₀,c₀,hb,hc,yes⟩
  · exact False.elim (odd k hk eu0)

end MZV.ThakurVisibility.BinaryDouble
