import ThakurBinaryExtension
import ThakurBinaryDoubleShapes

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing Joint WordCuts ThakurGauss
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
  (size : A.elems.length=2)
include one hd size

omit one hd size in
private theorem scaled_pair (s : Nat) {j t : Nat} (shape : BinaryDouble.PrimitiveShape j t) :
    DyadicFamily [2^s*j,2^s*t] := by
  cases shape with
  | diagonal=>simpa only [Nat.mul_one,Carlitz.geometric] using DyadicFamily.filled s 0
  | canonical k pos=>
    have eq : 2^s*(2^k-1)=2^(s+k)-2^s:=by rw [Nat.mul_sub,Nat.mul_one,Nat.pow_add]
    rw [eq,←Nat.pow_add];exact .canonical s (s+k) 0 (by omega)
  | evenHead k pos=>
    have eq : 2^s*(3*2^k-1)=3*2^(s+k)-2^s:=by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_left_comm,Nat.pow_add]
    rw [eq,←Nat.pow_add];exact .exceptional s (s+k) (by omega)
  | oneThree=>simpa only [Nat.mul_one,Nat.mul_comm (2^s) 3] using DyadicFamily.one_three s
  | threeFive=>simpa only [Nat.mul_comm (2^s) 3,Nat.mul_comm (2^s) 5] using DyadicFamily.three_five s

/-- The only unresolved primitive double at this stage, with its common scale. -/
def OddPair (W : Word) := ∃s k,3≤k ∧ W=[2^s*(2^k-1),2^s*(2^k+1)]

omit one hd size in
theorem odd_saturated {W : Word} (extra : OddPair W) : SaturatedTerminal W := by
  obtain ⟨s,k,hk,rfl⟩:=extra
  let N:=2^(s+k)
  let h:=2^s
  have lt : h<N:=Nat.pow_lt_pow_of_lt (by decide) (by omega : s<s+k)
  have tail : 2^s*(2^k+1)=N+h:=by dsimp [N,h];rw [Nat.mul_add,Nat.mul_one,Nat.pow_add]
  have head : 2^s*(2^k-1)=N-h:=by dsimp [N,h];rw [Nat.mul_sub,Nat.mul_one,Nat.pow_add]
  have ord : Terminal.terminalOrder 2 2 (N+h)=2*N:=by
    apply terminal_binary (n:=s+k) (Nat.le_add_right N h)
    change N+h<2^(s+k+1);rw [Nat.pow_succ' (m:=2) (n:=s+k)];change N+h<2*N;omega
  rw [head,tail]
  refine ⟨[N-h],N+h,rfl,?_⟩
  change N-h+(N+h+0)=_;rw [ord];omega

theorem no_saturated_extension (P T : Word) (a : Nat) (sat : SaturatedTerminal T)
    (pp : Positive P) (pt : Positive (a::T)) (all : ∀u J,T=u++J→J≠[]→Weak.Eulerian A J)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P a T) : False := by
  obtain ⟨I,c,rfl,weight⟩:=sat
  have pa:=pt a (List.mem_cons_self ..)
  have cap:=(mixed_bounds A one hd size P I a c pp pt all pre mix).1
  rw [List.sum_cons,weight] at cap;omega

/-- Every positive binary word whose nonempty suffixes are Eulerian satisfies
the explicit list, apart from a single saturated family in depth two. -/
theorem binary_family_or_saturated_pair
    (W : Word) (pos : Positive W) (ne : W≠[])
    (all : ∀U T : Word,W=U++T → T≠[] → Weak.Eulerian A T) : DyadicFamily W ∨ OddPair W := by
  induction W with
  | nil=>contradiction
  | cons a T ih=>
    have pa:=pos a (List.mem_cons_self ..)
    have full:=all [] _ rfl ne
    have pt : Positive T:=fun b hb=>pos b (List.mem_cons_of_mem _ hb)
    have suf (U J : Word) (split : T=U++J) (nz : J≠[]) : Weak.Eulerian A J:=
      all (a::U) J (congrArg (List.cons a) split) nz
    by_cases deep : 2≤T.length
    · have tn : T≠[]:=by intro z;rw [z] at deep;contradiction
      have tail:=ih pt tn suf
      have pre : Weak.PrefixPeriods A []:=fun U _ cut nz=>False.elim (nz (List.append_eq_nil_iff.mp cut.symm).1)
      rcases tail with fam|extra
      · exact Or.inl (binary_deep_extension A one hd size [] T a fam deep (by simp [Positive]) pos suf pre (strict_mixed A pa full)).1
      · exact False.elim (no_saturated_extension A one hd size [] T a (odd_saturated extra)
          (by simp [Positive]) pos suf pre (strict_mixed A pa full))
    · cases T with
      | nil=>exact Or.inl (.singleton a)
      | cons b J=>
        cases J with
        | nil=>
          obtain ⟨s,j,t,rfl,rfl,_,choice⟩:=BinaryDouble.strict_candidates one hd A size pa (pt b (List.mem_cons_self ..)) full
          rcases choice with known|⟨k,hk,rfl,rfl⟩
          · exact Or.inl (scaled_pair s known)
          · exact Or.inr ⟨s,k,hk,rfl⟩
        | cons c J=>simp at deep

theorem binary_deep_family (W : Word) (pos : Positive W) (deep : 3≤W.length)
    (all : ∀U T : Word,W=U++T → T≠[] → Weak.Eulerian A T) : DyadicFamily W := by
  have ne : W≠[]:=by intro z;rw [z] at deep;contradiction
  rcases binary_family_or_saturated_pair A one hd size W pos ne all with fam|⟨s,k,_,rfl⟩
  · exact fam
  · contradiction

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
open Thakur.FrobeniusDescent ThakurVisibility ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (C : Context K) (size : C.A.elems.length=2^1)
    (h : C.Direct) (sp : C.SmallSpan)
variable (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

theorem mzv_binary_hidden_double_inside {W : Word}
    (pos : Positive W) (ne : W≠[]) (hid : (C.mzv prime_two size).hidden W) (bad : ¬Weak.Eulerian C.A W) :
    ∃ L P a c,W=L++(P++[a,c]) ∧ ShortestPrefix (C.mzv prime_two size).hidden P [a,c] ∧ 0<P.sum ∧ ¬Weak.Eulerian C.A [a,c] ∧ MixedDouble C.A P a c := by
  obtain ⟨L,P,a,E,inside,pp,pt,short,fail,tail⟩:=shortest_failing_suffix_inside pos ne bad hid
  have pn : P≠[]:=by
    intro nil
    exact fail (C.mzv_local_coinvariant prime_two size h sp zr lr pt tail (by simpa [nil] using short.1))
  have hv : 0<P.sum:=by
    cases P with
    | nil=>contradiction
    | cons b P=>have :=pp b (List.mem_cons_self ..);simp only [List.sum_cons];omega
  have en : E≠[]:=by
    intro nil;subst E
    exact pn (C.shortest_singleton_empty prime_two size h sp zr lr pp (pt a (List.mem_cons_self ..)) short)
  have pe : Positive E:=fun x hx=>pt x (List.mem_cons_of_mem _ hx)
  have all (U J : Word) (cut : E=U++J) (_ : J≠[]) : Weak.Eulerian C.A J:=
    C.mzv_eulerian_suffix prime_two size h sp zr lr pe cut (tail en)
  have pre:=C.mzv_weak_prefix_periods prime_two size h sp zr lr pp pt short
  have mix:=C.mzv_weak_mixed_period prime_two size h sp zr lr pp pt short tail
  by_cases two : 2≤E.length
  · rcases binary_family_or_saturated_pair C.A C.one C.domain size E pe en all with family|extra
    · rcases (binary_deep_extension C.A C.one C.domain size P E a family two pp pt all pre mix).2 with z|eu
      · omega
      · exact False.elim (fail eu)
    · exact False.elim (no_saturated_extension C.A C.one C.domain size P E a (odd_saturated extra) pp pt all pre mix)
  · cases E with
    | nil=>contradiction
    | cons c S=>
      cases S with
      | nil=>exact ⟨L,P,a,c,inside,short,hv,fail,pp,pt a (List.mem_cons_self ..),pe c (List.mem_cons_self ..),pre,tail en,mix⟩
      | cons b S=>simp at two

theorem mzv_binary_hidden_double {W : Word}
    (pos : Positive W) (ne : W≠[]) (hid : (C.mzv prime_two size).hidden W) (bad : ¬Weak.Eulerian C.A W) :
    ∃ P a c,0<P.sum ∧ ¬Weak.Eulerian C.A [a,c] ∧ MixedDouble C.A P a c := by
  obtain ⟨_,P,a,c,_,_,data⟩:=C.mzv_binary_hidden_double_inside size h sp zr lr pos ne hid bad
  exact ⟨P,a,c,data⟩

end MZV.ValueAlgebra.Context
