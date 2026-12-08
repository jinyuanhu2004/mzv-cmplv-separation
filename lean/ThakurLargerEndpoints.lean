import ThakurCriticalPeriods
import ThakurVisibilityShape
namespace MZV.ThakurGauss
open Thakur CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts

/-- The origin weight estimate, for the actual weak prefix and mixed
period and an Eulerian strict suffix. The critical estimate is proved
independently by critical_endpoint. -/
def OriginEstimate {K : Type u} [CutoffRing K] (A : Alphabet K) (p : Nat) : Prop :=
  ∀(P I : Word) (a C : Nat), let c:=(A.elems.length-1)*C
    Positive P → Positive (a::(I++[c])) →
    (∀u T,I++[c]=u++T→T≠[]→Thakur.Weak.Eulerian A T) →
    Thakur.Weak.PrefixPeriods A P → Thakur.Weak.MixedPeriod A P a (I++[c]) →
    (A.elems.length-1∣P.sum) → (A.elems.length-1∣a) →
    P.sum+(a::(I++[c])).sum≤Terminal.terminalOrder p A.elems.length C

private theorem word_tail_sum (T : Word) (c : Nat) : (T++[c]).sum=T.sum+c := by
  induction T with
  | nil=>simp
  | cons a T ih=>change a+(T++[c]).sum=a+T.sum+c;rw [ih];omega

theorem strict_mixed {K : Type u} [CutoffRing K] (A : Alphabet K) {a : Nat} {E : Word} (ha : 0<a) (eu : Thakur.Weak.Eulerian A (a::E)) :
    Thakur.Weak.MixedPeriod A [] a E := by
  refine ⟨zeta A (a::E),?_,Or.inr (by simpa using eu)⟩
  have eq (n : Nat) : degreeSum (fun i=>Thakur.Weak.inclusive A i []*(powerSum A i a*cutoff (powerSum A) i E)) n=
      cutoff (powerSum A) n (a::E) := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [degreeSum,ih,cutoff_succ_cons];change _+1*_=_;rw [one_mul]
  intro j;refine ⟨j+1,fun n hn i hi=>?_⟩;dsimp only;rw [eq];exact zeta_coefficient_stable A E ha (by omega)

theorem strict_endpoints {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    (origin : OriginEstimate A p) (I : Word) (C : Nat) :
    let c:=(A.elems.length-1)*C
    Positive (I++[c]) → (∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T) →
    ThakurVisibility.Endpoints A one hd p A.elems.length C 0 I := by
  dsimp only
  let c:=(A.elems.length-1)*C
  induction I with
  | nil=>intros;trivial
  | cons a I ih=>
    intro pos all
    let E:=I++[c]
    have pa:=pos a (List.mem_cons_self ..)
    have pt : Positive E:=fun i hi=>pos i (List.mem_cons_of_mem a hi)
    have sub (u T : Word) (eq : E=u++T) (ne : T≠[]) : Thakur.Weak.Eulerian A T :=
      all (a::u) T (by change a::E=a::(u++T);rw [eq]) ne
    have full:=all [] (a::E) rfl (by simp)
    have even:=sub [] E rfl (by simp [E])
    have divA : A.elems.length-1∣a:=by
      have d:=Nat.dvd_sub full.1 even.1;change A.elems.length-1∣(a+E.sum)-E.sum at d;simpa using d
    have pper : Thakur.Weak.PrefixPeriods A []:=fun U V eq ne=>False.elim (ne (List.append_eq_nil_iff.mp eq.symm).1)
    have bound:=origin [] I a C (by simp [Positive]) pos sub pper (strict_mixed A pa full) (Nat.dvd_zero _) divA
    refine ⟨pa,divA,?_,strict_critical_endpoint one hd A hp size hq I a c pos full sub,ih pt sub⟩
    change a+I.sum+0+c≤_
    change 0+(a+(I++[c]).sum)≤_ at bound;rw [word_tail_sum] at bound;omega

theorem mixed_endpoints {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    (origin : OriginEstimate A p) (P I : Word) (a C : Nat) :
    let c:=(A.elems.length-1)*C
    Positive P → Positive (a::(I++[c])) →
    (∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T) →
    Thakur.Weak.PrefixPeriods A P → Thakur.Weak.MixedPeriod A P a (I++[c]) →
    (A.elems.length-1∣P.sum) → (A.elems.length-1∣a) →
    ThakurVisibility.Endpoints A one hd p A.elems.length C P.sum (a::I) := by
  dsimp only;intro pp pt sub per mix dp da
  let c:=(A.elems.length-1)*C
  have bound:=origin P I a C pp pt sub per mix dp da
  have first : (a::I).sum+P.sum+c≤Terminal.terminalOrder p A.elems.length C := by
    change P.sum+(a+(I++[c]).sum)≤_ at bound;rw [word_tail_sum] at bound;change (a+I.sum)+P.sum+c≤_;omega
  exact ⟨pt a (List.mem_cons_self ..),da,first,critical_endpoint one hd A hp size hq P I a c pp pt sub per mix dp da,
    strict_endpoints A one hd hp size hq origin I C (fun i hi=>pt i (List.mem_cons_of_mem a hi)) sub⟩

end MZV.ThakurGauss
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage Carlitz
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr

theorem mzv_shortest_shape (ql : 2<C.A.elems.length) (origin : ThakurGauss.OriginEstimate C.A p)
    (P I : Word) (a b : Nat) :
    let c:=(C.A.elems.length-1)*b
    Positive P → Positive (a::(I++[c])) →
    ShortestPrefix (C.mzv hp size).hidden P (a::(I++[c])) →
    Thakur.Weak.Eulerian C.A (I++[c]) → ThakurVisibility.TerminalShape p f P.sum b (a::I) := by
  dsimp only;intro pp pt short tail
  let E:=I++[(C.A.elems.length-1)*b]
  have pe : Positive E:=fun s hs=>pt s (List.mem_cons_of_mem _ hs)
  have es : E≠[] → Thakur.Weak.Eulerian C.A E:=fun _=>tail
  have dv:=C.mzv_weak_divisibilities hp size h sp zr lr pp pt short es
  have ends:=ThakurGauss.mixed_endpoints C.A C.one C.domain hp size C.large origin P I a b pp pt
    (fun _ _ eq _=>C.mzv_eulerian_suffix hp size h sp zr lr pe eq tail)
    (C.mzv_weak_prefix_periods hp size h sp zr lr pp pt short)
    (C.mzv_weak_mixed_period hp size h sp zr lr pp pt short es) dv.1 dv.2
  apply ThakurVisibility.terminal_shape C.A C.one C.domain hp size (size ▸ ql) (a::I) (by simp) P.sum
  rwa [←size]

end MZV.ValueAlgebra.Context
