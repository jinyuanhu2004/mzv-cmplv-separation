import ThakurCriticalEndpoint
import ThakurPeriodNumerators

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)

private theorem one_step (A : Alphabet K) (a : Nat) (w : Word) (n : Nat) :
    degreeSum (fun i=>Thakur.Weak.inclusive A i []*(powerSum A i a*cutoff (powerSum A) i w)) n=
      cutoff (powerSum A) n (a::w) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [degreeSum,ih,cutoff_succ_cons];change _+1*_=_;rw [one_mul]

theorem strict_critical_endpoint (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (I : Word) (a c : Nat) (pos : Positive (a::(I++[c])))
    (full : Thakur.Weak.Eulerian A (a::(I++[c])))
    (all : ∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T) :
    (A.elems.length^(I.length+1)-1)*(c+1)≤A.elems.length^(I.length+1)*degreeOrder A one hd a (I.length+1) := by
  let E:=I++[c]
  have ce:=all [] E rfl (by simp [E])
  have e : (A.elems.length-1)∣a:=by
    have d:=Nat.dvd_sub full.1 ce.1
    change (A.elems.length-1)∣(a+E.sum)-E.sum at d;simpa using d
  have empty : Thakur.Weak.PrefixPeriods A [] := fun U V z ne=>False.elim (ne (List.append_eq_nil_iff.mp z.symm).1)
  have mixed : Thakur.Weak.MixedPeriod A [] a E := by
    refine ⟨zeta A (a::E),?_,?_⟩
    · intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
      dsimp only;rw [one_step];exact zeta_coefficient_stable A E (pos a (List.mem_cons_self ..)) (by omega)
    · apply Or.inr;simpa using full
  exact critical_endpoint one hd A hp size hq [] I a c (by simp [Positive]) pos all empty mixed (Nat.dvd_zero _) e

end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage Carlitz
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr

/-- The terminal inequality for a mixed shortest hidden extension,
with only the common published period/coaction interfaces. -/
theorem mzv_shortest_critical (P I : Word) (a c : Nat)
    (pp : Positive P) (pt : Positive (a::(I++[c])))
    (short : ShortestPrefix (C.mzv hp size).hidden P (a::(I++[c])))
    (tail : Thakur.Weak.Eulerian C.A (I++[c])) :
    (C.A.elems.length^(I.length+1)-1)*(c+1)≤C.A.elems.length^(I.length+1)*degreeOrder C.A C.one C.domain a (I.length+1) := by
  let E:=I++[c]
  have pe : Positive E:=fun s hs=>pt s (List.mem_cons_of_mem _ hs)
  have es : E≠[] → Thakur.Weak.Eulerian C.A E:=fun _=>tail
  have dv:=C.mzv_weak_divisibilities hp size h sp zr lr pp pt short es
  exact ThakurGauss.critical_endpoint C.one C.domain C.A hp size C.large P I a c pp pt
    (fun _ _ eq _=>C.mzv_eulerian_suffix hp size h sp zr lr pe eq tail)
    (C.mzv_weak_prefix_periods hp size h sp zr lr pp pt short)
    (C.mzv_weak_mixed_period hp size h sp zr lr pp pt short es) dv.1 dv.2

theorem mzv_strict_critical (I : Word) (a c : Nat) (pt : Positive (a::(I++[c])))
    (eu : Thakur.Weak.Eulerian C.A (a::(I++[c]))) :
    (C.A.elems.length^(I.length+1)-1)*(c+1)≤C.A.elems.length^(I.length+1)*degreeOrder C.A C.one C.domain a (I.length+1) := by
  apply ThakurGauss.strict_critical_endpoint C.one C.domain C.A hp size C.large I a c pt eu
  intro u T eq _;exact C.mzv_eulerian_suffix hp size h sp zr lr pt (u:=a::u) (by rw [eq];rfl) eu

end MZV.ValueAlgebra.Context
