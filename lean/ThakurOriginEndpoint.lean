import ThakurOriginProfiles
import ThakurLargerEndpoints

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts CarlitzCutoffInterpolation
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)

private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩
include one hd
/-- The origin estimate for actual Thakur strict and weak mixed periods.
It follows by reading one Taylor coefficient of the strict mixed numerator
both from its terminal singleton and from its vanishing to the total weight. -/
theorem origin_endpoint (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) : OriginEstimate A p := by
  intro P I a C
  dsimp only
  intro pp pt all pre mixed divP divA
  let q:=A.elems.length
  let c:=(q-1)*C
  let E:=I++[c]
  let m:=Terminal.terminalOrder p q C
  have pe : Positive E:=fun j hj=>pt j (List.mem_cons_of_mem _ hj)
  have divE : q-1∣E.sum:=(all [] E rfl (by simp [E])).1
  have pa:=pt a (List.mem_cons_self ..)
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  let a:=k+1
  let t:=P.sum+E.sum
  let S:=fun n=>Thakur.Weak.inclusive A n P*cutoff (powerSum A) n E
  obtain ⟨W,rW,wO⟩:=weak_origin one hd A hp size hq P pp pre
  obtain ⟨T,rT,tO⟩:=strict_origin one hd A hp size hq I C pe all
  let U:=W*T
  have rep:=represents_product one hd hq rW rT
  have ord:=origin_product one hd wO tO
  obtain ⟨z,L,line⟩:=mixed
  have l : Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n a*S n)) z := by
    have same : (fun n=>powerSum A n a*S n)=fun n=>Thakur.Weak.inclusive A n P*(powerSum A n a*cutoff (powerSum A) n E) := by
      funext n;dsimp only [S];ac_rfl
    rw [same];exact L
  have pl : Analytic.Jets.PeriodLine q (a+t) z := by
    change Analytic.Jets.PeriodLine q (P.sum+a+E.sum) z at line
    simpa only [t,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using line
  have dw : q-1∣a+t:=Nat.dvd_add divA (Nat.dvd_add divP divE)
  obtain ⟨G,_,_,_,strict,_,lower⟩:=origin_extension one hd A hp size hq k t m S U rep ord z l pl dw
  have empty : S 0=0 := by
    have z : cutoff (powerSum A) 0 E=0:=by cases I <;> rfl
    dsimp only [S];rw [z,mul_zero]
  have live:=fracOrder_nonzero one hd (strict empty).2.leading
  have wt : a+t≤m:=Nat.le_of_not_lt (fun lt=>live (lower m lt))
  change P.sum+(a+E.sum)≤m
  dsimp only [t] at wt;omega

end MZV.ThakurGauss
