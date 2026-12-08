import ThakurBinaryChartProduct
import ThakurBinaryFinitePart

namespace MZV.ThakurGauss.BinaryFactors
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open ThakurVisibility.BinaryChart
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type u} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type u} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩

def denominatorOrder (d : Nat) : Nat→List Row→Nat
  | _,[]=>0
  | l,none::w=>denominatorOrder d (l+1) w
  | l,some t::w=>chartCost 2 d (t-l)*2^l+denominatorOrder d (l+1) w

theorem accounted (d l : Nat) (w : List Row) (legal : admissible l w) :
    denominatorOrder d l w+expense d l w=gamma 2 d*ThakurVisibility.BinaryChart.mass w := by
  induction w generalizing l with
  | nil=>simp [denominatorOrder,expense,ThakurVisibility.BinaryChart.mass]
  | cons r w ih=>
    cases r with
    | none=>exact ih (l+1) legal
    | some t=>
      obtain ⟨lt,leg⟩:=legal
      have loc := normalized_g_cost (by decide : 1<2) d (t-l)
      have ts : t-l+l=t := by omega
      have sc :=cost_slope l (t-l) d;rw [ts] at sc
      have all:=congrArg (·*2^l) loc;dsimp only at all
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (gamma 2 d) (2^l),←Nat.mul_assoc,←Nat.pow_add,ts,Nat.mul_comm (2^t)] at all
      have prev:=ih _ leg
      rw [denominatorOrder,expense,ThakurVisibility.BinaryChart.mass,Nat.mul_add,sc,Nat.mul_comm (2^l)]
      omega

private theorem normalized_row (d l : Nat) (w : List Row) :
    Reduction one hd (Lift (xpower one hd (denominatorOrder d l w))*amplitude (chartCoefficient one hd (by decide : 1<2) d) l w)
      (amplitude (leadG 2 d) l w) := by
  induction w generalizing l with
  | nil=>
    change Reduction one hd (Lift ((incl one hd).cast 1)*1) 1
    rw [(incl one hd).one,show Lift (1:R)=1 from constants.one,mul_one];exact Reduction.oneR one hd
  | cons r w ih=>
    cases r with
    | none=>exact ih (l+1)
    | some t=>
      have a:=(g_chart one hd (by decide : 1<2) d (t-l)).pow one hd (2^l)
      have b:=a.mul one hd (ih (l+1))
      rw [pow_mul] at b
      rw [denominatorOrder,x_add,Lift,constants.mul,x_pow,constants.pow,amplitude,amplitude]
      have perm (a b c d : Series R) : (a*b)*(c*d)=(a*c)*(b*d) := by ac_rfl
      rw [perm];exact b

theorem trace_reduce {α : Type v} (w : List α) (F G : α→Series R) (good : ∀i∈w,Reduction one hd (F i) (G i)) :
    Reduction one hd (trace w F) (trace w G) := by
  induction w with
  | nil=>exact Reduction.zero one hd
  | cons i w ih=>exact (good i (by simp)).add one hd (ih (fun x h=>good x (by simp [h])))

theorem double_frobenius (A : Alphabet K) (size : A.elems.length=2) :
    Frobenius (Series (Series R)) 2 := by
  have ch:=characteristic_of_prime_power A one hd ThakurVisibility.BinaryShape.prime_two (f:=1) (by simpa using size)
  have ch':=FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic (scalar_characteristic one hd ch))
  have dom : DomainLaw (Series (Series R)) := FieldFrobenius.series_domain (FieldFrobenius.series_domain (K:=R) (ambient_domain one hd))
  exact ⟨by decide,fun u v=>FieldFrobenius.pow_add_prime (by decide) ch' dom u v⟩

/-- Reduction of the actual binary chart to precisely the global minimum-cost
selections in the independent chart variable. No hypothesis on the chart or
the coefficient polynomial occurs. -/
theorem actual_minimum (A : Alphabet K) (size : A.elems.length=2) (d H L k : Nat)
    (room : k<H) (large : k<2^L) {v : List Row} (len : v.length=L) (mv : ThakurVisibility.BinaryChart.mass v=k)
    (opt : Minimal d 0 v) :
    let e:=gamma 2 d*k-expense d 0 v
    Reduction one hd (Lift (xpower one hd e)*chart one hd (by decide : 1<2) d k)
      (trace (plans H 0 L) (fun w=>if ThakurVisibility.BinaryChart.mass w=k ∧ expense d 0 w=expense d 0 v then amplitude (leadG 2 d) 0 w else 0)) := by
  dsimp only
  let c:=chartCoefficient one hd (by decide : 1<2) d
  have series:=interpolator_plans (double_frobenius one hd A size)
    (mapNodes constants (nodes one hd (by decide : 1<2))) (scaledNode one hd 2 d) H L k room large
  change chart one hd (by decide : 1<2) d k=trace (plans H 0 L) (fun w=>if ThakurVisibility.BinaryChart.mass w=k then amplitude c 0 w else 0) at series
  rw [series,←trace_mul]
  apply trace_reduce;intro w h
  obtain ⟨sw,law⟩:=plan_legal h
  have av:=accounted d 0 v opt.legal
  rw [mv] at av
  by_cases e:ThakurVisibility.BinaryChart.mass w=k
  · have aw:=accounted d 0 w law
    rw [e] at aw
    have lower:=opt.least w (sw.trans len.symm) law (e.trans mv.symm)
    have hdiff : gamma 2 d*k-expense d 0 v=(expense d 0 w-expense d 0 v)+denominatorOrder d 0 w:=by omega
    have r:=(x_red one hd (expense d 0 w-expense d 0 v)).mul one hd (normalized_row one hd d 0 w)
    rw [←mul_assoc,Lift,←constants.mul,←x_add,←hdiff] at r
    by_cases eq:expense d 0 w=expense d 0 v
    · simp only [e,eq,true_and,if_true,Nat.sub_self,one_mul] at r ⊢
      exact r
    · have p : expense d 0 w-expense d 0 v≠0 := by omega
      simp only [e,eq,true_and,if_true,if_false,if_neg p,zero_mul] at r ⊢
      exact r
  · simp only [e,false_and,if_false,mul_zero];exact Reduction.zero one hd

end MZV.ThakurGauss.BinaryFactors
