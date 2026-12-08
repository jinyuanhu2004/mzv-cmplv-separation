import ThakurGaussCharts

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open ValueAlgebra CarlitzInterpolation CarlitzInterpolationAmbient PacketCoefficients
variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

noncomputable def chart {q : Nat} (hq : 1<q) (d k : Nat) : Series (Coefficient one hd) :=
  interpolator (mapNodes constants (nodes one hd hq)) (scaledNode one hd q d) k

theorem chart_sum {M : Nat} {v : Int} (g : Nat→Series (Coefficient one hd))
    (bound : ∀i,i<M → ChartBound one hd (g i) v) : ChartBound one hd (degreeSum g M) v := by
  induction M with
  | zero => exact fun _=>Or.inl rfl
  | succ m ih => exact chart_add one hd (ih (fun i hi=>bound i (by omega))) (bound m (by omega))

theorem baseline {q : Nat} (hq : 1<q) (d k : Nat) :
    ChartBound one hd (chart one hd hq d k) (-(gamma q d*k:Nat)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [chart,interpolator]
    by_cases e : k=0
    · rw [if_pos e,e,Nat.mul_zero];exact chart_monomial one hd (fracOrder_one one hd) 0
    · rw [if_neg e];apply chart_sum;intro i _
      by_cases ci : 0<q^i ∧ q^i≤k
      · rw [dif_pos ci]
        have low := chart_mul one hd (chart_g_bound one hd hq d i) (ih (k-q^i) (by omega))
        apply chart_mono one hd low
        have slope := normalized_g_cost hq d i
        have j : q^i+(k-q^i)=k := by omega
        have mass := congrArg (gamma q d*·) j
        dsimp only at mass
        rw [Nat.mul_add,Nat.mul_comm (gamma q d) (q^i)] at mass
        omega
      · rw [dif_neg ci];exact fun _=>Or.inl rfl

theorem origin_integral {q : Nat} (hq : 1<q) (k : Nat) : ChartBound one hd (chart one hd hq 0 k) 0 := by
  simpa [gamma] using baseline one hd hq 0 k

/-- At the first positive Frobenius chart the ordinary upper bound for
the θ-Gauss degree of P_a is (q−1)(a−1). -/
theorem first_basic {q : Nat} (hq : 1<q) (k : Nat) : ChartBound one hd (chart one hd hq 1 k) (-((q-1)*k:Nat)) := by
  simpa [gamma] using baseline one hd hq 1 k

end MZV.ThakurGauss
