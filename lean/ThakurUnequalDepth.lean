import ThakurUnequalCap
import CarlitzCanonicalPeriodComparison
import CarlitzCanonicalAdjacent
import SheatsTheorem

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra WordCuts GeneralGrowth

variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K)
variable {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
include size hq hp one hd

omit one hd in
private theorem minimum_exists : FiniteUniqueMinimum p A.elems.length := by
  have hf : 0<f := by apply Nat.pos_of_ne_zero;intro e;rw [size,e,Nat.pow_zero] at hq;omega
  rw [size];exact SheatsExchange.finite_unique_minimum hp.1 hf

omit size hq hp one hd in
private theorem packet_even {p q s : Nat} (ks : List Nat) (j : Nat) (ok : admissible p q s ks) :
    q-1∣offsetCost j ks := by
  induction ks generalizing j s with
  | nil=>exact Nat.dvd_zero _
  | cons k ks ih=>exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ok.1.2 _) (ih _ ok.2.2)

/-- Every concrete power-sum order is its homogeneous degree plus a
nonnegative multiple of the finite-field multiplicative order. -/
theorem degree_order_residue {s : Nat} (ps : 0<s) (d : Nat) :
    ∃ k,degreeOrder A one hd s d=d*s+(A.elems.length-1)*k := by
  have ch:=characteristic_of_prime_power A one hd hp size
  obtain ⟨ks,H⟩:=least_from_finite hp.1 ps (minimum_exists A hp size hq)
    (has_admissible A hp.1 hq ch one hd s d ps)
  obtain ⟨k,eq⟩:=packet_even ks 0 H.good
  exact ⟨k,(unique_order (degreeOrder_spec A one hd ps d) (order_from_least A hp.1 hq ch one hd ps H)).trans (congrArg (d*s+·) eq)⟩

omit size hq hp one hd in
private theorem even_sum {e : Nat} {U : Word} (ev : ∀i∈U,e∣i) : e∣U.sum := by
  induction U with
  | nil=>exact Nat.dvd_zero _
  | cons b I ih=>exact Nat.dvd_add (ev b (by simp)) (ih (fun j hj=>ev j (List.mem_cons_of_mem b hj)))

theorem staircase_even {U : Word} (pos : Positive U) (ev : ∀i∈U,A.elems.length-1∣i) :
    A.elems.length-1∣minChainOrder (degreeOrder A one hd) U := by
  induction U with
  | nil=>exact Nat.dvd_zero _
  | cons a I ih=>
    obtain ⟨k,ord⟩:=degree_order_residue one hd A hp size hq (pos a (List.mem_cons_self ..)) I.length
    change _∣degreeOrder A one hd a I.length+_
    rw [ord]
    exact Nat.dvd_add (Nat.dvd_add (Nat.dvd_mul_left_of_dvd (ev a (by simp)) _) (Nat.dvd_mul_right _ _))
      (ih (fun j hj=>pos j (List.mem_cons_of_mem a hj)) (fun j hj=>ev j (List.mem_cons_of_mem a hj)))

/-- For arbitrary adjacent even tails, the first strict period already
forces both heads to be even, without any assumption on their digits. -/
theorem adjacent_heads_even {a b : Nat} {I J : Word} (pa : 0<a) (pb : 0<b)
    (pi : Positive I) (pj : Positive J) (ei : ∀x∈I,A.elems.length-1∣x)
    (ej : ∀x∈J,A.elems.length-1∣x) (len : J.length=I.length+1) (wt : a+I.sum=b+J.sum)
    {c : K} (nz : c≠0)
    (line : Carlitz.Analytic.Jets.PeriodLine A.elems.length (a+I.sum) (strictResidual A a b I J c)) :
    A.elems.length-1∣a ∧ A.elems.length-1∣b := by
  let e:=A.elems.length-1
  let v:=degreeOrder A one hd
  have es : e∣I.sum := even_sum ei
  have et : e∣J.sum := even_sum ej
  rcases line with z|⟨yes,_⟩
  · have pos (x : Nat) (U : Word) (px : 0<x) (pu : Positive U) : Positive (x::U) := by
      intro y hy;rcases List.mem_cons.mp hy with h|h
      · exact h ▸ px
      · exact pu y h
    have grow:=SheatsExchange.degree_growth A hp size hq one hd
    have os:=zeta_order A one hd grow _ (by simp) (pos _ _ pa pi)
    have ot:=zeta_order A one hd grow _ (by simp) (pos _ _ pb pj)
    have ze : zeta A (a::I)=Lift c*zeta A (b::J) := by
      change zeta A (a::I)-Lift c*zeta A (b::J)=0 at z
      rw [←sub_plus (zeta A (a::I)) (Lift c*zeta A (b::J)),z,zero_add]
    have scaled : zeta A (a::I)=scale c (zeta A (b::J)) := by
      rw [ze];apply Series.ext;funext n;exact lift_coeff c _ n
    have ord:=order_eq_of_scaled hd nz os ot scaled
    obtain ⟨r,rp⟩:=degree_order_residue one hd A hp size hq pa I.length
    obtain ⟨s,sp⟩:=degree_order_residue one hd A hp size hq pb J.length
    change v a I.length+minChainOrder v I=v b J.length+minChainOrder v J at ord
    change v a I.length=I.length*a+e*r at rp
    change v b J.length=J.length*b+e*s at sp
    rw [rp,sp,len,Nat.succ_mul] at ord
    have ww:=congrArg (I.length*·) wt
    simp only [Nat.mul_add] at ww
    let u:=e*r+minChainOrder v I
    let w:=e*s+minChainOrder v J
    have du : e∣u:=Nat.dvd_add (Nat.dvd_mul_right _ _) (staircase_even one hd A hp size hq pi ei)
    have dw : e∣w:=Nat.dvd_add (Nat.dvd_mul_right _ _) (staircase_even one hd A hp size hq pj ej)
    have eq : b+(w+I.length*I.sum)=u+I.length*J.sum := by dsimp [w,u];omega
    have bk : e∣b := (Nat.dvd_add_iff_left (Nat.dvd_add dw (Nat.dvd_mul_left_of_dvd es _))).mpr
      (eq ▸ Nat.dvd_add du (Nat.dvd_mul_left_of_dvd et _))
    exact ⟨(Nat.dvd_add_iff_left es).mpr (wt ▸ Nat.dvd_add bk et),bk⟩
  · exact ⟨(Nat.dvd_add_iff_left es).mpr yes,(Nat.dvd_add_iff_left et).mpr (wt ▸ yes)⟩

end MZV.ThakurGauss
