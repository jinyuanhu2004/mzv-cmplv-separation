import ThakurCriticalWidth
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

theorem chart_dilation {q : Nat} (hq : 1<q) (y : R) (k : Nat) :
    (dilate y).cast (interpolator (mapNodes constants (nodes one hd hq)) (X 1) k)=
      interpolator (mapNodes constants (nodes one hd hq)) (monomial 1 y) k := by
  rw [map_interpolator]
  congr 1
  · cases nodes one hd hq with
    | mk t iv u =>
      have keep (z : R) : (dilate y).cast (constants.cast z)=constants.cast z := dilate_lift ..
      simp only [mapNodes,keep]
  · apply Series.ext;funext i
    change powK y i*(if i=1 then 1 else 0)=if i=1 then y else 0
    by_cases eq : i=1
    · rw [eq,if_pos rfl,powK,powK,mul_one,mul_one,if_pos rfl]
    · rw [if_neg eq,mul_zero,if_neg eq]

theorem chart_coeff {q : Nat} (hq : 1<q) (d k i : Nat) :
    (chart one hd hq d k).coeff i=powK (iterate q θ d) i*
      (interpolator (mapNodes constants (nodes one hd hq)) (X 1) k).coeff i := by
  unfold chart scaledNode
  rw [←chart_dilation one hd hq (iterate q θ d) k];rfl

theorem positive_chart_coeff {q : Nat} (hq : 1<q) (d k i : Nat) :
    (chart one hd hq d k).coeff i=powK θ ((q^d-1)*i)*(chart one hd hq 0 k).coeff i := by
  rw [chart_coeff,chart_coeff,iterate_power,pow_iters]
  change powK θ (q^d*i)*_=powK θ ((q^d-1)*i)*(powK θ i*_)
  rw [←mul_assoc,←FieldMoments.pow_add]
  have pos:=Nat.pow_pos (n:=d) (show 0<q by omega)
  rw [←Nat.succ_mul,show (q^d-1).succ=q^d by omega]

theorem chart_degree_bound {q : Nat} (hq : 1<q) (d k : Nat) :
    Bounded (chart one hd hq d k) (q*k/(q-1)) := by
  intro i hi;rw [chart_coeff,(interpolator_bounded hq (nodes one hd hq) k) i hi,mul_zero]

theorem chart_index_lower {q : Nat} (hq : 1<q) (d k i : Nat) :
    Lower one hd ((chart one hd hq d k).coeff i) (-(((q^d-1)*i:Nat):Int)) := by
  rw [positive_chart_coeff]
  have v := theta_power_order one hd ((q^d-1)*i)
  have sc : Lower one hd (powK θ ((q^d-1)*i)) _ := Or.inr ⟨_,v,Int.le_refl _⟩
  simpa only [Int.add_zero] using sc.mul one hd ((origin_integral one hd hq k) i)

private theorem degree_times {q a u : Nat} (hq : 1<q) (d : Nat) (eu : (q-1)*u=q*a) :
    ellDegree q d*a=(q^d-1)*u := by
  have cost:=ell_cost hq d
  have pos:=Nat.pow_pos (n:=d) (show 0<q by omega)
  have e : (q-1)*ellDegree q d=q*(q^d-1) := by
    have s : q*(q^d-1)+q=q*q^d := by rw [←Nat.mul_succ,show (q^d-1).succ=q^d by omega]
    omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<q-1)
  rw [←Nat.mul_assoc,e,Nat.mul_left_comm (q-1) (q^d-1),eu,Nat.mul_comm q (q^d-1),Nat.mul_assoc]

/-- A leading head correction with prescribed root multiplicity m at one
obeys the exact critical width bound at rank d, over every finite field. -/
theorem critical_head_width (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (d k u m : Nat) (eu : (A.elems.length-1)*u=A.elems.length*(k+1)) :
    let q := A.elems.length
    let v : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)
    ∀lam : R,FractionOrder hd lam v →
    (∃T : Series R, ∃b, Bounded T b ∧ AgreeAt one hd
      (monomial u lam-chart one hd hq d k) (powK (nodeFactor 1 (1:R)) m*T) v) →
      (q^d-1)*m≤degreeOrder A one hd (k+1) d := by
  dsimp only
  let q := A.elems.length
  let head:=chart one hd hq d k
  let v : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)
  intro lam lamv root
  obtain ⟨T,b,bt,close⟩:=root
  let F:=monomial u lam-head
  have low:=all_charts one hd A hp size hq d k
  have hb : q*k/(q-1)<u := by
    have lt : q*k<(q-1)*u := by dsimp only [q];rw [eu,Nat.mul_succ];omega
    exact (Nat.div_lt_iff_lt_mul (by dsimp [q];omega)).mpr (by simpa [Nat.mul_comm] using lt)
  have top : head.coeff u=0 := chart_degree_bound one hd hq d k u hb
  have fu : F.coeff u=lam := by change (if u=u then lam else 0)-head.coeff u=lam;rw [if_pos rfl,top,sub_eq_add_neg,neg_zero,add_zero]
  have lc : LeastChart one hd F v := ⟨chart_add one hd (chart_monomial one hd lamv u) (chart_neg one hd low),u,fu ▸ lamv⟩
  obtain ⟨l,r,ol,orr,width⟩:=multiplicity_width one hd lc bt close
  have ub : r≤u := by
    by_cases ru : r≤u
    · exact ru
    · have zr:=chart_degree_bound one hd hq d k r (by change q*k/(q-1)<r;omega)
      apply False.elim (fracOrder_nonzero one hd orr ?_)
      change (if r=u then lam else 0)-head.coeff r=0
      rw [if_neg (by omega),show head.coeff r=0 from zr,sub_eq_add_neg,add_neg]
  have D:=degree_times (q:=q) hq d eu
  have lb : (q^d-1)*u≤degreeOrder A one hd (k+1) d+(q^d-1)*l := by
    by_cases e : l=u
    · subst l;omega
    · have left : F.coeff l= -head.coeff l := by
        change (if l=u then lam else 0)-_=_
        rw [if_neg e,sub_eq_add_neg,zero_add]
      rw [left] at ol
      have o := exact_le_lower one hd ol ((chart_index_lower one hd hq d k l).neg one hd)
      change (-(((q^d-1)*l:Nat):Int))≤(degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat) at o
      rw [D] at o;omega
  have combine := Nat.mul_le_mul_left (q^d-1) (Nat.le_trans width ub)
  rw [Nat.mul_add] at combine
  change (q^d-1)*m≤degreeOrder A one hd (k+1) d
  omega

end MZV.ThakurGauss
