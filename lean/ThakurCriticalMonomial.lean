import ThakurCriticalGauge
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

private theorem negsum {T : Type v} [CutoffRing T] (a b : T) : -(a+b)= -a+ -b := by
  letI : Std.Associative (fun x y : T=>x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : T=>x+y) := ⟨add_comm⟩
  symm;apply neg_unique
  calc _ = (-a+a)+(-b+b) := by ac_rfl
       _ = _ := by rw [left_neg,left_neg,add_zero]

theorem agree_trans {P F G : Series R} {v : Int} (a : AgreeAt one hd P F v) (b : AgreeAt one hd F G v) :
    AgreeAt one hd P G v := by
  intro i;change Lower one hd (P.coeff i-G.coeff i) _
  rw [←sub_chain (P.coeff i) (F.coeff i) (G.coeff i)]
  exact (a i).add one hd (b i)

theorem agree_sub {P F : Series R} {v : Int} (small : ChartBound one hd F (v+1)) :
    AgreeAt one hd (P-F) P v := by
  have e : P-F-P= -F := by rw [sub_eq_add_neg,sub_eq_add_neg,add_comm P,add_assoc,add_neg,add_zero]
  unfold AgreeAt;rw [e];exact chart_neg one hd small

theorem agree_add {P F : Series R} {v : Int} (small : ChartBound one hd F (v+1)) :
    AgreeAt one hd (P+F) P v := by
  have e : P+F-P=F := by rw [sub_eq_add_neg,add_comm P,add_assoc,add_neg,add_zero]
  unfold AgreeAt;rw [e];exact small

theorem monomial_from_eval (P : Polynomial.Poly R) (n : Nat) (c : R) {s : Int}
    (ev : FractionOrder hd ((Polynomial.evaluate (1:R)).cast P) s)
    (close : AgreeAt one hd P.val (monomial n c) s) : FractionOrder hd c s := by
  let E:=Polynomial.evaluate (1:R)
  let M:=monoPoly one hd n c
  have h:=value_one_bound one hd (P-M) close
  change Lower one hd (E.cast (P-M)) _ at h
  rw [map_sub,mono_eval_one] at h
  have ex:=lower_sub one hd ev h (by omega : s<s+1)
  have e : E.cast P-(E.cast P-c)=c := by rw [sub_eq_add_neg,sub_eq_add_neg,negsum,negneg,←add_assoc,add_neg,zero_add]
  rwa [e] at ex

/-- Across a positive Frobenius chart, strict and inclusive cutoffs
both have monomial initial polynomial when the forcing has a higher
order than the value at the strict specialization. -/
theorem gauge_monomial {q Q w k : Nat} (hq : 1<q) (hQ : 1<Q) (wk : w=(q-1)*k)
    (g F : Polynomial.Poly R) (bg : Bounded g.val k)
    (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val) (s : Int) :
    let y:=powK θ Q
    let G:=strictPolynomial one hd w g
    FractionOrder hd ((Polynomial.evaluate y).cast G) s → ChartBound one hd ((dilate y).cast F.val) (s+1) →
    ∃c, FractionOrder hd c s ∧
      AgreeAt one hd ((dilate y).cast G.val) (monomial (q*k) c) s ∧
      AgreeAt one hd ((dilate y).cast (spread q g.val)) (monomial (q*k) c) s := by
  dsimp only
  let y:=powK θ Q
  let G:=strictPolynomial one hd w g
  intro val force
  have bounds:=gauge_level one hd hq hQ wk g F bg eq s (Or.inr ⟨s,val,Int.le_refl _⟩)
      (chart_mono one hd force (by omega))
  let c:=powK y (q*k)*g.val.coeff k
  let M:=monomial (q*k) c
  have close : AgreeAt one hd ((dilate y).cast G.val) M s :=
    agree_trans one hd bounds.2 (agree_sub one hd force)
  have ev : FractionOrder hd ((Polynomial.evaluate (1:R)).cast (scaledPoly one hd y G)) s := by
    rw [scaled_eval];exact val
  refine ⟨c,monomial_from_eval one hd (scaledPoly one hd y G) _ _ ev close,close,?_⟩
  have e : (dilate y).cast (spread q g.val)=(dilate y).cast G.val+(dilate y).cast F.val := by
    rw [eq,(dilate _).add];change _=(dilate y).cast (strictPolynomial one hd w g).val+_;rw [strict_series]
  rw [e];exact agree_trans one hd (agree_add one hd force) close

end MZV.ThakurGauss
