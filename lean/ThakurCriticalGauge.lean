import ThakurCriticalShift
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

private theorem lower_mono_poly {u : Nat} {c : R} {v : Int} (lo : Lower one hd c v) :
    ChartBound one hd (monomial u c) v := by
  intro i;change Lower one hd (if i=u then c else 0) v
  split
  · exact lo
  · exact Or.inl rfl

private theorem negate_sum {T : Type v} [CutoffRing T] (a b : T) : -(a+b)= -a+ -b := by
  letI : Std.Associative (fun x y : T=>x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : T=>x+y) := ⟨add_comm⟩
  symm;apply neg_unique
  calc _ = (-a+a)+(-b+b) := by ac_rfl
       _ = _ := by rw [left_neg,left_neg,add_zero]

private theorem diff_twice {T : Type v} [CutoffRing T] (a b : T) : a-(a-b)=b := by
  rw [sub_eq_add_neg,sub_eq_add_neg,negate_sum,negneg,←add_assoc,add_neg,zero_add]

private theorem unbias {T : Type v} [CutoffRing T] (a b c : T) : a-(c-b)=a+b-c := by
  rw [sub_eq_add_neg,sub_eq_add_neg,negate_sum,negneg,sub_eq_add_neg,add_comm (-c),add_assoc]

/-- A single monomial which agrees in the leading layer with P+F
is controlled by evaluation at X=1 if P(1) and F are small. -/
private theorem between (P F : Polynomial.Poly R) (u : Nat) (c : R) {β : Int}
    (p : Lower one hd ((Polynomial.evaluate (1:R)).cast P) β) (f : ChartBound one hd F.val β)
    (rest : ChartBound one hd (P.val+F.val-monomial u c) β) : ChartBound one hd P.val β := by
  let E:=Polynomial.evaluate (1:R)
  let M:=monoPoly one hd u c
  let T:=P+F-M
  have v:=value_one_bound one hd T rest
  change Lower one hd (E.cast (P+F-M)) β at v
  rw [map_sub,E.add,mono_eval_one] at v
  have cf:=value_one_bound one hd F f
  have cl:=((p.add one hd cf).add one hd (v.neg one hd))
  change Lower one hd ((E.cast P+E.cast F)-(E.cast P+E.cast F-c)) β at cl
  rw [diff_twice] at cl
  have pre:=chart_add one hd rest (lower_mono_poly one hd (u:=u) cl)
  rw [sub_plus] at pre
  have h:=chart_add one hd pre (chart_neg one hd f)
  change ChartBound one hd (P.val+F.val-F.val) β at h
  rw [sub_eq_add_neg,add_assoc,add_neg,add_zero] at h;exact h

/-- The strict numerator attached to the ordinary gauge g. -/
def strictPolynomial (w : Nat) (g : Polynomial.Poly R) : Polynomial.Poly R :=
  powK (Polynomial.consts.cast θ-Polynomial.Z) w*g

theorem strict_series (w : Nat) (g : Polynomial.Poly R) :
    (strictPolynomial one hd w g).val=powK (nodeFactor 1 θ) w*g.val := by
  change (@Polynomial.incl R _).cast (strictPolynomial one hd w g)=_
  rw [strictPolynomial,Polynomial.incl.mul,Polynomial.incl.pow];rfl

/-- Positive-chart leading terms of an ordinary strict gauge. The two
thresholds concern the actual forcing polynomial and its strict cutoff
evaluated at the same node. -/
theorem gauge_level_pos_le {q Q w k : Nat} (hq : 1<q) (hQ : 0<Q) (wk : (q-1)*k≤w)
    (g F : Polynomial.Poly R) (bg : Bounded g.val k)
    (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (s : Int) :
    let y:=powK θ Q
    let G:=strictPolynomial one hd w g
    let M:=monomial (q*k) (powK y (q*k)*g.val.coeff k)
    Lower one hd ((Polynomial.evaluate y).cast G) s → ChartBound one hd ((dilate y).cast F.val) s →
    ChartBound one hd ((dilate y).cast G.val) s ∧ AgreeAt one hd ((dilate y).cast G.val)
      (M-(dilate y).cast F.val) s := by
  dsimp only
  let y:=powK θ Q
  let D:=dilate y
  let G:=strictPolynomial one hd w g
  let P:=scaledPoly one hd y G
  let B:=scaledPoly one hd y F
  let u:=q*k
  let c:=powK y u*g.val.coeff k
  intro node force
  have actual : Lower one hd ((Polynomial.evaluate (1:R)).cast P) s := by
    rw [scaled_eval];exact node
  have identity : D.cast (spread q g.val)=P.val+B.val := by
    rw [eq,D.add];change _=D.cast G.val+D.cast F.val;rw [strict_series]
  have small {v : Int} (gB : ChartBound one hd (D.cast g.val) v) :
      ChartBound one hd (P.val+B.val-monomial u c) (v-(Q*w:Nat)+1) := by
    rw [←identity];apply chart_mono one hd (shift_remainder_pos one hd hq hQ (w:=(q-1)*k) rfl g.val bg gB)
    have le:=Nat.mul_le_mul_left Q wk;omega
  have gh : ChartBound one hd (D.cast g.val) (s+(Q*w:Nat)) := by
    by_cases zero : D.cast g.val=0
    · rw [zero];exact fun _=>Or.inl rfl
    · obtain ⟨v,gv⟩:=least_chart_exists one hd (F:=(D.cast g.val)) (m:=k)
        (fun i hi=>by change powK y i*g.val.coeff i=0;rw [bg i hi,mul_zero]) zero
      apply chart_mono one hd gv.bound
      by_cases ok : s+(Q*w:Nat)≤v
      · exact ok
      · have gl:=least_strict_chart_pos one hd (w:=w) hQ gv
        have rem:=small gv.bound
        have hb:=between one hd P B u c (actual.mono one hd (by omega : v-(Q*w:Nat)+1≤s))
          (chart_mono one hd force (by omega)) rem
        obtain ⟨j,ord⟩:=gl.attained
        rw [←strict_series one hd w g] at ord
        have imp:=exact_le_lower one hd ord (hb j)
        omega
  have rem:=small gh
  rw [Int.add_sub_cancel] at rem
  have pb:=between one hd P B u c actual force (chart_mono one hd rem (by omega))
  refine ⟨pb,?_⟩
  change ChartBound one hd (P.val-(monomial u c-B.val)) (s+1)
  rw [unbias];exact rem

theorem gauge_level_pos {q Q w k : Nat} (hq : 1<q) (hQ : 0<Q) (wk : w=(q-1)*k)
    (g F : Polynomial.Poly R) (bg : Bounded g.val k)
    (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (s : Int) :
    let y:=powK θ Q
    let G:=strictPolynomial one hd w g
    let M:=monomial (q*k) (powK y (q*k)*g.val.coeff k)
    Lower one hd ((Polynomial.evaluate y).cast G) s → ChartBound one hd ((dilate y).cast F.val) s →
    ChartBound one hd ((dilate y).cast G.val) s ∧ AgreeAt one hd ((dilate y).cast G.val)
      (M-(dilate y).cast F.val) s :=
  gauge_level_pos_le one hd hq hQ (Nat.le_of_eq wk.symm) g F bg eq s

theorem gauge_level {q Q w k : Nat} (hq : 1<q) (hQ : 1<Q) (wk : w=(q-1)*k)
    (g F : Polynomial.Poly R) (bg : Bounded g.val k)
    (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (s : Int) :
    let y:=powK θ Q
    let G:=strictPolynomial one hd w g
    let M:=monomial (q*k) (powK y (q*k)*g.val.coeff k)
    Lower one hd ((Polynomial.evaluate y).cast G) s → ChartBound one hd ((dilate y).cast F.val) s →
    ChartBound one hd ((dilate y).cast G.val) s ∧ AgreeAt one hd ((dilate y).cast G.val)
      (M-(dilate y).cast F.val) s :=
  gauge_level_pos one hd hq (by omega) wk g F bg eq s

end MZV.ThakurGauss
