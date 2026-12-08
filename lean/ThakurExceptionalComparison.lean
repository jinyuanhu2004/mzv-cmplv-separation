import ThakurExceptionalCoefficients
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "I" => incl one hd
local notation "S" => Series K
local instance : CutoffRing R := ambientRing one hd

/-- The first Taylor coefficients of two genuine tail numerators must
agree through every degree below the positive chart level. -/
theorem strict_jet_agreement_head (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (a b t u v B:Nat) (U V:Word) (nu:U≠[]) (nv:V≠[]) (P Q:Poly R)
    (rp:Represents one hd hq t (fun n=>cutoff (powerSum A) n U) P)
    (rq:Represents one hd hq u (fun n=>cutoff (powerSum A) n V) Q)
    (wt:a+1+t=b+1+u) (above:v<a+1+t)
    (bp:ChartBound one hd ((dilate (powK θ A.elems.length)).cast ((headPoly one hd hq a).val*P.val)) ((B:Int)-(A.elems.length*(a+1+t):Nat)))
    (bq:ChartBound one hd ((dilate (powK θ A.elems.length)).cast ((headPoly one hd hq b).val*Q.val)) ((B:Int)-(A.elems.length*(b+1+u):Nat)))
    (J1 J2:S) (ep:((firstChart one hd).cast (headPoly one hd hq a*P)).coeff v=(I).cast J1)
    (eq:((firstChart one hd).cast (headPoly one hd hq b*Q)).coeff v=(I).cast J2)
    (lam:K) (nz:lam≠0)
    (line:Analytic.Jets.PeriodLine A.elems.length (a+1+t) (strictResidual A (a+1) (b+1) U V lam)) :
    ∀i,i<B→J1.coeff i=lam*J2.coeff i := by
  let q:=A.elems.length;let w:=a+1+t;let z:=(base one hd).cast lam;let D:=dilate (powK θ q)
  let H1:=headPoly one hd hq a;let H2:=headPoly one hd hq b;let F:=H1*P-Polynomial.consts.cast z*(H2*Q)
  obtain ⟨g,zero⟩:=strict_difference_gauge one hd A hp size hq a b U V lam P Q rp rq wt line
  have l1:=bp;have l2:=bq
  rw [←wt] at l2
  have lz:=chart_mul one hd (chart_monomial one hd (constant_order one hd nz) 0) l2
  rw [Int.zero_add] at lz
  have forcing:ChartBound one hd (D.cast F.val) ((B:Int)-(q*w:Nat)):=by
    change ChartBound one hd (D.cast ((H1.val*P.val)-Lift z*(H2.val*Q.val))) _
    rw [map_sub,D.mul (Lift z),show D.cast (Lift z)=Lift z from dilate_lift ..,sub_eq_add_neg]
    exact chart_add one hd l1 (chart_neg one hd lz)
  have jet:=nested_from_gauge one hd hq (by omega:0<w) F g (zero nu nv) (B:Int) forcing v above
  let E:=firstChart one hd
  change Lower one hd ((E.cast (H1*P-Polynomial.consts.cast z*(H2*Q))).coeff v) _ at jet
  rw [map_sub,E.mul (Polynomial.consts.cast z),origin_scalar] at jet
  change Lower one hd ((E.cast (H1*P)).coeff v-(Lift z*E.cast (H2*Q)).coeff v) _ at jet
  rw [lift_coeff,ep,eq] at jet
  change Lower one hd ((I).cast J1-(I).cast (Lift lam)*(I).cast J2) _ at jet
  rw [←(I).mul,←map_sub] at jet
  intro i lt
  by_cases e:(J1-Lift lam*J2).coeff i=0
  · change J1.coeff i-(Lift lam*J2).coeff i=0 at e
    rw [lift_coeff] at e;rw [←sub_plus (J1.coeff i) (lam*J2.coeff i),e,zero_add]
  · have le:=embedded_lower_bound one hd _ e jet;omega

theorem strict_jet_agreement (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (a b t u v B:Nat) (U V:Word) (nu:U≠[]) (nv:V≠[]) (P Q:Poly R)
    (rp:Represents one hd hq t (fun n=>cutoff (powerSum A) n U) P)
    (rq:Represents one hd hq u (fun n=>cutoff (powerSum A) n V) Q)
    (wt:a+1+t=b+1+u) (above:v<a+1+t)
    (bp:ChartBound one hd ((dilate (powK θ A.elems.length)).cast P.val) ((B:Int)-(A.elems.length*t:Nat)))
    (bq:ChartBound one hd ((dilate (powK θ A.elems.length)).cast Q.val) ((B:Int)-(A.elems.length*u:Nat)))
    (J1 J2:S) (ep:((firstChart one hd).cast (headPoly one hd hq a*P)).coeff v=(I).cast J1)
    (eq:((firstChart one hd).cast (headPoly one hd hq b*Q)).coeff v=(I).cast J2)
    (lam:K) (nz:lam≠0)
    (line:Analytic.Jets.PeriodLine A.elems.length (a+1+t) (strictResidual A (a+1) (b+1) U V lam)) :
    ∀i,i<B→J1.coeff i=lam*J2.coeff i := by
  let q:=A.elems.length;let D:=dilate (powK θ q)
  have low (j s:Nat) (T:Poly R) (bd:ChartBound one hd (D.cast T.val) ((B:Int)-(q*s:Nat))) :
      ChartBound one hd (D.cast ((headPoly one hd hq j).val*T.val)) ((B:Int)-(q*(j+1+s):Nat)) := by
    rw [D.mul];apply chart_mono one hd (chart_mul one hd (head_first_bound one hd A hp size hq j) bd)
    dsimp only [q];rw [Nat.mul_add];omega
  exact strict_jet_agreement_head one hd A hp size hq a b t u v B U V nu nv P Q rp rq wt above (low a t P bp) (low b u Q bq) J1 J2 ep eq lam nz line

include one in
/-- Only the exponents below B matter for detecting the difference between
the exceptional and canonical first jets. -/
theorem exceptional_vs_canonical {B D v g h:Nat} (pd:0<D) (db:D<B) (gd:g<D)
    (gv:B≤v-g) (hv:B≤v-h) (tw:B≤2*(B-g)) (sum:B≤B-D+(B-g)) (lam:K)
    (matchJet:∀i,i<B→(exceptionalCoefficient (K:=K) B D v g).coeff i=lam*(reciprocalGap (K:=K) (v-h)).coeff i) :
    False := by
  have hd0:0<B-D:=by omega
  have en:=matchJet (B-D) (by omega)
  rw [exceptional_low gd db gv tw sum hd0 (by omega),if_neg (show B-D≠B-g by omega),if_pos rfl] at en
  change (0:K)-1=lam*(if v-h∣B-D then 1 else 0) at en
  rw [if_neg (fun d=>by have:=Nat.le_of_dvd hd0 d;omega),mul_zero,sub_eq_add_neg,zero_add] at en
  exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg en).trans neg_zero))

include one in
theorem exceptional_vs_exceptional {B D v g h:Nat} (db:D<B) (gd:g<D) (hd':h<D)
    (gv:B≤v-g) (hv:B≤v-h) (tw:B≤2*(B-g)) (tw':B≤2*(B-h))
    (sum:B≤B-D+(B-g)) (sum':B≤B-D+(B-h)) (gp:0<g) (hp':0<h) (lam:K)
    (matchJet:∀i,i<B→(exceptionalCoefficient (K:=K) B D v g).coeff i=lam*(exceptionalCoefficient (K:=K) B D v h).coeff i) :
    g=h := by
  have zero:=matchJet 0 (by omega)
  rw [exceptional_at_zero db,exceptional_at_zero db,mul_one] at zero
  subst lam
  by_cases eq:g=h
  · exact eq
  have n:=matchJet (B-g) (by omega)
  rw [one_mul,exceptional_low gd db gv tw sum (by omega) (by omega),exceptional_low hd' db hv tw' sum' (by omega) (by omega),
    if_pos rfl,if_neg (show B-g≠B-h by omega),if_neg (show B-g≠B-D by omega)] at n
  rw [sub_eq_add_neg,sub_eq_add_neg,neg_zero,add_zero,add_zero] at n
  exact False.elim (one n)

end MZV.ThakurGauss
