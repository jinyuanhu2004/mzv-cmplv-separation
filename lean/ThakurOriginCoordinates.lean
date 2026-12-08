import ThakurOriginSingleton
import ThakurCriticalPeriods

/-! Taylor coordinates at the origin chart y=θ(1−Y). Polynomial
substitution preserves the valuation bound of every coefficient. -/
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {S : Type u} [CutoffRing S] {L : Type v} [CutoffRing L] {T : Type w} [CutoffRing T]

noncomputable def substitute (f : ScalarMap S L) (y : L) : ScalarMap (Poly S) L :=
  comp (Polynomial.evaluate y) (coefficientMap f)

theorem subst_const (f : ScalarMap S L) (y : L) (c : S) :
    (substitute f y).cast (Polynomial.consts.cast c)=f.cast c := by
  change (Polynomial.evaluate y).cast ((coefficientMap f).cast (Polynomial.consts.cast c))=_
  have eq : (coefficientMap f).cast (Polynomial.consts.cast c)=Polynomial.consts.cast (f.cast c) :=
    Subtype.ext (BaseChange.mono f 0 c)
  rw [eq,Polynomial.eval_const]
theorem subst_Z (f : ScalarMap S L) (y : L) : (substitute f y).cast Polynomial.Z=y := by
  change (Polynomial.evaluate y).cast ((coefficientMap f).cast Polynomial.Z)=_
  rw [coefficientMap_Z,Polynomial.eval_Z]

private def polyTail (P : Poly S) {b : Nat} (bd : Bounded P.val (b+1)) : Poly S :=
  ⟨⟨fun i=>P.val.coeff (i+1)⟩,b,fun i hi=>bd _ (by omega)⟩
private theorem poly_split (P : Poly S) {b : Nat} (bd : Bounded P.val (b+1)) :
    P=Polynomial.consts.cast (P.val.coeff 0)+Polynomial.Z*polyTail P bd := by
  apply Subtype.ext;apply Series.ext;funext i
  change P.val.coeff i=(Lift _).coeff i+(X 1*(polyTail P bd).val).coeff i
  rw [monomial_mul_coeff];cases i with
  | zero=>rw [if_neg (by decide),add_zero];rfl
  | succ i=>rw [if_pos (by omega),Nat.add_sub_cancel,one_mul];exact (zero_add _).symm

private theorem constant_of_bound (P : Poly S) (bd : Bounded P.val 0) :
    P=Polynomial.consts.cast (P.val.coeff 0) := by
  apply Subtype.ext;apply Series.ext;funext i
  cases i with
  | zero=>rfl
  | succ i=>exact bd _ (by omega)

theorem poly_maps_equal (f g : ScalarMap (Poly S) L)
    (c : ∀ a:S,f.cast (Polynomial.consts.cast a)=g.cast (Polynomial.consts.cast a))
    (z : f.cast Polynomial.Z=g.cast Polynomial.Z) (P : Poly S) : f.cast P=g.cast P := by
  obtain ⟨b,bd⟩:=P.property
  induction b generalizing P with
  | zero=>exact (congrArg f.cast (constant_of_bound P bd)).trans ((c _).trans (congrArg g.cast (constant_of_bound P bd)).symm)
  | succ b ih=>
    let t:=polyTail P bd
    have tb : Bounded t.val b:=fun i hi=>bd (i+1) (by omega)
    have step (V : ScalarMap (Poly S) L) : V.cast P=V.cast (Polynomial.consts.cast (P.val.coeff 0))+V.cast Polynomial.Z*V.cast t :=
      (congrArg V.cast (poly_split P bd)).trans (by rw [V.add,V.mul])
    rw [step f,step g,c,z,ih t tb]

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- Reflection on the chart, before inserting θ. -/
noncomputable def reflectPoly : ScalarMap (Poly R) (Series R) := substitute constants (nodeFactor 1 (1:R))

theorem reflection_bound (P : Poly R) {v : Int} (h : ChartBound one hd P.val v) :
    ChartBound one hd ((reflectPoly one hd).cast P) v := by
  let E:=reflectPoly one hd
  have Y : ChartBound one hd (nodeFactor 1 (1:R)) 0 :=
    (Reduction.sub one hd (Reduction.oneR one hd) (Reduction.scaleX one hd 1)).integral
  have cc (a : R) (al : Lower one hd a v) : ChartBound one hd (E.cast (Polynomial.consts.cast a)) v := by
    rw [show E.cast (Polynomial.consts.cast a)=Lift a from subst_const _ _ _]
    intro i;change Lower one hd (if i=0 then a else 0) v
    split
    · exact al
    · exact Or.inl rfl
  obtain ⟨b,bd⟩:=P.property
  induction b generalizing P with
  | zero => exact (congrArg (fun u=>ChartBound one hd (E.cast u) v) (constant_of_bound P bd)).mpr (cc _ (h 0))
  | succ b ih =>
    let t:=polyTail P bd
    have tb : Bounded t.val b:=fun i hi=>bd (i+1) (by omega)
    have th:=ih t (fun i=>h (i+1)) tb
    have step:=congrArg E.cast (poly_split P bd);rw [E.add,E.mul] at step
    change ChartBound one hd (E.cast P) v
    rw [step,show E.cast Polynomial.Z=nodeFactor 1 (1:R) from subst_Z ..]
    exact chart_add one hd (cc _ (h 0)) (by simpa only [Int.zero_add] using chart_mul one hd Y th)

theorem reflection_agrees (P Q : Poly R) {v : Int} (h : AgreeAt one hd P.val Q.val v) :
    AgreeAt one hd ((reflectPoly one hd).cast P) ((reflectPoly one hd).cast Q) v := by
  have t:=reflection_bound one hd (P-Q) h
  rw [map_sub] at t;exact t

/-- The change of coordinates Y ↦ 1−X promoted to a polynomial. -/
noncomputable def translatedPolynomial : ScalarMap (Poly K) (Poly R) :=
  substitute (comp Polynomial.consts (base one hd)) (lin (1:R))

theorem translatedPolynomial_val (P : Poly K) :
    ((translatedPolynomial one hd).cast P).val=(translated one hd).cast P := by
  apply poly_maps_equal (comp Polynomial.incl (translatedPolynomial one hd)) (translated one hd)
  · intro a;change Polynomial.incl.cast ((translatedPolynomial one hd).cast (Polynomial.consts.cast a))=
      (substitute (comp constants (base one hd)) _).cast (Polynomial.consts.cast a)
    rw [translatedPolynomial,subst_const,subst_const];rfl
  · change Polynomial.incl.cast ((translatedPolynomial one hd).cast Polynomial.Z)=_
    rw [translatedPolynomial,subst_Z,translated_X];exact lin_series _

theorem reflect_translated (P : Poly K) :
    (reflectPoly one hd).cast ((translatedPolynomial one hd).cast P)=(BaseChange.seriesMap (base one hd)).cast P.val := by
  apply poly_maps_equal (comp (reflectPoly one hd) (translatedPolynomial one hd))
    (comp (BaseChange.seriesMap (base one hd)) Polynomial.incl)
  · intro a;change (reflectPoly one hd).cast ((translatedPolynomial one hd).cast (Polynomial.consts.cast a))=_
    rw [translatedPolynomial,subst_const];change (reflectPoly one hd).cast (Polynomial.consts.cast ((base one hd).cast a))=_
    rw [reflectPoly,subst_const];exact (BaseChange.mono _ 0 a).symm
  · change (reflectPoly one hd).cast ((translatedPolynomial one hd).cast Polynomial.Z)=_
    rw [translatedPolynomial,subst_Z,lin,map_sub,reflectPoly,subst_const,subst_Z,constants.one]
    change 1-(1-X 1)=(BaseChange.seriesMap (base one hd)).cast (monomial 1 1)
    rw [BaseChange.mono,(base one hd).one]
    calc
      _ = ((1-X 1)+X 1)-(1-X 1) := congrArg (·-(1-X 1)) (sub_plus (1:Series R) (X 1)).symm
      _ = X 1 := by rw [sub_eq_add_neg,add_comm (1-X 1) (X 1),add_assoc,add_neg,add_zero]

def scaleMap (y : R) : ScalarMap (Poly R) (Poly R) where
  cast:=scaledPoly one hd y
  zero:=Subtype.ext (dilate y).zero
  one:=Subtype.ext (dilate y).one
  add P Q:=Subtype.ext ((dilate y).add P.val Q.val)
  mul P Q:=Subtype.ext ((dilate y).mul P.val Q.val)

/-- The actual numerator in Taylor coordinates about its first node. -/
noncomputable def firstChart : ScalarMap (Poly R) (Series R) :=
  comp (reflectPoly one hd) (scaleMap one hd θ)

theorem reflect_constant (P : Poly R) :
    ((reflectPoly one hd).cast P).coeff 0=(Polynomial.evaluate (1:R)).cast P := by
  apply poly_maps_equal (comp CarlitzPellarin.constantTerm (reflectPoly one hd)) (Polynomial.evaluate (1:R))
  · intro a;change ((reflectPoly one hd).cast (Polynomial.consts.cast a)).coeff 0=_
    rw [reflectPoly,subst_const,Polynomial.eval_const];rfl
  · change ((reflectPoly one hd).cast Polynomial.Z).coeff 0=_
    rw [reflectPoly,subst_Z,Polynomial.eval_Z]
    change (1:R)-0=1;rw [sub_eq_add_neg,neg_zero,add_zero]

theorem first_constant (P : Poly R) :
    ((firstChart one hd).cast P).coeff 0=(Polynomial.evaluate θ).cast P :=
  (reflect_constant one hd _).trans (scaled_eval one hd _ _)

theorem scale_const (y a : R) : (scaleMap one hd y).cast (Polynomial.consts.cast a)=Polynomial.consts.cast a :=
  Subtype.ext (dilate_lift y a)

theorem scale_Z (y : R) :
    (scaleMap one hd y).cast Polynomial.Z=Polynomial.consts.cast y*Polynomial.Z := by
  apply Subtype.ext
  change (dilate y).cast (X 1)=Lift y*X 1
  exact dilate_x _

theorem first_linear : (firstChart one hd).cast (lin θ)=Lift θ*X 1 := by
  let E:=scaleMap one hd θ
  let V:=reflectPoly one hd
  change V.cast (E.cast (Polynomial.consts.cast θ-Polynomial.Z))=_
  rw [map_sub,scale_const,scale_Z,map_sub,V.mul]
  rw [show V.cast (Polynomial.consts.cast θ)=Lift θ from subst_const _ _ _,
      show V.cast Polynomial.Z=1-X 1 from subst_Z _ _]
  rw [mul_sub,mul_one]
  exact calc
    _ = ((Lift θ-Lift θ*X 1)+Lift θ*X 1)-(Lift θ-Lift θ*X 1) := congrArg (·-(Lift θ-Lift θ*X 1)) (sub_plus (Lift θ) (Lift θ*X 1)).symm
    _ = _ := by rw [sub_eq_add_neg,add_comm (Lift θ-Lift θ*X 1) (Lift θ*X 1),add_assoc,add_neg,add_zero]

theorem first_strict_vanish {w : Nat} (g : Poly R) (i : Nat) (lt : i<w) :
    ((firstChart one hd).cast (strictPolynomial one hd w g)).coeff i=0 := by
  let E:=firstChart one hd
  change (E.cast (powK (lin θ) w*g)).coeff i=0
  rw [E.mul,E.pow,first_linear,pow_mul,Xpow,Nat.one_mul,mul_comm (powK (Lift θ) w),mul_assoc,
    monomial_mul_coeff,if_neg (Nat.not_le.mpr lt)]

end MZV.ThakurGauss
