import ThakurBinaryEndpoints
import ThakurBinaryEvenHead

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩

/-- Reevaluate an original bounded polynomial in x at the inverse uniformizer θ. -/
noncomputable def atInfinity : ScalarMap (Poly K) R :=
  comp (Polynomial.evaluate θ) (coefficientMap (base one dom))

theorem atInfinity_order (P : Poly K) (j : Nat) (bd : Bounded P.val j) (nz : P.val.coeff j≠0) :
    FractionOrder dom ((atInfinity one dom).cast P) (-(j:Int)) := by
  let U:=(coefficientMap (base one dom)).cast P
  have bounded : Bounded U.val j := by
    intro i hi;change (base one dom).cast (P.val.coeff i)=(0:R);rw [bd i hi,(base one dom).zero]
  change FractionOrder dom (@Polynomial.chosenValue R _ θ U) _
  rw [Polynomial.value_eq θ U bounded]
  let f:Nat→R:=fun i=>((base one dom).cast (P.val.coeff i))*powK θ i
  change FractionOrder dom (degreeSum f j+f j) _
  rw [add_comm]
  apply exact_add one dom
  · simpa only [f,Int.zero_add] using fracOrder_mul one dom (constant_order one dom nz) (theta_power_order one dom j)
  · apply lower_sum;intro i hi
    by_cases z:P.val.coeff i=0
    · exact Or.inl (by dsimp [f];rw [z,(base one dom).zero,zero_mul])
    · exact Or.inr ⟨_,fracOrder_mul one dom (constant_order one dom z) (theta_power_order one dom i),by omega⟩

theorem atInfinity_nonzero (P : Poly K) (nonzero : P.val≠0) : (atInfinity one dom).cast P≠0 := by
  obtain ⟨d,bd⟩:=P.property
  have ex : ∃ i,P.val.coeff i≠0:=by
    apply Classical.byContradiction;intro missing;apply nonzero;apply Series.ext;funext i
    exact Classical.byContradiction (fun h=>missing ⟨i,h⟩)
  obtain ⟨i,ni⟩:=ex
  obtain ⟨_,⟨j,nj,rfl⟩,last⟩:=leastN (P:=fun n=>∃j,P.val.coeff j≠0 ∧ d-j=n) ⟨d-i,i,ni,rfl⟩
  have within {k : Nat} (ne:P.val.coeff k≠0) : k≤d:=Nat.le_of_not_lt (fun h=>ne (bd _ h))
  apply fracOrder_nonzero one dom (atInfinity_order one dom P j _ nj)
  intro k jk
  apply Classical.byContradiction;intro ne
  have last':=last (d-k) ⟨k,ne,rfl⟩
  have lies:=within ne;omega

/-- Graph of x↔θ on the rational subfield of the Laurent fraction field. -/
def Star (x x' : R) : Prop :=
  ∃ a b : Poly K, b.val≠0 ∧ x*(incl one dom).cast b.val=(incl one dom).cast a.val ∧
    x'*(atInfinity one dom).cast b=(atInfinity one dom).cast a

namespace Star

theorem exists_of_rational {z : R} (rat : IsRational dom z) : ∃t,Star one dom z t := by
  obtain ⟨u,v,vn,pu,pv,rfl⟩:=rat
  let a : Poly K:=⟨u,pu⟩
  let b : Poly K:=⟨v,pv⟩
  obtain ⟨iv,unit⟩:=inverse_exists one dom _ (atInfinity_nonzero one dom b vn)
  refine ⟨(atInfinity one dom).cast a*iv,a,b,vn,?_,?_⟩
  · apply Quotient.sound
    change (u*v)*1=u*(v*1);rw [mul_one,mul_one]
  · rw [mul_assoc,mul_comm iv,unit,mul_one]

theorem functional {z t t' : R} (h : Star one dom z t) (h' : Star one dom z t') : t=t' := by
  obtain ⟨a,b,nb,h,hv⟩:=h;obtain ⟨c,d,nd,h',hv'⟩:=h'
  let I:=incl one dom;let J:=atInfinity one dom
  have cross:a*d=c*b:=by
    apply Subtype.ext;apply embed_injective one dom
    change I.cast (a.val*d.val)=I.cast (c.val*b.val)
    rw [I.mul,I.mul,←h,←h'];dsimp only [I];ac_rfl
  have zz:=congrArg J.cast cross
  rw [J.mul,J.mul,←hv,←hv'] at zz
  have bv:=atInfinity_nonzero one dom b nb
  have dv:=atInfinity_nonzero one dom d nd
  obtain ⟨inv,unit⟩:=inverse_exists one dom (J.cast b*J.cast d) (ambient_domain one dom _ _ bv dv)
  calc t = t*((J.cast b*J.cast d)*inv) := by rw [unit,mul_one]
       _ = ((t*J.cast b)*J.cast d)*inv := by ac_rfl
       _ = ((t'*J.cast d)*J.cast b)*inv := by rw [zz]
       _ = t'*((J.cast b*J.cast d)*inv) := by ac_rfl
       _ = t' := by rw [unit,mul_one]

theorem poly (P : Poly K) : Star one dom ((incl one dom).cast P.val) ((atInfinity one dom).cast P) := by
  refine ⟨P,1,seriesOne one,?_,?_⟩
  · change _*(incl one dom).cast 1=_;rw [(incl one dom).one,mul_one]
  · rw [(atInfinity one dom).one,mul_one]

theorem constant (a : K) : Star one dom ((base one dom).cast a) ((base one dom).cast a) := by
  have h:=poly one dom (Polynomial.consts.cast a)
  have e : (coefficientMap (base one dom)).cast (Polynomial.consts.cast a)=Polynomial.consts.cast ((base one dom).cast a) := by
    apply Subtype.ext;exact BaseChange.mono _ 0 a
  change Star one dom _ ((Polynomial.evaluate θ).cast ((coefficientMap (base one dom)).cast (Polynomial.consts.cast a))) at h
  rwa [e,Polynomial.eval_const] at h

theorem x : Star one dom ((incl one dom).cast (X 1)) θ := by
  have h:=poly one dom (Polynomial.Z : Poly K)
  change Star one dom _ ((Polynomial.evaluate θ).cast ((coefficientMap (base one dom)).cast Polynomial.Z)) at h
  rwa [coefficientMap_Z,Polynomial.eval_Z] at h

theorem oneV : Star one dom (1:R) 1 := by
  have h:=constant one dom (1:K);rwa [(base one dom).one] at h

theorem zeroV : Star one dom (0:R) 0 := by
  have h:=constant one dom (0:K);rwa [(base one dom).zero] at h

theorem mul {x y u v : R} (h : Star one dom x y) (g : Star one dom u v) : Star one dom (x*u) (y*v) := by
  obtain ⟨a,b,nb,ib,jb⟩:=h;obtain ⟨c,d,nd,id,jd⟩:=g
  let I:=incl one dom;let J:=atInfinity one dom
  refine ⟨a*c,b*d,FieldFrobenius.series_domain dom _ _ nb nd,?_,?_⟩
  · change (x*u)*I.cast (b.val*d.val)=I.cast (a.val*c.val)
    rw [I.mul,I.mul,←ib,←id];dsimp only [I];ac_rfl
  · rw [J.mul,J.mul,←jb,←jd];dsimp only [J];ac_rfl

theorem add {x y u v : R} (h : Star one dom x y) (g : Star one dom u v) : Star one dom (x+u) (y+v) := by
  obtain ⟨a,b,nb,ib,jb⟩:=h;obtain ⟨c,d,nd,id,jd⟩:=g
  let I:=incl one dom;let J:=atInfinity one dom
  refine ⟨a*d+c*b,b*d,FieldFrobenius.series_domain dom _ _ nb nd,?_,?_⟩
  · change (x+u)*I.cast (b.val*d.val)=I.cast (a.val*d.val+c.val*b.val)
    rw [I.mul,I.add,I.mul,I.mul,←ib,←id,add_mul];dsimp only [I];congr 1 <;> ac_rfl
  · rw [J.mul,J.add,J.mul,J.mul,←jb,←jd,add_mul];dsimp only [J];congr 1 <;> ac_rfl

theorem neg {x y : R} (h : Star one dom x y) : Star one dom (-x) (-y) := by
  obtain ⟨a,b,nb,ib,jb⟩:=h
  refine ⟨-a,b,nb,?_,?_⟩
  · change -x*(incl one dom).cast b.val=(incl one dom).cast (-a.val)
    rw [neg_mul,(incl one dom).neg,ib]
  · rw [neg_mul,(atInfinity one dom).neg,jb]

theorem pow {x y : R} (h : Star one dom x y) (k : Nat) : Star one dom (powK x k) (powK y k) := by
  induction k with
  | zero=>exact oneV one dom
  | succ i ih=>exact h.mul one dom ih

theorem inv {x y xi yi : R} (h : Star one dom x y) (xiU : x*xi=1) (yiU : y*yi=1) :
    Star one dom xi yi := by
  obtain ⟨a,b,nb,ib,jb⟩:=h
  have prior : xi*(incl one dom).cast a.val=(incl one dom).cast b.val := by
    rw [←ib,←mul_assoc,mul_comm xi,xiU,one_mul]
  have na:a.val≠0:=fun eq=>nb (embed_injective one dom (show (incl one dom).cast b.val=(incl one dom).cast 0 by
    rw [←prior,eq,(incl one dom).zero,mul_zero]))
  refine ⟨b,a,na,prior,?_⟩
  rw [←jb,←mul_assoc,mul_comm yi,yiU,one_mul]

theorem thetaV : Star one dom θ ((incl one dom).cast (X 1)) :=
  (x one dom).inv one dom (by rw [mul_comm,theta_x]) (theta_x one dom)

end Star
end MZV.ThakurVisibility.BinaryPlace
