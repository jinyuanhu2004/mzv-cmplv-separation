import RationalPolynomialLifting
import CarlitzCanonicalStrictGauge
/-! Rationality of the coefficients in the strict and inclusive ordinary
interpolation formulas, their Carlitz factors and the canonical forcing. -/
namespace MZV.OrdinaryGauge
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical
open CarlitzCutoffInterpolation CarlitzPellarin ValueAlgebra Joint
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

structure Closed {S : Type v} [CutoffRing S] (P : S→Prop) : Prop where
  zero : P 0
  one : P 1
  add : ∀{a b},P a → P b → P (a+b)
  neg : ∀{a},P a → P (-a)
  mul : ∀{a b},P a → P b → P (a*b)

namespace Closed
variable {S : Type v} [CutoffRing S] {P : S→Prop} (C : Closed P)
include C

theorem sub {a b : S} (aP : P a) (bP : P b) : P (a-b) := by
  rw [sub_eq_add_neg];exact C.add aP (C.neg bP)

theorem pow {a : S} (aP : P a) (k : Nat) : P (powK a k) := by
  induction k with
  | zero => exact C.one
  | succ k ih => exact C.mul aP ih

theorem sum (a : Nat→S) (N : Nat) (h : ∀ i,i<N → P (a i)) : P (degreeSum a N) := by
  induction N with
  | zero => exact C.zero
  | succ N ih=> exact C.add (ih (fun i hi=>h i (by omega))) (h N (by omega))

theorem g_val {q : Nat} (N : Nodes S q) (tN : P N.t) (iv : ∀i,P (N.inv i)) {y : S} (py : P y) (k : Nat) :
    P (g N y k) := by
  have id (m : Nat) : P (invD N m) := by
    induction m with
    | zero => exact C.one
    | succ m ih => exact C.mul (iv m) (C.pow ih q)
  have nm (m : Nat) : P (numerator q N.t y m) := by
    induction m with
    | zero => exact C.one
    | succ m ih =>
      apply C.mul _ (C.pow ih q)
      exact C.sub (iterate_power q N.t (m+1) ▸ C.pow tN _) (C.pow py q)
  exact C.mul (id _) (nm _)

theorem interp {q : Nat} (N : Nodes S q) (tN : P N.t) (iv : ∀i,P (N.inv i)) {y : S} (py : P y) (k : Nat) :
    P (interpolator N y k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [interpolator];split
    · exact C.one
    · apply C.sum;intro i _;split
      · rename_i h;exact C.mul (C.g_val N tN iv py i) (ih _ (by omega))
      · exact C.zero

theorem cutoff_coeff {q : Nat} (N : Nodes S q) (tN : P N.t) (iv : ∀i,P (N.inv i)) {y : S} (py : P y) (k : Nat) :
    P (cutoffCoeff N y k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [cutoffCoeff];split
    · exact C.one
    · apply C.neg;apply C.sum;intro i _;split
      · rename_i h;exact C.mul (C.g_val N tN iv py _) (ih _ (by omega))
      · exact C.zero

theorem special {q : Nat} (N : Nodes S q) (tN : P N.t) (iv : ∀i,P (N.inv i)) {y : S} (py : P y) (k : Nat) :
    P (specialPolynomial N k y) := by
  have prod (j : Nat) : P (CarlitzPellarin.product q (powK y q) N.t j) := by
    induction j with
    | zero => exact C.one
    | succ j ih => apply C.mul _ ih;rw [iterate_power];exact C.sub tN (C.pow (C.pow py _) _)
  have il (j : Nat) : P (invL N j) := by
    induction j with
    | zero => exact C.one
    | succ j ih => exact C.mul (C.neg (iv j)) ih
  exact C.mul (prod k) (il k)

theorem window_val (q B : Nat) {T y : S} (tP : P T) (yP : P y) (k : Nat) :
    P (window q B T y k) := by
  induction k generalizing B with
  | zero => exact C.one
  | succ k ih => exact C.mul (C.sub tP (C.pow yP B)) (ih _)

theorem fixed_val (q B : Nat) {T t : S} (tP : P T) (yP : P t) (k : Nat) :
    P (fixedProduct q B T t k) := by
  induction k generalizing B with
  | zero => exact C.one
  | succ k ih => exact C.mul (C.sub (C.pow yP B) tP) (ih _)

theorem series : Closed (fun f : Series S=>∀i,P (f.coeff i)) where
  zero _ := C.zero
  one i := by change P (if i=0 then 1 else 0);split <;> first | exact C.one | exact C.zero
  add a b i := C.add (a i) (b i)
  neg a i := C.neg (a i)
  mul := by
    intro f g a b n
    have fold (m : Nat) (v : Fin m→S) (pv : ∀i,P (v i)) : P (sumBelow m v) := by
      induction m with
      | zero => exact C.zero
      | succ m ih=>exact C.add (pv 0) (ih _ (fun i=>pv i.succ))
    exact fold (n+1) _ (fun i=>C.mul (a i.val) (b (n-i.val)))

end Closed

theorem rational_closed : Closed (fun x : R=>IsRational hd x) where
  zero := rational_zero one hd
  one := rational_one one hd
  add := rational_add hd
  neg := rational_neg hd
  mul := rational_mul hd

theorem coefficients_closed : Closed (rationalCoefficients one hd) := (rational_closed one hd).series

theorem lift_rational {c : R} (rc : IsRational hd c) : rationalCoefficients one hd (Lift c) := by
  intro i;change IsRational hd (if i=0 then c else (0:R));split
  · exact rc
  · exact rational_zero one hd

theorem variable_rational (k : Nat) : rationalCoefficients one hd (CarlitzSubspace.X k) := by
  intro i;change IsRational hd (if i=k then (1:R) else (0:R));split
  · exact rational_one one hd
  · exact rational_zero one hd

theorem inverse_rational {a b : R} (ra : IsRational hd a) (e : a*b=1) : IsRational hd b := by
  obtain ⟨u,v,nv,pu,pv,rfl⟩:=ra
  have nz : u≠0 := by
    intro z; rw [(frac_zero_iff one hd _ _ nv).mpr z] at e
    change (0:R)*b=1 at e;rw [zero_mul] at e
    exact one (congrArg (fun f : Series K=>f.coeff 0) (embed_injective one hd e.symm))
  let c : R:=frac hd v u nz
  let a0 : R:=frac hd u v nv
  have pair : c*a0=1 := by
    apply Quotient.sound;change (v*u)*1=1*(u*v);rw [mul_one,one_mul,mul_comm]
  have eq : c=b := by
    calc
      c = c*(a0*b) := by rw [show a0*b=1 from e,mul_one]
      _ = b := by rw [←mul_assoc,pair,one_mul]
  exact eq ▸ (show IsRational hd c from ⟨v,u,nz,pv,pu,rfl⟩)

theorem node_rational {q : Nat} (hq : 1<q) (k : Nat) : IsRational hd ((nodes one hd hq).inv k) := by
  apply inverse_rational one hd _ ((nodes one hd hq).unit k)
  let C:=rational_closed one hd
  change IsRational hd (iterate q θ (k+1)-θ : R)
  rw [iterate_power];exact C.sub (C.pow (theta_rational one hd) _) (theta_rational one hd)

theorem interp_rational {q : Nat} (hq : 1<q) (k : Nat) :
    rationalCoefficients one hd (interpolator (mapNodes constants (nodes one hd hq)) (CarlitzSubspace.X 1) k) :=
  (coefficients_closed one hd).interp _ (lift_rational one hd (theta_rational one hd))
    (fun i=>lift_rational one hd (node_rational one hd hq i)) (variable_rational one hd 1) k

theorem cutoff_rational {q : Nat} (hq : 1<q) (k : Nat) :
    rationalCoefficients one hd (cutoffCoeff (mapNodes constants (nodes one hd hq)) (CarlitzSubspace.X 1) k) :=
  (coefficients_closed one hd).cutoff_coeff _ (lift_rational one hd (theta_rational one hd))
    (fun i=>lift_rational one hd (node_rational one hd hq i)) (variable_rational one hd 1) k

theorem special_rational {q : Nat} (hq : 1<q) (k : Nat) :
    rationalCoefficients one hd (specialPolynomial (mapNodes constants (nodes one hd hq)) k (CarlitzSubspace.X 1)) :=
  (coefficients_closed one hd).special _ (lift_rational one hd (theta_rational one hd))
    (fun i=>lift_rational one hd (node_rational one hd hq i)) (variable_rational one hd 1) k

end MZV.OrdinaryGauge
