import OrdinaryGauge
import CarlitzPolynomialEvaluation
/-! Evaluation of ordinary rational polynomials at the actual Frobenius
nodes and the corresponding analytic sum in the infinity variable. -/
namespace MZV.OrdinaryGauge
open Thakur CutoffRing Carlitz Carlitz.Analytic Carlitz.Analytic.Kernel
open CarlitzInterpolation FieldMoments FiniteFieldAverage CarlitzInterpolationAmbient CarlitzSubspace
open CarlitzCanonical ValueAlgebra Joint
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
local notation "θ" => theta one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩

private theorem offset_nonnegative {q w i : Nat} (hq : 1<q) (hi : (q-1)*i≤q*w) (n : Nat) :
    i*(q^n-1)≤w*ellDegree q n := by
  have ex : (q-1)*ellDegree q n=q*(q^n-1) := by
    have hh:=ell_geom hq n
    have pp : 0<q^n := Nat.pow_pos (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (q^n) q] at hh
    have h:=Nat.mul_add q (q^n-1) 1
    rw [show q^n-1+1=q^n by omega,Nat.mul_one] at h
    omega
  apply Nat.le_of_mul_le_mul_left (c:=q-1) _ (by omega)
  calc
    _ = ((q-1)*i)*(q^n-1) := (Nat.mul_assoc ..).symm
    _ ≤ (q*w)*(q^n-1) := Nat.mul_le_mul_right _ hi
    _ = w*((q-1)*ellDegree q n) := by rw [ex];ac_rfl
    _ = _ := by ac_rfl

private theorem offset_term {q w i : Nat} (hq : 1<q) (hi : (q-1)*i≤q*w) (n : Nat) (c : Series K) :
    (incl one hd).cast (CarlitzSubspace.X (w*ellDegree q n-i*(q^n-1))*c)=
      (incl one hd).cast (CarlitzSubspace.X (w*ellDegree q n))*
      ((incl one hd).cast (CarlitzSubspace.X i*c)*powK (iterate q θ n) i) := by
  let I:=incl one hd
  let a:=w*ellDegree q n
  let t:=a-i*(q^n-1)
  let k:=q^n*i
  have pp : 0<q^n:=Nat.pow_pos (by omega)
  have ek : i*(q^n-1)+i=k := by
    dsimp only [k];rw [←Nat.mul_succ,show (q^n-1).succ=q^n by omega,Nat.mul_comm]
  have off:=offset_nonnegative hq hi n
  change i*(q^n-1)≤a at off
  have atot : a+i=t+k := by dsimp only [t];omega
  rw [iterate_power,pow_iters]
  change I.cast (CarlitzSubspace.X t*c)=I.cast (CarlitzSubspace.X a)*(I.cast (CarlitzSubspace.X i*c)*powK θ k)
  have unit:=theta_exponents one hd k
  symm
  calc
    _ = I.cast (CarlitzSubspace.X (a+i)*c)*powK θ k := by rw [←mul_assoc,←I.mul,←mul_assoc,Xadd]
    _ = (powK θ k*I.cast (CarlitzSubspace.X k))*I.cast (CarlitzSubspace.X t*c) := by
      rw [atot,←Xadd,I.mul,I.mul,I.mul];ac_rfl
    _ = _ := by rw [unit,one_mul]

private theorem raw_eval {q w b : Nat} (hq : 1<q) (hb : (q-1)*b≤q*w) (n : Nat) (F : Rows K) :
    (incl one hd).cast (raw q w n F b) =
    (incl one hd).cast (CarlitzSubspace.X (w*ellDegree q n))*
      valueAt (iterate q θ n) (ordinary one hd F) b := by
  let I:=incl one hd
  induction b with
  | zero =>
    have eq:=offset_term one hd hq hb n (F 0)
    change I.cast (CarlitzSubspace.X _*F 0)=I.cast (CarlitzSubspace.X _)*(0+_*(powK _ 0))
    rw [zero_add];exact eq
  | succ b ih =>
    have low : (q-1)*b≤q*w:=Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hb
    have a:=offset_term one hd hq hb n (F (b+1))
    change I.cast (CarlitzSubspace.X (w*ellDegree q n-(b+1)*(q^n-1))*F (b+1)+raw q w n F b)=I.cast (CarlitzSubspace.X _)*
      (valueAt (iterate q θ n) (ordinary one hd F) b + _*powK _ (b+1))
    rw [I.add,ih low,a,mul_add,add_comm];rfl

theorem term_eval {q w b : Nat} (hq : 1<q) (hb : (q-1)*b≤q*w) (n : Nat) (F : Rows K) :
    (incl one hd).cast (term q w b n F)=(incl one hd).cast (degreeFactor q n w)*
      valueAt (iterate q θ n) (ordinary one hd F) b := by
  rw [term,(incl one hd).mul,raw_eval one hd hq hb,degreeFactor_split,(incl one hd).mul];ac_rfl

end MZV.OrdinaryGauge
