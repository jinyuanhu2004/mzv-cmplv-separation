import ThakurBinaryOrbitEvaluation

namespace MZV.ThakurVisibility.BinaryPole
open Thakur Carlitz CutoffRing Joint FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzCanonical
open ThakurGauss CarlitzResidues TerminalLucas CarlitzInterpolation BinaryPrime
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x+y) := ⟨add_comm⟩

def orbitPoint (a : S) (j : Nat) := powK (Lift a+X 1) (2^j)
def orbitFactor (a : S) (w j : Nat) := powK (Lift a-orbitPoint a j) w
def orbitProduct (a : S) (w : Nat) : Nat→Series S
  | 0=>1
  | j+1=>orbitFactor a w j*orbitProduct a w j
def orbitColumn (a : S) (w n j : Nat) :=
  powK (orbitPoint a n-Lift a) j+orbitProduct a w n*powK (orbitPoint a 0-Lift a) j

private theorem beta {U : Type w} [CutoffRing U] (ch : (1:U)+1=0) : (1:Series U)+1=0:=
  ((constants.add 1 1).symm.trans (congrArg constants.cast ch)).trans constants.zero

theorem point_rel {E:S→T→Prop} (rel : RingRelation E) {a : S} {b : T} (ab : E a b) (n : Nat) :
    EqCoeffs E (orbitPoint a n) (orbitPoint b n):=
  map_pow (series_rel rel) ((series_rel rel).add (mono_rel rel 0 ab) (mono_rel rel 1 rel.one)) _

theorem product_rel {E:S→T→Prop} (rel : RingRelation E) {a : S} {b : T} (ab : E a b) (n w : Nat) :
    EqCoeffs E (orbitProduct a w n) (orbitProduct b w n):=by
  induction n with
  | zero=>exact (series_rel rel).one
  | succ n ih=>
    apply (series_rel rel).mul _ ih;apply map_pow (series_rel rel)
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact (series_rel rel).add (mono_rel rel 0 ab) ((series_rel rel).neg (point_rel rel ab n))

theorem column_rel {E:S→T→Prop} (rel : RingRelation E) {a : S} {b : T} (ab : E a b) (w n j : Nat) :
    EqCoeffs E (orbitColumn a w n j) (orbitColumn b w n j):=by
  have sh (i : Nat) : EqCoeffs E (orbitPoint a i-Lift a) (orbitPoint b i-Lift b):=by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact (series_rel rel).add (point_rel rel ab i) ((series_rel rel).neg (mono_rel rel 0 ab))
  exact (series_rel rel).add (map_pow (series_rel rel) (sh n) j) ((series_rel rel).mul (product_rel rel ab n w) (map_pow (series_rel rel) (sh 0) j))

/-- The inhomogeneous term of the n-fold equation is regular at any
place where all coefficients of the original forcing are regular. -/
theorem iterated_regular {E:S→T→Prop} (rel : RingRelation E) {a : S} {b : T} (ab : E a b)
    (ch : (1:S)+1=0) (w n : Nat) (H F : Poly S)
    (eq : spreadPoly 2 H=powK (lin a) w*H+F) (pc : ∀i,∃v,E (F.val.coeff i) v) :
    ∃W,EqCoeffs E ((substitute constants (orbitPoint a n)).cast H+
      orbitProduct a w n*(substitute constants (orbitPoint a 0)).cast H) W:=by
  let h:=fun i=>(substitute constants (orbitPoint a i)).cast H
  induction n with
  | zero=>
    refine ⟨0,?_⟩
    change EqCoeffs E (h 0+1*h 0) 0
    rw [one_mul,twice (beta ch)];exact (series_rel rel).zero
  | succ n ih=>
    let f:=substitute constants (orbitPoint a n)
    let c:=orbitFactor a w n
    have pn : orbitPoint a (n+1)=powK (orbitPoint a n) 2:=by
      dsimp only [orbitPoint];rw [pow_iters,Nat.pow_succ]
    have step : h (n+1)=c*h n+f.cast F:=by
      dsimp only [h];rw [pn,←subst_spread,eq,ScalarMap.add,ScalarMap.mul,ScalarMap.pow]
      rw [lin,map_sub,subst_const,subst_Z];rfl
    obtain ⟨G,previous⟩:=ih
    obtain ⟨V,pF⟩:=subst_regular rel pc (point_rel rel ab n)
    have fac : EqCoeffs E c (orbitFactor b w n):=by
      apply map_pow (series_rel rel)
      rw [sub_eq_add_neg,sub_eq_add_neg]
      exact (series_rel rel).add (mono_rel rel 0 ab) ((series_rel rel).neg (point_rel rel ab n))
    refine ⟨orbitFactor b w n*G+V,?_⟩
    change EqCoeffs E (h (n+1)+(c*orbitProduct a w n)*h 0) _
    rw [step,show c*h n+f.cast F+(c*orbitProduct a w n)*h 0=c*(h n+orbitProduct a w n*h 0)+f.cast F by rw [mul_add];ac_rfl]
    exact (series_rel rel).add ((series_rel rel).mul fac previous) pF

private theorem coeff_ds (f : Nat→Series S) (n i : Nat) :
    (degreeSum f n).coeff i=degreeSum (fun j=>(f j).coeff i) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change (degreeSum f n).coeff i+_=degreeSum _ n+_;rw [ih]

theorem rows_regular {E:S→T→Prop} (rel : RingRelation E) {a:S} {b:T} (ab:E a b)
    (ch : (1:S)+1=0) (w n : Nat) (H F : Poly S)
    (eq : spreadPoly 2 H=powK (lin a) w*H+F) (pc : ∀i,∃v,E (F.val.coeff i) v)
    (x : Nat→S) (l : Nat) (rep : H=degreeSum (fun j=>Polynomial.consts.cast (x j)*powK (Polynomial.Z-Polynomial.consts.cast a) j) l) (i : Nat) :
    ∃v,E (degreeSum (fun j=>(orbitColumn a w n j).coeff i*x j) l) v:=by
  obtain ⟨W,reg⟩:=iterated_regular rel ab ch w n H F eq pc
  have h:=reg i
  rw [eval_shifted a H x l rep,eval_shifted a H x l rep,←ThakurGauss.ds_times,←ThakurGauss.ds_add] at h
  refine ⟨W.coeff i,?_⟩
  rw [coeff_ds] at h
  apply Eq.mpr (congrArg (fun v=>E v (W.coeff i)) ?_) h
  apply PacketCoefficients.degree_eq;intro j _
  have z : Lift (x j)*powK (orbitPoint a n-Lift a) j+
      orbitProduct a w n*(Lift (x j)*powK (orbitPoint a 0-Lift a) j)=Lift (x j)*orbitColumn a w n j:=by
    dsimp only [orbitColumn];rw [mul_add];ac_rfl
  rw [z,lift_coeff,mul_comm]

end MZV.ThakurVisibility.BinaryPole
