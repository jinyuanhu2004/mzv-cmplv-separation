import ThakurBinaryOrbitIteration

namespace MZV.ThakurVisibility.BinaryPole
open Thakur Carlitz CutoffRing Joint FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzCanonical
open ThakurGauss CarlitzResidues TerminalLucas CarlitzInterpolation BinaryPrime CarlitzInterpolationAmbient ValueAlgebra
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x+y) := ⟨add_comm⟩

private theorem neg_same {U : Type w} [CutoffRing U] (ch:(1:U)+1=0) (x:U) : -x=x:=(neg_unique (twice ch x)).symm
private theorem chS (ch : (1:T)+1=0) : (1:Series T)+1=0:=
  ((constants.add 1 1).symm.trans (congrArg constants.cast ch)).trans constants.zero

private theorem pform (a : T) (ch : (1:T)+1=0) (j : Nat) :
    orbitPoint a j=Lift (powK a (2^j))+X (2^j):=by
  cases j with
  | zero=>simp only [orbitPoint,Nat.pow_zero,powK,mul_one]
  | succ j=>
    have e:=(iter_frobenius (binary_frobenius (chS ch)) (by omega : 0<j+1)).add (Lift a) (X 1)
    simpa only [orbitPoint,←constants.pow,Xpow,Nat.one_mul] using e

private theorem const_power (U : Series T) (p : Nat) : (powK U p).coeff 0=powK (U.coeff 0) p:=by
  induction p with
  | zero=>rfl
  | succ p ih=>rw [powK,powK,mul_constant,ih]

private theorem orbit_base (a : T) (ch : (1:T)+1=0) : orbitPoint a 0-Lift a=X 1:=by
  rw [pform a ch,sub_eq_add_neg,neg_same (chS ch),Nat.pow_zero]
  simp only [powK,mul_one];rw [add_comm (Lift a),add_assoc,twice (chS ch),add_zero]

private theorem product_at_place (a : T) (ch : (1:T)+1=0) (w s : Nat)
    (units : ∀j,0<j→j<s+1→HasUnitInverse (factor a j)) :
    ∃U,orbitProduct a w (s+1)=X w*U ∧ HasUnitInverse (U.coeff 0):=by
  induction s with
  | zero=>
    refine ⟨1,?_,⟨1,mul_one _⟩⟩
    change powK (Lift a-orbitPoint a 0) w*1=X w*1
    have e : Lift a-orbitPoint a 0=orbitPoint a 0-Lift a:=by rw [sub_eq_add_neg,sub_eq_add_neg,neg_same (chS ch),neg_same (chS ch),add_comm]
    rw [e,orbit_base a ch,Xpow,Nat.one_mul]
  | succ s ih=>
    obtain ⟨U,eq,unit⟩:=ih (fun j jp jl=>units j jp (by omega))
    let L:=orbitFactor a w (s+1)
    have top : (Lift a-orbitPoint a (s+1)).coeff 0=factor a (s+1):=by
      rw [pform a ch,sub_eq_add_neg,neg_same (chS ch)]
      change a+(powK a (2^(s+1))+(if 0=2^(s+1) then 1 else 0))=powK a (2^(s+1))+a
      rw [if_neg (Nat.ne_of_lt (Nat.pow_pos (by decide))),add_zero,add_comm]
    have lu:HasUnitInverse (L.coeff 0):=by
      change HasUnitInverse ((powK (Lift a-orbitPoint a (s+1)) w).coeff 0);rw [const_power,top]
      exact unit_pow (units (s+1) (by omega) (by omega)) w
    refine ⟨L*U,?_,?_⟩
    · change L*orbitProduct a w (s+1)=_;rw [eq];ac_rfl
    · rw [mul_constant];exact unit_mul lu unit

theorem orbit_shape {n : Nat} (pos : 0<n) (a : T) (ch : (1:T)+1=0) (w : Nat)
    (fix : powK a (2^n)=a) (units : ∀j,0<j→j<n→HasUnitInverse (factor a j)) :
    ∃U : Series T,HasUnitInverse (U.coeff 0) ∧ ∀j,orbitColumn a w n j=X (2^n*j)+X (w+j)*U:=by
  obtain ⟨s,ns⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  obtain ⟨U,eq,unt⟩:=product_at_place a ch w s (by simpa only [ns] using units)
  have atn : orbitPoint a n-Lift a=X (2^n):=by
    rw [pform a ch,fix,sub_eq_add_neg,neg_same (chS ch),add_comm (Lift a),add_assoc,twice (chS ch),add_zero]
  refine ⟨U,unt,fun j=>?_⟩
  change powK (orbitPoint a n-Lift a) j+orbitProduct a w n*powK (orbitPoint a 0-Lift a) j=_
  rw [atn,orbit_base a ch,Xpow,Xpow,Nat.one_mul,show orbitProduct a w n=X w*U from ns ▸ eq,←Xadd];ac_rfl

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- A polynomial solution with regular forcing specializes at every
degree-n place when its weight is not divisible by 2^n−1. The target
may be a ring with zero divisors. -/
theorem nonresonant_regular {n : Nat} (P : Place K n) (big : 2≤n)
    (ch : (1:R)+1=0) (w : Nat) (nonres : ¬(2^n-1)∣w) (H F : Poly R)
    (bd : Bounded H.val w) (eq : spreadPoly 2 H=powK (lin θ) w*H+F)
    (pc : ∀i,∃v,P.rel one hd big (F.val.coeff i) v) :
    ∃H',EqCoeffs (P.rel one hd big) H.val H' := by
  let E:=P.rel one hd big
  let r:=P.laws one hd big
  obtain ⟨x,rep⟩:=shifted_expansion θ H bd
  obtain ⟨U,unit,shape⟩:=orbit_shape (by omega:0<n) P.α P.characteristic w P.fixed P.lower
  let mat:=fun i j=>(orbitColumn θ w n j).coeff (orbitRow (2^n) w i)
  have e (i j : Nat) : E (mat i j) (orbitEntry (2^n) w i j U):=by
    have reg:=column_rel r (P.theta one hd big) w n j (orbitRow (2^n) w i)
    rwa [shape j] at reg
  have rx:=regular_of_orbit_rows r (place_lifts_units one hd P big)
    (by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide:1<2) (by omega:0<n)) nonres U unit mat x (w+1)
    (fun i _ j _=>e i j) (fun i _=>rows_regular r (P.theta one hd big) ch w n H F eq pc x (w+1) rep _)
  have solve (m : Nat) (mle : m≤w+1) : ∃W,EqCoeffs E
      ((degreeSum (fun j=>Polynomial.consts.cast (x j)*powK (Polynomial.Z-Polynomial.consts.cast θ) j) m : Poly R).val) W := by
    induction m with
    | zero=>exact ⟨0,(series_rel r).zero⟩
    | succ m ih=>
      obtain ⟨V,z₀⟩:=ih (by omega)
      obtain ⟨u,uu⟩:=rx m (by omega)
      have step : EqCoeffs E (X 1-Lift θ) (X 1-Lift P.α):=by
        rw [sub_eq_add_neg,sub_eq_add_neg];exact (series_rel r).add (mono_rel r 1 r.one) ((series_rel r).neg (mono_rel r 0 (P.theta one hd big)))
      have item:=(series_rel r).mul (mono_rel r 0 uu) (map_pow (series_rel r) step m)
      refine ⟨V+Lift u*powK (X 1-Lift P.α) m,(series_rel r).add z₀ ?_⟩
      change EqCoeffs E (Polynomial.incl.cast (Polynomial.consts.cast (x m)*powK (Polynomial.Z-Polynomial.consts.cast θ) m)) _
      rw [Polynomial.incl.mul,Polynomial.incl.pow,map_sub];exact item
  rw [rep];exact solve _ (Nat.le_refl _)

end MZV.ThakurVisibility.BinaryPole
