import ThakurBinaryDoubleErrors

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩

theorem Star.degree_sum (n : Nat) {f g : Nat→R} (h : ∀i,i<n→Star one dom (f i) (g i)) :
    Star one dom (degreeSum f n) (degreeSum g n) := by
  induction n with
  | zero=>exact Star.zeroV one dom
  | succ n ih=>exact (ih (fun i hi=>h i (by omega))).add one dom (h n (by omega))

theorem Star.poly_eval (P : Poly R) (rat : rationalCoefficients one dom P.val) :
    ∃Q : Poly R,∀ {z t : R},Star one dom z t→Star one dom ((Polynomial.evaluate z).cast P) ((Polynomial.evaluate t).cast Q) := by
  let f:=fun i=>Classical.choose (Star.exists_of_rational one dom (rat i))
  have matchf (i : Nat) : Star one dom (P.val.coeff i) (f i):=Classical.choose_spec (Star.exists_of_rational one dom (rat i))
  obtain ⟨b,bd⟩:=P.property
  have bd' : Bounded (⟨f⟩:Series R) b:=by
    intro i hi;have h:=matchf i;rw [bd i hi] at h;exact h.functional one dom (Star.zeroV one dom)
  let Q : Poly R:=⟨⟨f⟩,b,bd'⟩
  refine ⟨Q,fun {z t} mat=>?_⟩
  change Star one dom (Polynomial.chosenValue z P) (Polynomial.chosenValue t Q)
  rw [Polynomial.value_eq z P bd,Polynomial.value_eq t Q bd']
  exact Star.degree_sum one dom _ (fun i _=>(matchf i).mul one dom (mat.pow one dom i))

noncomputable def unitFactor (n : Nat) : R := 1+xp (2^(n+1)-1)
noncomputable def units : Nat→R
  | 0=>1
  | n+1=>unitFactor one dom n*units n

theorem unitFactor_order (n : Nat) : FractionOrder dom (unitFactor one dom n) 0 := by
  apply one_plus_xp;rw [Nat.pow_succ];have h:=Nat.pow_pos (by decide : 0<2) (n:=n);omega

theorem units_order (n : Nat) : FractionOrder dom (units one dom n) 0 := by
  induction n with
  | zero=>exact fracOrder_one one dom
  | succ n ih=>exact fracOrder_mul one dom (unitFactor_order one dom n) ih

theorem factor_scale (n : Nat) :
    xp (2^(n+1))+xp 1=xp 1*unitFactor one dom n := by
  unfold unitFactor;rw [mul_add,mul_one,←BinaryFactors.x_add,show 1+(2^(n+1)-1)=2^(n+1) by have:=Nat.pow_pos (by decide : 0<2) (n:=n+1);omega,add_comm]

theorem ell_reversal (A : Alphabet K) (size : A.elems.length=2) (n : Nat) :
    Star one dom (ell (nodes one dom (by omega : 1<A.elems.length)) n) (xp n*units one dom n) := by
  have powers (i : Nat) : powK (xp 1) i=xp i := by rw [←BinaryFactors.x_pow,Nat.one_mul]
  induction n with
  | zero=>
    have h:xp 0=1:=(incl one dom).one
    rw [h,one_mul];exact Star.oneV one dom
  | succ n ih=>
    have small:=((Star.thetaV one dom).pow one dom (2^(n+1))).add one dom (Star.thetaV one dom)
    change Star one dom (powK θ (2^(n+1))+θ) (powK (xp 1) (2^(n+1))+xp 1) at small
    rw [powers,factor_scale] at small
    rw [ell,bracket,iterate_power,congrArg (fun q:Nat=>q^(n+1)) size,sub_eq_add_neg,neg_same one dom A size,neg_same one dom A size]
    have step:=small.mul one dom ih
    rw [units,BinaryFactors.x_add]
    have eq : (xp 1*unitFactor one dom n)*(xp n*units one dom n)=xp n*xp 1*(unitFactor one dom n*units one dom n) := by ac_rfl
    exact eq ▸ step

/-- Evaluation of the genuine strict rational cutoff at the finite place. -/
theorem reversed_numerator (A : Alphabet K) (size : A.elems.length=2) (b c : Nat) (bp : 0<b) (cp : 0<c)
    (eu : Weak.Eulerian A [b,c]) :
    ∃Q : Poly R,∀n, (Polynomial.evaluate (xp (2^n))).cast Q=
      (xp (n*(b+c))*powK (units one dom n) (b+c))*degreeSum (correction one dom A b c) n := by
  have hq : 1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  have es:=EvenSingleton.singleton_eulerian one dom A prime_two sz hq cp (by rw [size];exact Nat.one_dvd _)
  have all (u T : Word) (eq : [b,c]=u++T) (ne : T≠[]) : Weak.Eulerian A T:=by
    cases u with
    | nil=>change [b,c]=T at eq;exact eq ▸ eu
    | cons x u=>
      have t:=List.cons.inj eq
      cases u with
      | nil=>have e:[c]=T:=t.2;exact e ▸ es
      | cons y u=>exact False.elim (ne ((List.append_eq_nil_iff.mp (List.cons.inj t.2).2.symm).2))
  obtain ⟨P,_,rat,repr⟩:=strict_cutoffs one dom A prime_two sz hq [b,c] (by simp [Positive];exact ⟨bp,cp⟩) all
  obtain ⟨Q,hQ⟩:=Star.poly_eval one dom P rat
  refine ⟨Q,fun n=>?_⟩
  have node:Star one dom (iterate A.elems.length θ n) (xp (2^n)) := by
    rw [iterate_power,size]
    have h:=(Star.thetaV one dom).pow one dom (2^n)
    change Star one dom _ (powK (xp 1) _) at h
    rwa [←BinaryFactors.x_pow,Nat.one_mul] at h
  have orig:=(hQ node)
  rw [repr] at orig
  have rep:=((ell_reversal one dom A size n).pow one dom (b+c)).mul one dom (double_reversal one dom A size b c n bp cp)
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at orig
  have eq:=orig.functional one dom rep
  rwa [pow_mul,←BinaryFactors.x_pow] at eq

end MZV.ThakurVisibility.BinaryPlace
