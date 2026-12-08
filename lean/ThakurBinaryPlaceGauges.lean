import ThakurBinaryNonresonant
import ThakurBinaryGeneralPole
import ThakurBinarySaturatedSource

namespace MZV.ThakurVisibility.BinaryPole
open Thakur Carlitz CutoffRing Joint FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzCanonical
open ThakurGauss CarlitzResidues TerminalLucas CarlitzInterpolation BinaryPrime CarlitzInterpolationAmbient ValueAlgebra
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
open OrdinaryGauge BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

theorem specialized_bound {n : Nat} (P : Place K n) (big : 2≤n) {H : Series R} {J : Series P.R}
    {b : Nat} (bd : Bounded H b) (eq : EqCoeffs (P.rel one hd big) H J) : Bounded J b:=by
  intro i hi;have h:=eq i;rw [bd i hi] at h;exact P.functional one hd big h (P.laws one hd big).zero

theorem nonresonant_solution {n : Nat} (P : Place K n) (big : 2≤n) (ch : (1:R)+1=0)
    {w : Nat} (nonres : ¬(2^n-1)∣w) (s F : Series R) (T : Series P.R)
    (bd : Bounded s w) (eq : spread 2 s=powK (nodeFactor 1 θ) w*s+F)
    (reg : EqCoeffs (P.rel one hd big) F T) :
    ∃J,EqCoeffs (P.rel one hd big) s J ∧ Bounded J w ∧
      spread 2 J=powK (nodeFactor 1 P.α) w*J+T := by
  let H : Poly R:=⟨s,w,bd⟩
  let G:=spreadPoly 2 H-powK (lin θ) w*H
  have gv : G.val=F:=by
    change Polynomial.incl.cast (spreadPoly 2 H-powK (lin θ) w*H)=_
    rw [map_sub,Polynomial.incl.mul,Polynomial.incl.pow,show Polynomial.incl.cast (lin θ)=nodeFactor 1 θ from lin_series θ]
    change spread 2 s-powK (nodeFactor 1 θ) w*s=_
    rw [eq,sub_eq_add_neg,add_comm (powK _ w*s),add_assoc,add_neg,add_zero]
  have pe : spreadPoly 2 H=powK (lin θ) w*H+G:=by
    dsimp only [G];rw [add_comm];exact (sub_plus ..).symm
  obtain ⟨J,hj⟩:=nonresonant_regular one hd P big ch w nonres H G bd pe
    (fun i=>⟨T.coeff i,by rw [gv];exact reg i⟩)
  have r:=P.laws one hd big;let E:=P.rel one hd big
  have left : EqCoeffs E (spread 2 s) (spread 2 J):=by
    intro i;change E (if _ then _ else 0) (if _ then _ else 0);split <;> first | exact hj _ | exact r.zero
  have linrel : EqCoeffs E (nodeFactor 1 θ) (nodeFactor 1 P.α):=by
    dsimp only [nodeFactor];rw [sub_eq_add_neg,sub_eq_add_neg]
    exact (series_rel r).add (mono_rel r 0 (P.theta one hd big)) ((series_rel r).neg (mono_rel r 1 r.one))
  have right:=(series_rel r).add ((series_rel r).mul (map_pow (series_rel r) linrel w) hj) reg
  refine ⟨J,hj,specialized_bound one hd P big bd hj,?_⟩
  apply Series.ext;funext i;apply P.functional one hd big (left i)
  rw [eq];exact right i

noncomputable def regularInverse {n : Nat} (P : Place K n) (big : 2≤n) (i : Nat) : P.R:=
  if lt:i+1<n then (P.inverse_bracket one hd big i lt).choose else 0

theorem low_inverse {n : Nat} (P : Place K n) (big : 2≤n) (i : Nat) (lt : i+1<n) :
    P.rel one hd big ((nodes one hd (by decide:1<2)).inv i) (regularInverse one hd P big i) ∧
      factor P.α (i+1)*regularInverse one hd P big i=1:=by
  rw [regularInverse,dif_pos lt];exact (P.inverse_bracket one hd big i lt).choose_spec

theorem heads_at_place {n : Nat} (P : Place K n) (big : 2≤n) (s : Nat) (small : s<2^n) :
    let M:=mapNodes constants (nodes one hd (by decide:1<2))
    ∃T,EqCoeffs (P.rel one hd big) (interpolator M (X 1) s) T:=by
  let N:=nodes one hd (by decide:1<2)
  let M:=mapNodes constants N
  let rel:=P.laws one hd big;let E:=P.rel one hd big;let sr:=series_rel rel
  let α:=P.α;let u:=regularInverse one hd P big
  have at₀ : EqCoeffs E M.t (Lift α):=mono_rel rel 0 (P.theta one hd big)
  have var : EqCoeffs E (X 1) (X 1):=mono_rel rel 1 rel.one
  have src : (1:Series P.R)+1=0:=((constants.add 1 1).symm.trans (congrArg constants.cast P.characteristic)).trans constants.zero
  have low (j : Nat) (jp:0<j) (jb:j<n) : ∃v,EqCoeffs E (g M (X 1) j) v:=by
    have inv (i : Nat) (il:i<j) : EqCoeffs E (M.inv i) (Lift (u i)):=mono_rel rel 0 (low_inverse one hd P big i (by omega)).1
    exact ⟨_,sr.mul (invD_relation sr M (fun i=>Lift (u i)) j inv) (numerator_relation sr M (X 1) (Lift α) (X 1) at₀ var src (binary_frobenius src) j)⟩
  exact regular_head sr M (X 1) n low s small

theorem heads_at_cardinality {q n : Nat} (hq : 1<q) (q2 : q=2) (P : Place K n) (big : 2≤n)
    (s : Nat) (small : s<2^n) :
    ∃T,EqCoeffs (P.rel one hd big) (headPoly one hd hq s).val T:=by
  subst q;rw [head_val];exact heads_at_place one hd P big s small

end MZV.ThakurVisibility.BinaryPole
