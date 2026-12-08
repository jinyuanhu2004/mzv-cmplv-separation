import ThakurBinaryWitnessPlace
import CarlitzBaseChange

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace Carlitz.BaseChange ValueAlgebra CarlitzPellarin
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]

def band (α:R) (d : Nat) : Nat→Nat→Series R
  | _,0=>1
  | s,r+1=>powK (1-monomial (2^s) α) d*band α d (s+1) r

theorem band_map (F:ScalarMap K R) (α:K) (d s r:Nat) :
    (seriesMap F).cast (band α d s r)=band (F.cast α) d s r:=by
  induction r generalizing s with
  | zero=>exact (seriesMap F).one
  | succ r ih=>simp only [band,(seriesMap F).mul,(seriesMap F).pow,map_sub,(seriesMap F).one,mono,ih]

private theorem band_universal (d s r:Nat) :
    band (Polynomial.Z : Poly K).val d s r=Reversed.product (K:=K) 2 1 d s r:=by
  induction r generalizing s with
  | zero=>rfl
  | succ r ih=>simp only [band,Reversed.product,Nat.one_mul,ih];rfl

private theorem map_spread (F:ScalarMap K R) (S : Series K) :
    (seriesMap F).cast (spread 2 S)=spread 2 ((seriesMap F).cast S):=by
  apply Series.ext;funext n
  change F.cast (if n%2=0 then _ else 0)=if n%2=0 then _ else 0
  split <;> first | rfl | exact F.zero

private theorem map_step (F:ScalarMap K R) (α:K) (d r:Nat) :
    (seriesMap F).cast (powK (1-monomial 1 α) d*spread 2 (band α d 0 r))=
    powK (1-monomial 1 (F.cast α)) d*spread 2 (band (F.cast α) d 0 r):=by
  rw [(seriesMap F).mul,(seriesMap F).pow,map_sub,(seriesMap F).one,mono,map_spread,band_map]

theorem band_fixed (α:R) (d n i:Nat) (pos:0<n) (small:i<2^n) :
    (band α d 0 n).coeff i=(powK (1-monomial 1 α) d*spread 2 (band α d 0 n)).coeff i:=by
  let a:Poly R:=Polynomial.Z
  let E:=Polynomial.evaluate α
  let I:=@Polynomial.incl R _
  have source : (band a d 0 n).coeff i=(powK (1-monomial 1 a) d*spread 2 (band a d 0 n)).coeff i:=by
    apply Subtype.ext
    change ((seriesMap I).cast (band a d 0 n)).coeff i=((seriesMap I).cast (powK (1-monomial 1 a) d*spread 2 (band a d 0 n))).coeff i
    rw [band_map,map_step]
    change (band (Polynomial.Z:Poly R).val d 0 n).coeff i=_
    rw [band_universal]
    change _=(powK (1-Reversed.bi 1 1) d*Reversed.spread 2 (band (Polynomial.Z:Poly R).val d 0 n)).coeff i
    rw [band_universal]
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    subst n;exact Reversed.fixed_product (by decide : 1<2) d j i small
  have atα:=congrArg E.cast source
  change ((seriesMap E).cast (band a d 0 n)).coeff i=((seriesMap E).cast (powK (1-monomial 1 a) d*spread 2 (band a d 0 n))).coeff i at atα
  rw [band_map,map_step,Polynomial.eval_Z] at atα
  exact atα

theorem band_zero (α:R) (d s r:Nat) : (band α d s r).coeff 0=1:=by
  have b:(1-monomial (2^s) α:Series R).coeff 0=1:=by
    change 1-(if 0=2^s then α else 0)=1
    rw [if_neg (Ne.symm (Nat.ne_of_gt (Nat.pow_pos (by decide)))),sub_eq_add_neg,neg_zero,add_zero]
  induction r generalizing s with
  | zero=>rfl
  | succ r ih=>
    rw [band,mul_constant,ih _ (by
      change 1-(if 0=2^(s+1) then α else 0)=1
      rw [if_neg (Ne.symm (Nat.ne_of_gt (Nat.pow_pos (by decide)))),sub_eq_add_neg,neg_zero,add_zero]),mul_one]
    change constantTerm.cast (powK (1-monomial _ _) d)=_
    rw [constantTerm.pow];change powK ((1-monomial (2^s) α:Series R).coeff 0) d=1;rw [b,pow_one_base]

theorem detecting_band (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {n d:Nat} (large:3≤n) (dp:0<d) (small:2*d<2^n) (nondyadic:¬∃b,d=2^b) :
    ∃P:Place K n, ∃i,2^n-d<i ∧ i<2^n ∧ HasUnitInverse ((band P.α d 0 n).coeff i):=by
  have ch:=characteristic_of_prime_power A one hd BinaryShape.prime_two (f:=1) (by simpa using size)
  obtain ⟨i,lo,hi,nz,bd⟩:=multidigit_witness (n:=n) one hd ch dp (by omega) nondyadic
  let V:Poly K:=(band Polynomial.Z d 0 n).coeff i
  have eq:V.val=(Reversed.product (K:=K) 2 1 d 0 n).coeff i:=by
    change ((seriesMap Polynomial.incl).cast (band Polynomial.Z d 0 n)).coeff i=_
    rw [band_map];exact congrArg (fun S : Reversed.Bi K=>S.coeff i) (band_universal d 0 n)
  have vn:V≠0:=fun z=>nz (eq.symm.trans (congrArg Subtype.val z))
  obtain ⟨P,J,atα,_,unit⟩:=detecting_place A one hd size large V vn (eq ▸ bd) (by omega)
  refine ⟨P,i,lo,hi,?_⟩
  have e:=congrArg (fun S : Series P.R=>S.coeff i) (band_map J (Polynomial.Z : Poly K) d 0 n)
  change J.cast V=(band _ d 0 n).coeff i at e
  rwa [←atα,←e]

end MZV.ThakurVisibility.BinaryPrime
