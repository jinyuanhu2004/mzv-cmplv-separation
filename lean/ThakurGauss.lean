import SheatsTheorem
import CarlitzInterpolationAmbient
/-! Valuations of the actual Thakur interpolation polynomials on the
Frobenius nodes. Fraction orders use the original infinity variable x. -/
namespace MZV.ThakurGauss
open Thakur CutoffRing Joint Carlitz ValueAlgebra FieldMoments
  CarlitzInterpolation CarlitzInterpolationAmbient GeneralGrowth

variable {K : Type u} [CutoffRing K]
def FractionOrder (hd : DomainLaw K) (v : Ambient K hd) (t : Int) : Prop :=
  ∃ a b : Series K, ∃ nz : b≠0, ∃ i j : Nat,
    HasXOrder a i ∧ HasXOrder b j ∧ v=frac hd a b nz ∧ t=(i:Int)-(j:Int)

private theorem index_unique {s : Series K} {i j : Nat} (a : HasXOrder s i) (b : HasXOrder s j) : i=j := by
  cases Nat.lt_trichotomy i j with
  | inl h => exact False.elim (a.2 (b.1 _ h))
  | inr h => exact h.elim id (fun lt => False.elim (b.2 (a.1 _ lt)))

theorem order_unique {hd : DomainLaw K} {v : Ambient K hd} {t u : Int}
    (a : FractionOrder hd v t) (b : FractionOrder hd v u) : t=u := by
  obtain ⟨A,B,bn,i,j,oi,oj,va,rfl⟩ := a
  obtain ⟨C,D,dn,k,l,ok,ol,vb,rfl⟩ := b
  have eq := Quotient.exact (va.symm.trans vb)
  change A*D=C*B at eq
  have h := hasXOrder_mul hd oi ol
  rw [eq] at h
  have same := index_unique h (hasXOrder_mul hd ok oj)
  omega

section
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

theorem evaluation_fraction (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n k : Nat) :
    ∃nz : degreeFactor (K:=K) A.elems.length n (k+1)≠0,
    interpolator (nodes one hd hq) (CarlitzSubspace.iterate A.elems.length (theta one hd) n) k=
    frac hd (powerSum A n (k+1)) (degreeFactor A.elems.length n (k+1)) nz := by
  let q := A.elems.length
  let den := degreeFactor (K:=K) q n (k+1)
  let num := powerSum A n (k+1)
  have oh := degreeFactor_order one hd q n (k+1)
  have nz : den≠0 := fun e => oh.2 (congrArg (fun s : Series K => s.coeff _) e)
  refine ⟨nz,?_⟩
  let v := interpolator (nodes one hd hq) (CarlitzSubspace.iterate q (theta one hd) n) k
  have val : (incl one hd).cast num=(incl one hd).cast den*v :=
    powerSum_from_interpolator one hd A hp size hq n k
  have aux (z : Coefficient one hd) (eq : (incl one hd).cast num=(incl one hd).cast den*z) :
      z=frac hd num den nz := by
    induction z using Quotient.inductionOn with
    | _ r =>
      have cross := Quotient.exact eq
      change num*(1*r.den)=(den*r.num)*1 at cross
      rw [FiniteFieldAverage.one_mul,mul_one,mul_comm den r.num] at cross
      exact Quotient.sound cross.symm
  exact aux v val

theorem evaluation_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n k : Nat) :
    FractionOrder hd (interpolator (R:=Coefficient one hd) (nodes one hd hq)
      (CarlitzSubspace.iterate A.elems.length (theta one hd) n) k)
      ((degreeOrder A one hd (k+1) n : Int)-(ellDegree A.elems.length n*(k+1) : Nat)) := by
  obtain ⟨nz,eq⟩ := evaluation_fraction one hd A hp size hq n k
  exact ⟨_,_,nz,_,_,degreeOrder_spec A one hd (by omega) n,
    degreeFactor_order one hd _ _ _,eq,rfl⟩

theorem evaluation_minimum (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (d k : Nat) :
    ∃ ks,Least p A.elems.length (k+1) d ks ∧
    FractionOrder hd (interpolator (R:=Coefficient one hd) (nodes one hd hq) (CarlitzSubspace.iterate A.elems.length (theta one hd) d) k)
      (((d*(k+1)+offsetCost 0 ks : Nat) : Int)-(ellDegree A.elems.length d*(k+1) : Nat)) := by
  have hf : 0<f := by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
  have ch := characteristic_of_prime_power A one hd hp size
  have H : FiniteUniqueMinimum p A.elems.length := size ▸ SheatsExchange.finite_unique_minimum hp.1 hf
  obtain ⟨ks,hks⟩ := least_from_finite hp.1 (by omega : 0<k+1) H
    (has_admissible A hp.1 hq ch one hd (k+1) d (by omega))
  have e := index_unique (degreeOrder_spec A one hd (s:=k+1) (by omega) d)
    (order_from_least A hp.1 hq ch one hd (by omega) hks)
  refine ⟨ks,hks,?_⟩
  rw [←e]
  exact evaluation_order one hd A hp size hq d k

end
end MZV.ThakurGauss
