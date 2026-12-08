import ThakurLargerTheorem
import ThakurExceptionalValues

namespace MZV.Thakur.FrobeniusDescent
open Carlitz CarlitzCanonical CutoffRing Joint WordCuts

/-- The explicit larger-field list is closed under taking nonempty tails. -/
theorem LargerFamily.tail {p q f a : Nat} (size : q=p^f) (hq : 1<q) {T : Word}
    (family : LargerFamily p q (a::T)) (ne : T≠[]) : LargerFamily p q T := by
  cases family with
  | singleton=>exact False.elim (ne rfl)
  | diagonal b=>exact .singleton ((q-1)*p^b)
  | exceptional i j=>
    have d : q-1∣q^(j+1+2)-1:=by simpa only [Nat.mul_one] using power_gap_div hq (j+1+2) 1
    obtain ⟨t,eq⟩:=Nat.dvd_sub d (Nat.dvd_mul_right (q-1) (q^(j+1)))
    rw [eq,Nat.mul_assoc];exact .singleton _
  | canonical b k r=>
    let B:=q^(k+1)*p^b
    have rad : B=p^(f*(k+1)+b):=by dsimp [B];rw [size,Nat.pow_add p (f*(k+1)) b,Nat.pow_mul]
    cases r with
    | zero=>
      change LargerFamily p q [q*B-B]
      have eq : q*B-B=(q-1)*B:=by rw [Nat.sub_mul,Nat.one_mul]
      rw [eq];exact .singleton B
    | succ r=>
      change LargerFamily p q (word q (q*B) B (r+1))
      rw [rad]
      simpa only [Nat.zero_add,Nat.pow_one] using
        LargerFamily.canonical (p:=p) (q:=q) (f*(k+1)+b) 0 r

theorem LargerFamily.suffix {p q f : Nat} (size : q=p^f) (hq : 1<q) (U T : Word)
    (family : LargerFamily p q (U++T)) (ne : T≠[]) : LargerFamily p q T := by
  induction U with
  | nil=>exact family
  | cons a U ih=>
    apply ih
    exact family.tail size hq (fun z=>ne (List.append_eq_nil_iff.mp z).2)

/-- This characterization of simultaneous Eulerianity of all nonempty
suffixes uses only the finite-field hypotheses. -/
theorem eulerian_suffixes_iff_family {K : Type u} [CutoffRing K] (A : Alphabet K)
    (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : A.elems.length=p^f) (hq : 2<A.elems.length) {W : Word} (pos : Positive W) (ne : W≠[]) :
    (∀U T : Word,W=U++T → T≠[] → Weak.Eulerian A T) ↔ LargerFamily p A.elems.length W := by
  refine ⟨strict_families A one hd hp size hq pos ne,?_⟩
  rintro fam U T rfl nz
  have pt : Positive T:=fun x hx=>pos x (List.mem_append_right U hx)
  exact ThakurGauss.larger_family_eulerian one hd A hp size (by omega) pt (fam.suffix size (by omega) U T nz)

end MZV.Thakur.FrobeniusDescent

namespace MZV.ValueAlgebra.Context
open Thakur Thakur.FrobeniusDescent CutoffRing FieldMoments Joint WordCuts
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

theorem mzv_larger_classification (hq : 2<C.A.elems.length) {W : Word} (pos : Positive W) (ne : W≠[]) :
    Weak.Eulerian C.A W ↔ LargerFamily p C.A.elems.length W :=
  ⟨C.mzv_larger_family hp size h sp zr lr hq pos ne,
    ThakurGauss.larger_family_eulerian C.one C.domain C.A hp size C.large pos⟩

end MZV.ValueAlgebra.Context
