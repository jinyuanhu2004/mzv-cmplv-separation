import ThakurJointLarger
import ThakurBinaryAllPairs

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz CutoffRing Joint FieldMoments WordCuts
variable {K : Type u} [CutoffRing K]

/-- The order of a two-element field has a unique prime-power presentation. -/
private theorem binary_parameters {p f : Nat} (hp : PrimeBase p) (card : p^f=2) :
    p=2 ∧ f=1 := by
  have pp:=hp.1
  cases f with
  | zero=>simp at card
  | succ f=>
    have bd:=Nat.pow_le_pow_right (show 0<p by omega) (show 1≤f+1 by omega)
    rw [Nat.pow_one,card] at bd
    have p2:p=2:=by omega
    subst p
    refine ⟨rfl,?_⟩
    cases f with
    | zero=>rfl
    | succ k=>
      have more:=Nat.pow_le_pow_right (by decide:0<2) (show 2≤k+1+1 by omega)
      omega

/-- For every finite field, two strict Thakur MZVs are proportional over the
constant field precisely when their words agree and the scalar is one.
The same assertion holds for strict Carlitz polylogarithms at ones.
The four algebraic premises are explicit for the actual value algebra. -/
theorem joint_all_finite_fields (C : Context K) {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h) :
    Separation (zeta C.A) ∧ Separation (Carlitz.li (K:=K) C.A.elems.length) := by
  by_cases large:2<C.A.elems.length
  · exact C.joint_larger hp size h sp zr lr large
  · have card:C.A.elems.length=2:=by have:=C.large;omega
    obtain ⟨rfl,rfl⟩:=binary_parameters hp (size.symm.trans card)
    exact C.joint_binary_all_pairs card h sp zr lr

/-- A two-term relation with both coefficients nonzero is the cancellation
of two copies of a single indexed value. -/
def TwoTermRelations (e : Evaluation K) : Prop :=
  ∀ I J : Word, I≠[] → J≠[] → WordCuts.Positive I → WordCuts.Positive J →
    ∀ a b : K, a≠0 → b≠0 → (scale a (e I)+scale b (e J)=0 ↔ I=J ∧ a+b=0)

open FiniteFieldAverage

theorem two_term_of_separation (C : Context K) {e : Evaluation K} (sep : Separation e) :
    TwoTermRelations e := by
  intro I J ni nj pi pj a b na nb
  constructor
  · intro relation
    let d:=powK a (C.A.elems.length-2)
    have inv:a*d=1:=by
      change powK a ((C.A.elems.length-2)+1)=1
      rw [show C.A.elems.length-2+1=C.A.elems.length-1 by have:=C.large;omega]
      exact fermat C.A C.one C.domain na
    have nd:d≠0:=by intro z;rw [z,mul_zero] at inv;exact C.one inv.symm
    have nz:-b≠0:=by intro z;apply nb;rw [←negneg b,z,neg_zero]
    have same:e I=scale (d*(-b)) (e J):=by
      apply Series.ext;funext n
      have coeff:=congrArg (fun u:Series K=>u.coeff n) relation
      change a*(e I).coeff n+b*(e J).coeff n=0 at coeff
      have line:=neg_unique coeff
      rw [←neg_mul] at line
      change (e I).coeff n=d*(-b)*(e J).coeff n
      rw [mul_assoc,←line,←mul_assoc,mul_comm d a,inv,one_mul]
    obtain ⟨eq,unit⟩:=(sep I J ni nj pi pj _ (C.domain _ _ nd nz)).mp same
    have sign:=congrArg (a*·) unit
    change a*(d*(-b))=a*1 at sign
    rw [←mul_assoc,inv,one_mul,mul_one] at sign
    exact ⟨eq,by rw [←sign,left_neg]⟩
  · rintro ⟨rfl,zero⟩
    apply Series.ext;funext n
    change a*(e I).coeff n+b*(e I).coeff n=0
    rw [←add_mul,zero,zero_mul]

theorem joint_two_term_relations (C : Context K) {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h) :
    TwoTermRelations (zeta C.A) ∧ TwoTermRelations (Carlitz.li (K:=K) C.A.elems.length) := by
  obtain ⟨mz,li⟩:=C.joint_all_finite_fields hp size h sp zr lr
  exact ⟨C.two_term_of_separation mz,C.two_term_of_separation li⟩

end MZV.ValueAlgebra.Context
