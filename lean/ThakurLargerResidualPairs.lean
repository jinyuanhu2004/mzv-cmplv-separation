import ThakurLargerClassification
import ThakurRegularDoublePairs
import ThakurCanonicalPair
import ThakurSingletonDiagonal

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical ThakurGauss CutoffRing Joint WordCuts FiniteFieldAverage FieldMoments
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (C : Context K)
local notation "q₀" => C.A.elems.length

private theorem directed_link {I J : Word} (rel : Linked (zeta C.A) I J) :
    Ordered (zeta C.A) I J := by
  rcases rel.2.2.2.2 with dir|⟨c,nz,e⟩
  · exact dir
  · let k:=powK c (q₀-2)
    have inv : c*k=1:=by change powK c (q₀-2+1)=1;rw [show q₀-2+1=q₀-1 by have :=C.large;omega];exact fermat C.A C.one C.domain nz
    have nk : k≠0:=by intro z;rw [z,mul_zero] at inv;exact C.one inv.symm
    refine ⟨k,nk,?_⟩;apply Series.ext;funext i
    change (zeta C.A I).coeff i=k*(zeta C.A J).coeff i
    rw [e];change _=k*(c*(zeta C.A I).coeff i)
    rw [←mul_assoc,mul_comm k c,inv,one_mul]

/-- Data forced by a proportionality after an arbitrary common prefix.
Both orientations of the strict period are needed for asymmetric tails. -/
structure FamilyCollision (P I J : Word) (a b : Nat) : Prop where
  unequal : a≠b
  weight : a+1+I.sum=b+1+J.sum
  pref : Positive P
  link : Linked (zeta C.A) (P++(a+1)::I) (P++(b+1)::J)
  forward : ∃c:K,c≠0 ∧ Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual C.A (a+1) (b+1) I J c)
  backward : ∃c:K,c≠0 ∧ Jets.PeriodLine q₀ (b+1+J.sum) (strictResidual C.A (b+1) (a+1) J I c)

theorem FamilyCollision.swap {P I J : Word} {a b : Nat} (d : FamilyCollision C P I J a b) :
    FamilyCollision C P J I b a:=⟨Ne.symm d.unequal,d.weight.symm,d.pref,d.link.symm,d.backward,d.forward⟩

variable {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
  (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size

private theorem family_gap (i k : Nat) : p^i<q₀^(k+1)*p^i:=by
  have qq:=C.large
  have pp : 0<p^i:=Nat.pow_pos (by have:=hp.1;omega)
  have pow : 1<q₀^(k+1):=Nat.lt_of_lt_of_le qq (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q₀ by omega) (show 1≤k+1 by omega))
  simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right pow pp

include h sp zr lr
theorem family_collision_of_link {P I J : Word} {a b : Nat} (ne : a≠b) (wt : a+1+I.sum=b+1+J.sum)
    (pp : Positive P) (pi : Positive I) (pj : Positive J) (fi : LargerFamily p q₀ I) (fj : LargerFamily p q₀ J)
    (rel : Linked (zeta C.A) (P++(a+1)::I) (P++(b+1)::J)) : FamilyCollision C P I J a b := by
  have ei:=larger_family_eulerian C.one C.domain C.A hp size C.large pi fi
  have ej:=larger_family_eulerian C.one C.domain C.A hp size C.large pj fj
  obtain ⟨c,nz,ce⟩:=directed_link C rel
  obtain ⟨k,nk,ke⟩:=directed_link C rel.symm
  exact ⟨ne,wt,pp,rel,⟨c,nz,C.strict_residual_of_euler hp size h sp zr lr (by omega) (by omega) pi pj pp wt ei ej ce⟩,
    ⟨k,nk,C.strict_residual_of_euler hp size h sp zr lr (by omega) (by omega) pj pi pp wt.symm ej ei ke⟩⟩

private theorem two_canonical {P : Word} {a b : Nat} (large : 2<q₀) (i k r j l s : Nat)
    (d : FamilyCollision C P (word q₀ (q₀^(k+1)*p^i) (p^i) (r+1)) (word q₀ (q₀^(l+1)*p^j) (p^j) (s+1)) a b) : False := by
  obtain ⟨c,nz,e⟩:=directed_link C d.link
  have eq:=(C.canonical_pair_separation hp size h sp zr lr ⟨i,rfl⟩ ⟨j,rfl⟩ k l (r+1) (s+1) a b rfl rfl
    (family_gap C hp size i k) (family_gap C hp size j l) large P d.pref c nz).mp e
  exact d.unequal (Nat.succ.inj (List.cons.inj eq.1).1)

omit h sp zr lr in
private theorem exceptional_canonical {P : Word} {a b : Nat} (large : 2<q₀) (i j x k r : Nat)
    (d : FamilyCollision C P [(q₀-1)*(q₀^(j+1)*p^i),(q₀^(j+1+2)-1-(q₀-1)*q₀^(j+1))*p^i]
      (word q₀ (q₀^(k+1)*p^x) (p^x) (r+1)) a b) : False := by
  obtain ⟨c,nz,per⟩:=d.forward
  cases r with
  | zero=>
    have e:=exceptional_profiled_double C.one C.domain C.A hp size C.large i j
    have w:=canonical_profiled_double C.one C.domain C.A hp size C.large ⟨x,rfl⟩ k rfl (family_gap C hp size x k)
    exact profiled_double_disjoint C.one C.domain C.A hp size C.large e w (Or.inl rfl) a b d.unequal d.weight c nz per P d.link
  | succ r=>
    exact exceptional_canonical_deeper C.one C.domain C.A hp size C.large ⟨x,rfl⟩ k r i j a b rfl
      (family_gap C hp size x k) large c nz d.weight per P d.link

/-- All pairs of nonsingleton tails on the larger-field list are separated
at their first unequal heads, over every characteristic. -/
theorem nonsingleton_families_disjoint (large : 2<q₀) {P I J : Word} {a b : Nat}
    (fi : LargerFamily p q₀ I) (fj : LargerFamily p q₀ J) (di : 1<I.length) (dj : 1<J.length)
    (d : FamilyCollision C P I J a b) : False := by
  obtain ⟨c,nz,forward⟩:=d.forward
  obtain ⟨k,nk,back⟩:=d.backward
  have wt:=d.weight
  have neq:=d.unequal
  cases fi with
  | singleton i=>simp at di
  | canonical i j r=>
    cases fj with
    | singleton x=>simp at dj
    | canonical x y s=>
      exact two_canonical C hp size h sp zr lr large i j r x y s d
    | diagonal x=>
      exact diagonal_canonical_disjoint C.one C.domain C.A hp size C.large ⟨i,rfl⟩ j r x b a rfl
        (family_gap C hp size i j) large k nk wt.symm back
    | exceptional x y=>
      exact exceptional_canonical C hp size large x y i j r (d.swap C)
  | diagonal i=>
    cases fj with
    | singleton x=>simp at dj
    | canonical x y r=>
      exact diagonal_canonical_disjoint C.one C.domain C.A hp size C.large ⟨x,rfl⟩ y r i a b rfl
        (family_gap C hp size x y) large c nz wt forward
    | diagonal j=>
      exact neq (Nat.succ.inj (List.cons.inj (diagonal_pair_identical C.one C.domain C.A hp size C.large
        i j a b c nz wt forward)).1)
    | exceptional x y=>
      exact exceptional_families_disjoint C.one C.domain C.A hp size C.large i y x a b large c nz wt forward
  | exceptional i j=>
    cases fj with
    | singleton x=>simp at dj
    | canonical x y r=>
      exact exceptional_canonical C hp size large i j x y r d
    | diagonal x=>
      exact exceptional_families_disjoint C.one C.domain C.A hp size C.large x j i b a large k nk wt.symm back
    | exceptional x y=>
      exact profiled_double_disjoint C.one C.domain C.A hp size C.large
        (exceptional_profiled_double C.one C.domain C.A hp size C.large i j)
        (exceptional_profiled_double C.one C.domain C.A hp size C.large x y) (Or.inl rfl) a b neq wt c nz forward P d.link


omit hp size h sp zr lr in
theorem singleton_of_short_family {I : Word} (fam : LargerFamily p q₀ I) (short : I.length≤1) :
    ∃n,I=[(q₀-1)*n] := by
  cases fam with
  | singleton n=>
    exact ⟨n,rfl⟩
  | canonical i k r=>simp [word,suffix] at short
  | diagonal i=>simp at short
  | exceptional i j=>simp at short

/-- At q>2 the only remaining type of collision has one singleton tail.
The longer tail can be any nonsingleton entry of the explicit list. -/
theorem joint_larger_of_singleton_comparison (large : 2<q₀)
    (single : ∀(P W : Word) (a b n : Nat),0<n → Positive W → LargerFamily p q₀ W → 1<W.length →
      ¬FamilyCollision C P [(q₀-1)*n] W a b) :
    Separation (zeta C.A) ∧ Separation (li (K:=K) q₀) := by
  apply C.joint_larger_of_family_comparison hp size h sp zr lr large
  intro P a b I J pp pa ab pi pj wt _ _ deep fi fj rel
  cases a with
  | zero=>omega
  | succ a=>
    cases b with
    | zero=>omega
    | succ b=>
      have collision:=family_collision_of_link C hp size h sp zr lr (a:=a) (b:=b) (by omega) wt pp pi pj fi fj rel
      by_cases di : 1<I.length
      · by_cases dj : 1<J.length
        · exact C.nonsingleton_families_disjoint hp size h sp zr lr large fi fj di dj collision
        · obtain ⟨n,rfl⟩:=singleton_of_short_family C fj (by omega)
          have hn:0<n:=by have e:=pj ((q₀-1)*n) (by simp);cases n <;> simp_all
          exact single P I b a n hn pi fi di (collision.swap C)
      · obtain ⟨n,rfl⟩:=singleton_of_short_family C fi (by omega)
        have hn:0<n:=by have e:=pi ((q₀-1)*n) (by simp);cases n <;> simp_all
        have dj : 1<J.length:=deep.resolve_left di
        exact single P J a b n hn pj fj dj collision


/-- For odd characteristic the explicit families exhaust all residual cases.
The only structural inputs are the common grading and spanning facts and
the two coaction descent laws for actual evaluations. -/
theorem joint_odd_characteristic (odd : 3≤p) :
    Separation (zeta C.A) ∧ Separation (li (K:=K) q₀) := by
  have large : 2<q₀:=by
    cases f with
    | zero=>simp at size;have :=C.large;omega
    | succ f=>rw [size,Nat.pow_succ'];exact Nat.lt_of_lt_of_le odd (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  apply C.joint_larger_of_singleton_comparison hp size h sp zr lr large
  intro P W a b n pn _ fam len d
  obtain ⟨lam,nz,per⟩:=d.forward
  have wt:=d.weight
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at wt per
  cases fam with
  | singleton j=>simp at len
  | canonical i k r=>
    obtain ⟨scalar,ns,eq⟩:=directed_link C d.link
    exact C.singleton_canonical_separation hp size h sp zr lr ⟨i,rfl⟩ k r a b rfl
      (family_gap C hp size i k) pn large (fun _=>Or.inr odd) scalar ns P d.pref eq
  | diagonal i=>
    exact singleton_diagonal_of_period C.one C.domain C.A hp size C.large i n a b pn large
      (Or.inr odd) lam nz wt per P d.link
  | exceptional i j=>
    exact singleton_exceptional_of_period C.one C.domain C.A hp size C.large i j n a b pn large
      (Or.inr odd) lam nz wt per P d.link

end MZV.ValueAlgebra.Context
