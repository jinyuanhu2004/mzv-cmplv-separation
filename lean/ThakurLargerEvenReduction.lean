import ThakurBinaryFinitePart
import ThakurLargerResidualPairs
import ThakurEvenCollision
import ThakurRetainedGauges

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical ThakurGauss CutoffRing Joint WordCuts FieldMoments
open ThakurVisibility.BinaryShape (prime_two)
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (C : Context K) {f : Nat} (size : C.A.elems.length=2^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length
include size

/-- Classification of the final larger even-field case. The longer tail
has exactly two entries, the common prefix is nonempty, and the two heads
satisfy the strict valuation gap and the explicit exceptional digit pattern. -/
theorem even_singleton_endpoint (large : 2<q₀) {P W : Word} {a b n : Nat} (pn : 0<n)
    (fam : LargerFamily 2 q₀ W) (len : 1<W.length) (d : FamilyCollision C P [(q₀-1)*n] W a b) :
    W.length=2 ∧ ∃H,EvenCollision C.one C.domain C.A (a+1) (b+1) H P := by
  obtain ⟨lam,nz,per⟩:=d.forward
  have wt:=d.weight
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at wt per
  cases fam with
  | singleton=>simp at len
  | canonical i k r=>
    let B:=q₀^(k+1)*2^i
    have gt : 2^i<B:=by
      have g : q₀≤q₀^(k+1):=by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q₀ by omega) (show 1≤k+1 by omega)
      have rise:=Nat.mul_lt_mul_of_pos_right (by omega : 1<q₀^(k+1)) (Nat.pow_pos (by decide : 0<2) (n:=i))
      simpa only [Nat.one_mul] using rise
    cases r with
    | zero=>
      have w:=canonical_regular C.one C.domain C.A prime_two size C.large ⟨i,rfl⟩ k 0 rfl gt
      exact ⟨rfl,B,regular_even_collision C.one C.domain C.A prime_two size large w n a b pn lam nz wt per P d.link⟩
    | succ r=>
      apply False.elim
      exact singleton_canonical_gap C.one C.domain C.A prime_two size C.large ⟨i,rfl⟩ k r a b rfl gt pn large lam nz wt per P d.link
  | diagonal i=>
    exact ⟨rfl,_,diagonal_even_collision C.one C.domain C.A prime_two size large i n a b pn lam nz wt per P d.link⟩
  | exceptional i j=>
    exact ⟨rfl,_,regular_even_collision C.one C.domain C.A prime_two size large
      (exceptional_regular C.one C.domain C.A prime_two size C.large i j) n a b pn lam nz wt per P d.link⟩

include h sp zr lr
theorem joint_larger_even_of_retained_comparison (large : 2<q₀)
    (retained : ∀(P W : Word) (a b n H : Nat),0<n → Positive W → LargerFamily 2 q₀ W → W.length=2 →
      EvenCollision C.one C.domain C.A (a+1) (b+1) H P → ¬FamilyCollision C P [(q₀-1)*n] W a b) :
    Separation (zeta C.A) ∧ Separation (li (K:=K) q₀) := by
  apply C.joint_larger_of_singleton_comparison prime_two size h sp zr lr large
  intro P W a b n pn pw fam len d
  obtain ⟨two,H,ends⟩:=C.even_singleton_endpoint size large pn fam len d
  exact retained P W a b n H pn pw fam two ends d


private theorem bare_ordered_heads (large : 2<q₀) (a b : Nat) (ab : a<b) (I J : Word)
    (rel : Linked (zeta C.A) ((a+1)::I) ((b+1)::J)) : False := by
  let cuts:=(C.mzv prime_two size).cuts_of_relations h (C.mzv_spans prime_two size sp) zr
    (C.mzv_larger_hidden_suffix prime_two size h sp zr lr large)
  have wt:=cuts.weight rel
  have pi : Positive I:=fun x hx=>rel.2.2.1 x (List.mem_cons_of_mem _ hx)
  have pj : Positive J:=fun x hx=>rel.2.2.2.1 x (List.mem_cons_of_mem _ hx)
  have tails:=residual_tails (hidden:=cuts.hidden) cuts.suffix [] I J (by omega : 0<a+1) (by omega : a+1<b+1)
    (cuts.support rel) wt pj
  have pp : Positive []:=by simp [Positive]
  by_cases empty : J=[]
  · subst J;exact thakur_empty_tail C.A C.one C.domain (SheatsExchange.degree_growth C.A prime_two size C.large C.one C.domain)
      [] (a+1) (b+1) I pp (by omega) (by omega) tails.1 rel
  have family {W : Word} (pos : Positive W) (ne : W≠[]) (hid : cuts.hidden W) : LargerFamily 2 q₀ W:=
    C.mzv_larger_family prime_two size h sp zr lr large pos ne ((C.mzv_larger_visibility prime_two size h sp zr lr large pos ne).mp hid.2)
  have fi:=family pi tails.1 tails.2.1
  have fj:=family pj empty (tails.2.2 empty)
  have d:=C.family_collision_of_link prime_two size h sp zr lr (P:=[]) (a:=a) (b:=b) (by omega) wt pp pi pj fi fj rel
  have si {W Z : Word} {x y : Nat} (short : W.length≤1) (deep : 1<Z.length) (pw : Positive W)
      (fw : LargerFamily 2 q₀ W) (fz : LargerFamily 2 q₀ Z) (cd : FamilyCollision C [] W Z x y) : False:=by
    obtain ⟨n,rfl⟩:=C.singleton_of_short_family fw short
    have pn:0<n:=by cases n <;> simp_all [Positive]
    obtain ⟨_,H,en⟩:=C.even_singleton_endpoint size large pn fz deep cd
    exact en.nonempty rfl
  by_cases di : 1<I.length
  · by_cases dj : 1<J.length
    · exact C.nonsingleton_families_disjoint prime_two size h sp zr lr large fi fj di dj d
    · exact si (by omega) di pj fj fi (d.swap C)
  · by_cases dj : 1<J.length
    · exact si (by omega) dj pi fi fj d
    · have cmp:=finite_field_last_two C.A prime_two size C.large C.one C.domain [] ((a+1)::I) ((b+1)::J) pp
          rel.1 rel.2.1 rel.2.2.1 rel.2.2.2.1 (by simp;omega) (by simp;omega)
      have rev:=finite_field_last_two C.A prime_two size C.large C.one C.domain [] ((b+1)::J) ((a+1)::I) pp
          rel.2.1 rel.1 rel.2.2.2.1 rel.2.2.1 (by simp;omega) (by simp;omega)
      rcases rel.2.2.2.2 with ⟨c,nz,eq⟩|⟨c,nz,eq⟩
      · have e:=(List.cons.inj ((cmp c nz).mp eq).1).1;omega
      · have e:=(List.cons.inj ((rev c nz).mp eq).1).1;omega

/-- Over any larger field of characteristic two, an actual proportionality
of nonempty positive words forces equality of their first entries. -/
theorem mzv_even_first_entry (large : 2<q₀) {a b : Nat} {I J : Word}
    (rel : Linked (zeta C.A) (a::I) (b::J)) : a=b := by
  have pa:=rel.2.2.1 a (List.mem_cons_self ..)
  have pb:=rel.2.2.2.1 b (List.mem_cons_self ..)
  cases a with
  | zero=>omega
  | succ a=>
    cases b with
    | zero=>omega
    | succ b=>
      apply Nat.le_antisymm
      · apply Nat.le_of_not_gt;intro lt
        exact bare_ordered_heads C size h sp zr lr large b a (by omega) J I rel.symm
      · apply Nat.le_of_not_gt;intro lt
        exact bare_ordered_heads C size h sp zr lr large a b (by omega) I J rel

end MZV.ValueAlgebra.Context
