import CarlitzCanonicalAdjacent
import SheatsTheorem

/-! Canonical residual comparisons over an arbitrary finite field. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments Joint GeneralGrowth WordCuts
variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (dom : DomainLaw K)
include one dom

omit one dom [CutoffRing K] in
theorem field_minimum (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) : FiniteUniqueMinimum p A.elems.length := by
  have hf : 0<f := by by_cases z : f=0 <;> simp_all <;> omega
  rw [size];exact SheatsExchange.finite_unique_minimum hp.1 hf

/-- An equal-depth canonical pair with nonpositive common head offset. -/
theorem equal_depth_nonpositive (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length)
    {h H B a b : Nat} (hh : ∃ j,h=p^j) (hH : ∃ j,H=p^j) (inc : h<H) (top : H<B)
    (small : ∃ k,B=A.elems.length^k*h) (large : ∃ k,B=A.elems.length^k*H)
    (pa : 0<a) (ah : a≤h) (pair : b+h=a+H) (u : Word) (r : Nat) :
    ¬Linked (zeta A) (u++a::word A.elems.length B h r) (u++b::word A.elems.length B H r) :=
  nonpositive_offset one dom A hp size hq (field_minimum A hp size hq) hh hH inc top small large pa ah pair u r

/-- An infinite periodic family of separated positive offsets, including every a≤h. -/
theorem equal_depth_digit_window (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length)
    {h H B a b : Nat} (hh : ∃ j,h=p^j) (hH : ∃ j,H=p^j) (inc : h<H) (top : H<B)
    (small : ∃ k,B=A.elems.length^k*h) (large : ∃ k,B=A.elems.length^k*H)
    (pa : 0<a) (room : (a-1)%H<h) (pair : b+h=a+H) (u : Word) (r : Nat) :
    ¬Linked (zeta A) (u++a::word A.elems.length B h r) (u++b::word A.elems.length B H r) :=
  equal_depth_of_digits one dom A hp size hq (field_minimum A hp size hq) hh hH inc top small large pa (by omega)
    (periodic_head_digits hp.1 hh hH inc pa room pair) u r

/-- A canonical depth gap of at least two in the small-head range. -/
theorem depth_gap (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (ge : 3≤A.elems.length)
    {B C g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sb : ∃ k,B=A.elems.length^k*g) (sc : ∃ k,C=A.elems.length^k*h) (gb : g<B) (hc : h<C)
    (r m : Nat) (scaleB : B=A.elems.length*(A.elems.length*(A.elems.length^m*C)))
    (cap : a≤(A.elems.length+1)*(A.elems.length^m*C)) (u : Word) :
    ¬Linked (zeta A) (u++a::word A.elems.length B g r) (u++b::word A.elems.length C h (m+(r+2))) :=
  depth_gap_two one dom A hp size ge (field_minimum A hp size (by omega)) hg hh sb sc gb hc r m scaleB cap u

/-- For adjacent canonical residuals, the degree-one bound suffices. -/
theorem adjacent_first_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    {H g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sh : ∃ k,A.elems.length*H=A.elems.length^k*g) (lh : ∃ k,H=A.elems.length^k*h)
    (sg : g<A.elems.length*H) (long : h<H) (ea : A.elems.length-1∣a)
    (first : degreeOrder A one dom a 1≤(A.elems.length-1)*H) (r : Nat) (u : Word) :
    ¬Linked (zeta A) (u++a::word A.elems.length (A.elems.length*H) g r)
      (u++b::word A.elems.length H h (r+1)) :=
  adjacent_of_first one dom A hp size hq (field_minimum A hp size hq) hg hh sh lh sg long ea first r u

/-- Adjacent canonical residuals compared directly from their indices. -/
theorem adjacent_small_head (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    {H g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sh : ∃ k,A.elems.length*H=A.elems.length^k*g) (lh : ∃ k,H=A.elems.length^k*h)
    (sg : g<A.elems.length*H) (long : h<H) (ea : A.elems.length-1∣a)
    (range : a≤H ∨ (3≤p ∧ a≤2*H)) (strict : a<(A.elems.length-1)*H) (r : Nat) (u : Word) :
    ¬Linked (zeta A) (u++a::word A.elems.length (A.elems.length*H) g r)
      (u++b::word A.elems.length H h (r+1)) := by
  intro rel
  have pa : 0<a := rel.2.2.1 a (List.mem_append_right u (List.mem_cons_self ..))
  have powH : ∃ j,H=p^j := by
    obtain ⟨k,hk⟩ := lh;obtain ⟨j,hj⟩ := hh;exact ⟨f*k+j,by rw [hk,hj,size,Nat.pow_add,Nat.pow_mul]⟩
  have bound := small_first one dom A hp size hq (field_minimum A hp size hq) powH pa ea range strict
  exact adjacent_first_order one dom A hp size hq hg hh sh lh sg long ea bound r u rel

end MZV.CarlitzCanonical

namespace MZV.ImpurePackets
open CutoffRing Thakur Carlitz FieldMoments Joint GeneralGrowth

/-- Unrestricted same-index mixed (zeta, Li) comparison over every finite field. -/
theorem mixed_same_index_all_fields {K : Type u} [CutoffRing K] (A : Alphabet K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    (one : (1:K)≠0) (domain : DomainLaw K)
    (w : List Nat) (positive : ∀ a∈w,0<a) (c : K) (nz : c≠0) :
    zeta A w=scale c (li A.elems.length w) ↔ (∀ a∈w,PureWeight p A.elems.length a) ∧ c=1 :=
  mixed_same_index A hp size hq one domain (CarlitzCanonical.field_minimum A hp size hq) w positive c nz

end MZV.ImpurePackets

