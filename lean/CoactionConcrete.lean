import CarlitzVisibility
import JointSeparation

/-! Domain of the coaction in Tsui, Theorem 4.2, arXiv:2609.30823v1,
and Mishiba, Theorem 1.3.4, arXiv:2601.00300v2. The domain is the
algebra of values over the rational function field. Its elements and
our power-series evaluations meet in the ambient Laurent-series field.
Only the action of constants is needed for this application. -/
namespace MZV.Joint

open WordCuts Thakur CutoffRing
variable {K : Type u} [CutoffRing K]

/-- Z is the value algebra and L the common ambient field. In particular
the embedding of Z may include elements of negative valuation. -/
structure ValueRealization (e : Evaluation K) (Z : Type v) (L : Type w) where
  val : Word → Z
  includeZ : Z → L
  includeSeries : Series K → L
  faithful : ∀ {x y}, includeZ x=includeZ y → x=y
  val_eq : ∀ I, Positive I → includeZ (val I)=includeSeries (e I)
  actZ : K → Z → Z
  actL : K → L → L
  respectZ : ∀ c x, includeZ (actZ c x)=actL c (includeZ x)
  respectSeries : ∀ c x, includeSeries (scale c x)=actL c (includeSeries x)

theorem ValueRealization.reflect_proportional {e : Evaluation K} {Z : Type v} {L : Type w}
    (D : ValueRealization e Z L) {I J : Word} (pi : Positive I) (pj : Positive J)
    {c : K} (rel : e I=scale c (e J)) : D.val I=D.actZ c (D.val J) := by
  apply D.faithful
  rw [D.val_eq I pi,D.respectZ,D.val_eq J pj,rel,D.respectSeries]

private theorem visible_positive {H : Word → Prop} {w : Word} (pw : Positive w) (k : Nat) :
    visible (fun t => Positive t ∧ H t) w k ↔ visible H w k := by
  have pos {t : Word} (ht : atWeight w k=some t) : Positive t := by
    obtain ⟨v,hv⟩ := suffix_of_cut w k ht
    exact fun a ha => pw a (by rw [hv]; exact List.mem_append_right _ ha)
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,fun hH => h ⟨pos ht,hH⟩⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,fun hh => h hh.2⟩

/-- Construct cut data without an ambient-series coaction. The suffix
closure used in the first-unequal-cut argument is only required on genuine
positive indices. The hidden predicate is extended by false on invalid words. -/
def CutData.ofValueAlgebra {e : Evaluation K} {Z : Type v} {L : Type w}
    {X : Type s} [Zero X] [Add X] {H : Word → Prop} (D : ValueRealization e Z L)
    (G : CoactionSupport.Grading X H) (coact : Z → X) (act : K → X → X)
    (linear : ∀ c x, coact (D.actZ c x)=act c (coact x))
    (graded : ∀ c k x, G.proj k (act c x)=act c (G.proj k x))
    (regular : ∀ c : K, c≠0 → ∀ x, act c x=0 ↔ x=0)
    (expand : ∀ w, Positive w → coact (D.val w)=CoactionSupport.deconcat G.tensor [] w)
    (unit : ¬H []) (suffix : ∀ {w v t}, Positive w → H w → w=v++t → t≠[] → H t) :
    CutData e := by
  have cuts {I J : Word} (r : Linked e I J) (k : Nat) : visible H I k ↔ visible H J k := by
    have fwd {A B : Word} (pa : Positive A) (pb : Positive B) (h : Ordered e A B) :
        visible H A k ↔ visible H B k := by
      obtain ⟨c,hc,hr⟩ := h
      exact CoactionSupport.visible_iff_of_proportional G D.val coact (D.actZ c) (act c)
        (linear c) (graded c) (regular c hc) expand pa pb (D.reflect_proportional pa pb hr) k
    rcases r.2.2.2.2 with h|h
    · exact fwd r.2.2.1 r.2.2.2.1 h
    · exact (fwd r.2.2.2.1 r.2.2.1 h).symm
  refine ⟨fun t => Positive t ∧ H t,
    fun r => CoactionSupport.weight_eq_of_visible unit r.2.2.1 r.2.2.2.1 (cuts r),
    fun r k => (visible_positive r.2.2.1 k).trans ((cuts r k).trans (visible_positive r.2.2.2.1 k).symm),?_⟩
  rintro w v t ⟨pw,hw⟩ eqT ne
  exact ⟨fun a ha => pw a (by rw [eqT]; exact List.mem_append_right _ ha),suffix pw hw eqT ne⟩

/-- Once visibility has been proved, the positive-index suffix closure in
CutData.ofValueAlgebra follows from the genuine coaction. The implication
from a primitive tensor to an Eulerian value is unnecessary here. -/
theorem hidden_suffix_of_visibility {X : Type s} [Zero X] [Add X] {H Euler : Word → Prop}
    (G : CoactionSupport.Grading X H) (coact : Word → X)
    (expand : ∀ w, Positive w → coact w=CoactionSupport.deconcat G.tensor [] w)
    (primitive : ∀ w, w≠[] → Positive w → Euler w → coact w=G.tensor w [])
    (vis : ∀ w, w≠[] → Positive w → H w → Euler w)
    {w v t : Word} (pw : Positive w) (hw : H w) (et : w=v++t) (ne : t≠[]) : H t := by
  have nw : w≠[] := by
    intro he
    rw [he] at et
    exact ne (List.append_eq_nil_iff.mp et.symm).2
  have ep := primitive w nw pw (vis w nw pw hw)
  rw [expand _ pw] at ep
  exact Carlitz.hidden_suffix_of_primitive G pw et ne ep

end MZV.Joint

