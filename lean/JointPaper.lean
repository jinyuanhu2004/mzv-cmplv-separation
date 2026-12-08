import JointOrders
import CarlitzJets
import CarlitzVisibility
import DoubleComparison
import OrderCancel

/-! The manuscript's joint theorem with its remaining mathematical inputs
separated by lemma. The degree-one discrepancy is checked on individual
power sums. The empty-tail and two-double deductions are proved here. -/
namespace MZV.Joint

open WordCuts Thakur CutoffRing

variable {K : Type u} [CutoffRing K]

/-- The digit-packet input. A single coefficient separates the two degree-one
head factors before either degree-two factor becomes visible. -/
def PacketBound (A : Alphabet K) (v : Nat → Nat → Nat) : Prop :=
  ∀ {a b}, 0<a → 0<b → a≠b → v a 1 = v b 1 → ∀ c : K, c≠0 → ∃ n,
    (powerSum A 1 a - scale c (powerSum A 1 b)).coeff n ≠ 0 ∧ n<v a 2 ∧ n<v b 2

/-- The remaining equal- and unequal-depth comparisons for Thakur tails.
At least one tail here has length at least two; both are nonempty. -/
def LongerThakurTails (A : Alphabet K) (Z : CutData (zeta A)) : Prop :=
  ∀ {u a b E F}, Positive u → 0<a → a<b → Positive E → Positive F →
    (a::E).sum=(b::F).sum → E≠[] → F≠[] → (1<E.length ∨ 1<F.length) →
    Z.hidden E → Z.hidden F → ¬ Linked (zeta A) (u++a::E) (u++b::F)

theorem thakur_residuals_of_comparisons (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (growth : DegreeGrowth A hOne hd) (Z : CutData (zeta A))
    (packet : PacketBound A (degreeOrder A hOne hd)) (long : LongerThakurTails A Z) :
    ResidualComparison (zeta A) Z := by
  intro u a b E F pu ha hab pe pf hw ne eHidden fHidden link
  have hb : 0<b := by omega
  by_cases nf : F=[]
  · subst F
    exact thakur_empty_tail A hOne hd growth u a b E pu ha hb ne link
  by_cases hl : 1<E.length ∨ 1<F.length
  · exact long pu ha hab pe pf hw ne nf hl eHidden (fHidden nf) link
  have single (w : Word) (hn : w≠[]) (h : ¬1<w.length) : ∃ s, w=[s] := by
    cases w with
    | nil => exact False.elim (hn rfl)
    | cons s t => cases t with
      | nil => exact ⟨s,rfl⟩
      | cons a t => simp at h
  obtain ⟨s,rfl⟩ := single E ne (fun h => hl (Or.inl h))
  obtain ⟨t,rfl⟩ := single F nf (fun h => hl (Or.inr h))
  have exclude {a b s t : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) :
      ¬ Ordered (zeta A) (u++[a,s]) (u++[b,t]) := by
    rintro ⟨c,hc,rel⟩
    have tied : degreeOrder A hOne hd a 1 = degreeOrder A hOne hd b 1 := by
      apply Classical.byContradiction
      intro unequal
      exact double_ne_of_distinct_degree_one_orders A hd u pu ha hb hc _
        (fun _ hx => degreeOrder_spec A hOne hd hx) growth unequal rel
    obtain ⟨n,hn,hna,hnb⟩ := packet ha hb hne tied c hc
    have nz : powerSum A 1 a - scale c (powerSum A 1 b) ≠ 0 := by
      intro h; exact hn (congrArg (fun f : Series K => f.coeff n) h)
    obtain ⟨k,hk⟩ := exists_hasXOrder nz
    have kle : k≤n := Nat.le_of_not_gt (fun h => hn (hk.1 n h))
    have high {x : Nat} (hx : 0<x) (h₂ : n<degreeOrder A hOne hd x 2)
        (d : Nat) (hd₂ : 2≤d) (i : Nat) (hi : i≤k) : (powerSum A d x).coeff i=0 := by
      apply (degreeOrder_spec A hOne hd hx d).1
      by_cases he : d=2
      · subst d; omega
      · have := growth x hx 2 d (by omega); omega
    exact double_ne_after_prefix_of_packet A hd u pu ha hb c hk
      (fun d hd₂ i hi => ⟨high ha hna d hd₂ i hi,high hb hnb d hd₂ i hi⟩) _
      (fun x hx d => degreeOrder_spec A hOne hd (pu x hx) d) (fun x hx => growth x (pu x hx)) rel
  rcases link.2.2.2.2 with h|h
  · exact exclude ha hb (Nat.ne_of_lt hab) h
  · exact exclude hb ha (Nat.ne_of_gt hab) h

/-- The joint biconditional for the concrete strict series. All remaining
mathematical obligations are explicit inputs; none is a project axiom. -/
theorem joint_separation_of_chart_inputs (A : Alphabet K) {p f : Nat}
    (hp : 1<p) (hq : 1<A.elems.length) (primePower : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : DomainLaw K) (growth : DegreeGrowth A hOne hd)
    (Z : CutData (zeta A)) (packet : PacketBound A (degreeOrder A hOne hd))
    (long : LongerThakurTails A Z) (L : CutData (Carlitz.li (K := K) A.elems.length))
    {Euler : Word → Prop} (bounds : Carlitz.FamilyDegreeBounds p A.elems.length Euler)
    (family_euler : ∀ {i n : Nat} {E : Word}, Carlitz.Family p A.elems.length i n E → Euler E)
    (gauge : Carlitz.ShortestGaugeBounds p A.elems.length Euler L.hidden)
    (chart : CarlitzChart p A.elems.length L) :
    Separation (zeta A) ∧ Separation (Carlitz.li (K := K) A.elems.length) :=
  joint_separation_of_inputs A hq hOne hd _ (fun _ ha => degreeOrder_spec A hOne hd ha)
    growth Z (thakur_residuals_of_comparisons A hOne hd growth Z packet long) L
    (sameTerminalShapes_of_chart hp hq primePower L bounds
      (Carlitz.eulerian_of_hidden hp hq primePower bounds family_euler gauge) chart)

end MZV.Joint
