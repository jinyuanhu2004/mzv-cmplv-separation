import CoactionSupport
import GlobalReduction
import CarlitzTerminal
import CarlitzComparison

/-! Combined reduction at the first unequal entry, for the concrete Thakur
and strict Carlitz evaluations. Each unformalized arithmetic input is an
explicit argument. The cut induction and the Carlitz moment comparison are
proved in this project. -/

namespace MZV.Joint

open WordCuts Thakur CutoffRing

variable {K : Type u} [CutoffRing K]

abbrev Evaluation (K : Type u) := Word → Series K

def Ordered (e : Evaluation K) (I J : Word) : Prop :=
  ∃ c : K, c≠0 ∧ e I = scale c (e J)

/-- An unoriented relation, restricted to the domain of the theorem. -/
def Linked (e : Evaluation K) (I J : Word) : Prop :=
  I≠[] ∧ J≠[] ∧ Positive I ∧ Positive J ∧ (Ordered e I J ∨ Ordered e J I)

theorem Linked.symm {e : Evaluation K} {I J : Word} (h : Linked e I J) : Linked e J I :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.symm⟩

/-- Weight grading and the zero pattern in graded components of the
deconcatenation coaction; hidden suffixes model classes vanishing mod z. -/
structure CutData (e : Evaluation K) where
  hidden : Word → Prop
  weight : ∀ {I J}, Linked e I J → I.sum=J.sum
  support : ∀ {I J}, Linked e I J → ∀ k, visible hidden I k ↔ visible hidden J k
  suffix : ∀ {w v t}, hidden w → w=v++t → t≠[] → hidden t

/-- Build the cut data directly from the graded deconcatenation formula.
The terminal empty suffix detects total weight. -/
def CutData.ofCoaction {e : Evaluation K} {X : Type v} [Zero X] [Add X]
    {hidden : Word → Prop} (G : CoactionSupport.Grading X hidden)
    (coact : Series K → X) (act : K → X → X)
    (linear : ∀ c x, coact (scale c x) = act c (coact x))
    (graded : ∀ c k x, G.proj k (act c x) = act c (G.proj k x))
    (regular : ∀ c : K, c≠0 → ∀ x, act c x = 0 ↔ x = 0)
    (expand : ∀ w, Positive w → coact (e w) = CoactionSupport.deconcat G.tensor [] w)
    (unit : ¬hidden []) (suffix : ∀ {w v t}, hidden w → w=v++t → t≠[] → hidden t) :
    CutData e := by
  have cuts {I J : Word} (r : Linked e I J) : ∀ k, visible hidden I k ↔ visible hidden J k := by
    intro k
    have fwd {A B : Word} (pa : Positive A) (pb : Positive B) (h : Ordered e A B) :
        ∀ k, visible hidden A k ↔ visible hidden B k := by
        intro k
        obtain ⟨c,hc,hr⟩ := h
        exact CoactionSupport.visible_iff_of_proportional G e coact (scale c) (act c)
          (linear c) (graded c) (regular c hc) expand pa pb hr k
    rcases r.2.2.2.2 with h|h
    · exact fwd r.2.2.1 r.2.2.2.1 h k
    · exact (fwd r.2.2.2.1 r.2.2.1 h k).symm
  exact ⟨hidden,fun r => CoactionSupport.weight_eq_of_visible unit r.2.2.1 r.2.2.2.1 (cuts r),
    cuts,suffix⟩

/-- Residual comparisons after the common cut argument. -/
def ResidualComparison (e : Evaluation K) (C : CutData e) : Prop :=
  ∀ u a b E F, Positive u → 0<a → a<b → Positive E → Positive F →
    (a::E).sum=(b::F).sum → E≠[] → C.hidden E → (F≠[] → C.hidden F) →
    ¬ Linked e (u++a::E) (u++b::F)

def Separation (e : Evaluation K) : Prop :=
  ∀ I J : Word, I≠[] → J≠[] → Positive I → Positive J → ∀ c : K, c≠0 →
    (e I = scale c (e J) ↔ I=J ∧ c=1)

theorem separation_of_residuals {e : Evaluation K} (C : CutData e)
    (cmp : ResidualComparison e C)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (live : ∀ I : Word, I≠[] → Positive I → ∃ n, (e I).coeff n≠0) :
    Separation e := by
  intro I J ni nj pi pj c hc
  constructor
  · intro rel
    have r : Linked e I J := ⟨ni,nj,pi,pj,Or.inl ⟨c,hc,rel⟩⟩
    have eq := separation_from_cuts Linked.symm C.weight C.support C.suffix cmp pi pj r
    subst J
    obtain ⟨n,hn⟩ := live I ni pi
    exact ⟨rfl,Carlitz.eq_one_of_fixed hd hn (congrArg (fun f : Series K => f.coeff n) rel)⟩
  · rintro ⟨rfl,rfl⟩
    apply Series.ext
    funext n
    change _ = (1:K)*(e I).coeff n
    rw [mul_comm, mul_one]

/-- The unformalized Carlitz visibility/classification and common terminal
consequence. The comparison of these shapes is proved separately. -/
def SameTerminalShapes {q : Nat} (C : CutData (Carlitz.li (K := K) q)) : Prop :=
  ∀ u a b E F, 0<a → a<b → E≠[] → F≠[] → C.hidden E → C.hidden F →
    Linked (Carlitz.li (K := K) q) (u++a::E) (u++b::F) →
    ∃ t, Carlitz.Tail q t E.reverse ∧ Carlitz.Tail q t F.reverse

theorem carlitz_residual_comparison {q : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (C : CutData (Carlitz.li (K := K) q)) (classify : SameTerminalShapes C) :
    ResidualComparison (Carlitz.li (K := K) q) C := by
  intro u a b E F _pu ha hab _pe _pf we ne hiddenE hiddenF r
  let I := u++a::E
  let J := u++b::F
  have oi := Carlitz.li_hasXOrder (by omega : 0<q) hOne hd I r.2.2.1
  have oj := Carlitz.li_hasXOrder (by omega : 0<q) hOne hd J r.2.2.2.1
  have v : minChainOrder (fun s d => Carlitz.ellDegree q d*s) I =
      minChainOrder (fun s d => Carlitz.ellDegree q d*s) J := by
    rcases r.2.2.2.2 with ⟨c,hc,h⟩|⟨c,hc,h⟩
    · exact Carlitz.order_eq_of_scaled hd hc oi oj h
    · exact (Carlitz.order_eq_of_scaled hd hc oj oi h).symm
  have m := Carlitz.moment_eq_of_weight_order hq I J (C.weight r) v
  by_cases nf : F=[]
  · subst F
    exact Carlitz.moment_ne_empty_tail hq ha u E ne (by simpa using we) m
  · obtain ⟨t,hE,hF⟩ := classify u a b E F ha hab ne nf hiddenE (hiddenF nf) r
    exact (Nat.ne_of_lt hab) (Carlitz.classified_residuals hq hE hF ha (by omega) u we m).1

theorem carlitz_separation_of_cuts_and_shapes {q : Nat} (hq : 1<q) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (C : CutData (Carlitz.li (K := K) q)) (classify : SameTerminalShapes C) :
    Separation (Carlitz.li (K := K) q) :=
  separation_of_residuals C (carlitz_residual_comparison hq hOne hd C classify) hd
    (fun I _ pi => ⟨_, (Carlitz.li_hasXOrder (by omega : 0<q) hOne hd I pi).2⟩)

/-- Both directions of Theorem 1.1, for each fixed evaluation, conditional
on the specified degree-sum, coaction, and residual inputs. -/
theorem joint_separation_of_inputs (A : Alphabet K)
    (hq : 1<A.elems.length) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (v : Nat → Nat → Nat)
    (hv : ∀ a, 0<a → ∀ d, HasXOrder (powerSum A d a) (v a d))
    (inc : ∀ a, 0<a → ∀ d f, d<f → v a d < v a f)
    (Z : CutData (zeta A)) (zc : ResidualComparison (zeta A) Z)
    (L : CutData (Carlitz.li (K := K) A.elems.length)) (lc : SameTerminalShapes L) :
    Separation (zeta A) ∧ Separation (Carlitz.li (K := K) A.elems.length) :=
  ⟨separation_of_residuals Z zc hd
    (fun I ni pi => ⟨_,zeta_minChainOrder_coeff_ne_zero A v hOne hd I ni pi hv inc⟩),
    carlitz_separation_of_cuts_and_shapes hq hOne hd L lc⟩

end MZV.Joint
