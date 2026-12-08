import JointSeparation
import PowerSumProgress

/-! Exact orders, the empty-residual-tail case, and unconditional low depths. -/
namespace MZV.Joint

open WordCuts Thakur CutoffRing Carlitz

variable {K : Type u} [CutoffRing K]

abbrev DomainLaw (K : Type u) [CutoffRing K] := ∀ x y : K, x≠0 → y≠0 → x*y≠0

/-- Choose the order proved to exist for the concrete monic sum. -/
noncomputable def degreeOrder (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (s d : Nat) : Nat :=
  if hs : 0<s then Classical.choose (PowerSumDegree.powerSum_has_order A hOne hd d hs) else 0

theorem degreeOrder_spec (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {s : Nat} (hs : 0<s) (d : Nat) :
    HasXOrder (powerSum A d s) (degreeOrder A hOne hd s d) := by
  simp only [degreeOrder,dif_pos hs]
  exact Classical.choose_spec (PowerSumDegree.powerSum_has_order A hOne hd d hs)

def DegreeGrowth (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) : Prop :=
  ∀ a, 0<a → ∀ d e, d<e → degreeOrder A hOne hd a d < degreeOrder A hOne hd a e

theorem degreeOrder_zero (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {s : Nat} (hs : 0<s) : degreeOrder A hOne hd s 0 = 0 := by
  have h := degreeOrder_spec A hOne hd hs 0
  by_cases e : degreeOrder A hOne hd s 0=0
  · exact e
  · have low := h.1 0 (by omega)
    rw [powerSum_degree_zero_constant] at low
    exact False.elim (hOne low)

theorem zeta_order (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (growth : DegreeGrowth A hOne hd) (I : Word) (ni : I≠[]) (pi : Positive I) :
    HasXOrder (zeta A I) (minChainOrder (degreeOrder A hOne hd) I) := by
  cases I with
  | nil => exact False.elim (ni rfl)
  | cons a t =>
    let w := a::t
    let k := minChainOrder (degreeOrder A hOne hd) w
    let D := max w.length (k+1)
    have hcut := cutoff_exact_order A _ hOne hd w
      (fun a ha d => degreeOrder_spec A hOne hd (pi a ha) d)
      (fun a ha => growth a (pi a ha)) D (Nat.le_max_left ..)
    have he (n : Nat) (hn : n≤k) :=
      zeta_coefficient_stable A t (pi a (List.mem_cons_self ..))
        (Nat.lt_of_lt_of_le (by omega : n<k+1) (Nat.le_max_right w.length (k+1)))
    change HasXOrder (zeta A w) k
    exact ⟨fun n hn => (he n (Nat.le_of_lt hn)).symm.trans (hcut.1 n hn),
      fun hz => hcut.2 ((he k (by omega)).trans hz)⟩

private theorem prefix_order_lt (v : Nat → Nat → Nat)
    (inc : ∀ a, 0<a → ∀ d e, d<e → v a d < v a e)
    (u L R : Word) (pu : Positive u) (hlen : R.length < L.length)
    (hlt : minChainOrder v R < minChainOrder v L) :
    minChainOrder v (u++R) < minChainOrder v (u++L) := by
  induction u with
  | nil => exact hlt
  | cons a u ih =>
    have h₁ := ih (fun b hb => pu b (List.mem_cons_of_mem a hb))
    have h₂ := inc a (pu a (List.mem_cons_self ..)) (u++R).length (u++L).length
      (by simp [hlen])
    exact Nat.add_lt_add h₂ h₁

theorem thakur_empty_tail (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (growth : DegreeGrowth A hOne hd) (u : Word) (a b : Nat) (E : Word)
    (pu : Positive u) (ha : 0<a) (hb : 0<b) (ne : E≠[]) :
    ¬ Linked (zeta A) (u++a::E) (u++[b]) := by
  intro r
  let v := degreeOrder A hOne hd
  have hlen : 0<E.length := List.length_pos_iff.mpr ne
  have ht := growth a ha 0 E.length hlen
  have hz := degreeOrder_zero A hOne hd hb
  have hgt : minChainOrder v [b] < minChainOrder v (a::E) := by
    change degreeOrder A hOne hd b 0 + 0 <
      degreeOrder A hOne hd a E.length + minChainOrder v E
    omega
  have pref := prefix_order_lt v growth u (a::E) [b] pu (by simp;omega) hgt
  have hI := zeta_order A hOne hd growth _ r.1 r.2.2.1
  have hJ := zeta_order A hOne hd growth _ r.2.1 r.2.2.2.1
  apply Nat.ne_of_lt pref
  rcases r.2.2.2.2 with ⟨_,hc,h⟩|⟨_,hc,h⟩
  · exact (order_eq_of_scaled hd hc hI hJ h).symm
  · exact order_eq_of_scaled hd hc hJ hI h

/-- No grading, coaction, terminal classification or power-sum order input
is required for these Carlitz indices. -/
theorem carlitz_depth_le_two {q : Nat} (hq : 0<q) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (I J : Word) (ni : I≠[]) (nj : J≠[]) (pi : Positive I) (pj : Positive J)
    (di : I.length≤2) (dj : J.length≤2) (c : K) (hc : c≠0) :
    li q I = scale c (li q J) ↔ I=J ∧ c=1 := by
  constructor
  · intro rel
    have shapes (w : Word) (nw : w≠[]) (d : w.length≤2) :
        (∃ a, w=[a]) ∨ (∃ a b, w=[a,b]) := by
      cases w with
      | nil => exact False.elim (nw rfl)
      | cons a t =>
        cases t with
        | nil => exact Or.inl ⟨a,rfl⟩
        | cons b t =>
          cases t with
          | nil => exact Or.inr ⟨a,b,rfl⟩
          | cons k t => simp at d
    have inv := order_eq_of_scaled hd hc (li_hasXOrder hq hOne hd I pi)
      (li_hasXOrder hq hOne hd J pj) rel
    rcases shapes I ni di with ⟨a,rfl⟩|⟨a,b,rfl⟩ <;>
      rcases shapes J nj dj with ⟨A,rfl⟩|⟨A,B,rfl⟩
    · obtain ⟨rfl,e⟩ := singleton_separation hq hOne hd (pi a (by simp)) (pj A (by simp)) rel
      exact ⟨rfl,e⟩
    · simp [minChainOrder,ellDegree] at inv
      have hp := pj A (List.mem_cons_self ..)
      have := Nat.mul_pos hq hp
      omega
    · simp [minChainOrder,ellDegree] at inv
      have hp := pi a (List.mem_cons_self ..)
      have := Nat.mul_pos hq hp
      omega
    · obtain ⟨rfl,rfl,e⟩ := double_separation hq hOne hd (pi a (by simp))
        (pi b (by simp)) (pj A (by simp)) (pj B (by simp)) hc rel
      exact ⟨rfl,e⟩
  · rintro ⟨rfl,rfl⟩
    apply Series.ext
    funext n
    change _ = (1:K)*(li q I).coeff n
    rw [mul_comm,mul_one]

end MZV.Joint
