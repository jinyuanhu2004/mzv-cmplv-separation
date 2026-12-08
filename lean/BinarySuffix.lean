import BinaryGrowth
import BinaryCases

namespace MZV.BinaryGrowth

open CutoffRing Thakur Joint WordCuts
private abbrev F := Thakur.Binary.alphabet

/-- The actual binary Thakur values distinguish terminal letters after any
common prefix. This proof does not use grading or a coaction. -/
theorem terminal_after_prefix (U : Word) (pu : Positive U) {a b : Nat}
    (ha : 0<a) (hb : 0<b) (hne : a≠b) : zeta F (U++[a]) ≠ zeta F (U++[b]) := by
  obtain ⟨k,hk,high⟩ := Carlitz.Binary.Doubles.head_difference_packet ha hb hne
  exact zeta_ne_after_every_prefix (Thakur.singleton_profile_of_packet F hk high) ha hb U pu
    (by decide) (degreeOrder F (by decide) (by decide))
    (fun x hx d => degreeOrder_spec F _ _ (pu x hx) d)
    (fun x hx => binary_degree_growth _ _ x (pu x hx))

private theorem scale_eq (c : Fin 2) (hc : c≠0) (w : Word) : scale c (zeta F w)=zeta F w := by
  have h := (by decide : ∀ c : Fin 2, c≠0 → c=1) c hc
  subst c
  exact Series.ext (funext (fun n => (by decide : ∀ a : Fin 2, 1*a=a) _))

private theorem pos_append (U W : Word) (pu : Positive U) (pw : Positive W) : Positive (U++W) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact pu x h
  · exact pw x h

private theorem one_or_two (w : Word) (ne : w≠[]) (d : w.length≤2) :
    (∃ a, w=[a]) ∨ (∃ a b, w=[a,b]) := by
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons a t =>
    cases t with
    | nil => exact Or.inl ⟨a,rfl⟩
    | cons b t =>
      cases t with
      | nil => exact Or.inr ⟨a,b,rfl⟩
      | cons c t => simp at d

/-- Separation whenever the words have a common prefix and each remaining
nonempty suffix has at most two entries. The prefix can have arbitrary length. -/
theorem separation_last_two (U I J : Word) (pu : Positive U)
    (ni : I≠[]) (nj : J≠[]) (pi : Positive I) (pj : Positive J)
    (di : I.length≤2) (dj : J.length≤2) (c : Fin 2) (hc : c≠0) :
    zeta F (U++I) = scale c (zeta F (U++J)) ↔ I=J ∧ c=1 := by
  constructor
  · intro rel
    have ur := rel
    rw [scale_eq c hc] at ur
    have link : Linked (zeta F) (U++I) (U++J) :=
      ⟨by simpa using fun (_ : U=[]) => ni,by simpa using fun (_ : U=[]) => nj,
       pos_append U I pu pi,pos_append U J pu pj,Or.inl ⟨c,hc,rel⟩⟩
    refine ⟨?_, (by decide : ∀ c : Fin 2, c≠0 → c=1) c hc⟩
    rcases one_or_two I ni di with ⟨a,rfl⟩|⟨a,s,rfl⟩ <;>
      rcases one_or_two J nj dj with ⟨b,rfl⟩|⟨b,t,rfl⟩
    · by_cases e : a=b
      · rw [e]
      · exact False.elim (terminal_after_prefix U pu (pi a (by simp)) (pj b (by simp)) e ur)
    · exact False.elim (thakur_empty_tail F (by decide) (by decide) (binary_degree_growth _ _)
        U b a [t] pu (pj b (by simp)) (pi a (by simp)) (by simp) link.symm)
    · exact False.elim (thakur_empty_tail F (by decide) (by decide) (binary_degree_growth _ _)
        U a b [s] pu (pi a (by simp)) (pj b (by simp)) (by simp) link)
    · by_cases heads : a=b
      · subst b
        by_cases tails : s=t
        · rw [tails]
        · have px : Positive (U++[a]) := pos_append U [a] pu (by intro x hx; have ex := List.mem_singleton.mp hx; subst x; exact pi a (by simp))
          exact False.elim (terminal_after_prefix (U++[a]) px (pi s (by simp)) (pj t (by simp)) tails
            (by simpa [List.append_assoc] using ur))
      · exact False.elim (unequal_heads_with_prefix U pu (pi a (by simp)) (pj b (by simp)) heads c hc rel)
  · rintro ⟨rfl,rfl⟩
    exact (scale_eq 1 hc _).symm

end MZV.BinaryGrowth
