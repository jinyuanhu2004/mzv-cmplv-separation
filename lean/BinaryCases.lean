import JointPaper
import BinaryDoubles

namespace MZV.Joint

open WordCuts Thakur

private abbrev A := Thakur.Binary.alphabet

/-- The local packet bound of the joint theorem is discharged over F₂. -/
theorem binary_packet_bound (hOne : (1:Fin 2)≠0) (hd : DomainLaw (Fin 2)) :
    PacketBound A (degreeOrder A hOne hd) := by
  intro a b ha hb ne _ c hc
  obtain ⟨k,hk,high⟩ := Carlitz.Binary.Doubles.binary_packet ha hb ne c hc
  refine ⟨k,hk.2,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro e
    exact (degreeOrder_spec A hOne hd ha 2).2 (high 2 (by decide) _ e).1
  · apply Nat.lt_of_not_ge
    intro e
    exact (degreeOrder_spec A hOne hd hb 2).2 (high 2 (by decide) _ e).2

/-- In each weight, binary Thakur double zeta values are pairwise
nonproportional. The proof uses only coefficients of the defining series. -/
theorem binary_double_equal_weight {a s b t : Nat} (ha : 0<a) (hb : 0<b)
    (weight : a+s=b+t) (c : Fin 2) (hc : c≠0) :
    zeta A [a,s] = scale c (zeta A [b,t]) ↔ a=b ∧ s=t ∧ c=1 := by
  have u : c=1 := (by decide : ∀ z : Fin 2, z≠0 → z=1) c hc
  constructor
  · intro h
    by_cases he : a=b
    · exact ⟨he,by omega,u⟩
    · exact False.elim (Carlitz.Binary.Doubles.unequal_heads ha hb he c hc h)
  · rintro ⟨rfl,rfl,rfl⟩
    apply Series.ext
    funext n
    change _ = (1:Fin 2)*_
    rw [CutoffRing.mul_comm,CutoffRing.mul_one]

/-- All binary Thakur words of depth at most two, given the weight-grading
implication of Chang for the concrete values. -/
theorem binary_depth_le_two_of_grading
    (grade : ∀ {I J : Word}, Linked (zeta A) I J → I.sum=J.sum)
    {I J : Word} (ni : I≠[]) (nj : J≠[]) (pi : Positive I) (pj : Positive J)
    (di : I.length≤2) (dj : J.length≤2) (c : Fin 2) (hc : c≠0) :
    zeta A I = scale c (zeta A J) ↔ I=J ∧ c=1 := by
  constructor
  · intro h
    have wt := grade (I:=I) (J:=J) ⟨ni,nj,pi,pj,Or.inl ⟨c,hc,h⟩⟩
    have shapes (w : Word) (ne : w≠[]) (d : w.length≤2) :
        (∃ a, w=[a]) ∨ (∃ a b, w=[a,b]) := by
      cases w with
      | nil => exact False.elim (ne rfl)
      | cons a t =>
        cases t with
        | nil => exact Or.inl ⟨a,rfl⟩
        | cons b t =>
          cases t with
          | nil => exact Or.inr ⟨a,b,rfl⟩
          | cons k t => simp at d
    rcases shapes I ni di with ⟨a,rfl⟩|⟨a,b,rfl⟩ <;>
      rcases shapes J nj dj with ⟨u,rfl⟩|⟨u,v,rfl⟩
    · obtain ⟨rfl,h₁⟩ := (Carlitz.Binary.Singleton.proportional_iff a u
        (pi _ (by simp)) (pj _ (by simp)) c).mp h
      exact ⟨rfl,h₁⟩
    · exact False.elim (singleton_not_proportional_to_higher A (by decide) a u v [] c h)
    · exact False.elim (higher_not_proportional_to_singleton A u a b [] hc h)
    · obtain ⟨rfl,rfl,uu⟩ := (binary_double_equal_weight (pi a (by simp)) (pj u (by simp))
        (by simpa using wt) c hc).mp h
      exact ⟨rfl,uu⟩
  · rintro ⟨rfl,rfl⟩
    apply Series.ext
    funext n
    change _ = (1:Fin 2)*_
    rw [CutoffRing.mul_comm,CutoffRing.mul_one]

end MZV.Joint
