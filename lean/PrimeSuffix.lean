import PrimeGrowth
import FiniteFieldCases

namespace MZV.Joint

open CutoffRing Thakur WordCuts FieldMoments
variable {K : Type u} [CutoffRing K]

private theorem scale_ident (s : Series K) : scale 1 s=s := by
  apply Series.ext; funext n
  change 1*s.coeff n=s.coeff n
  rw [mul_comm,mul_one]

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

/-- Once the scalar has been detected at the first singleton cutoff, the
degree-one discrepancy detects the terminal entry after the same prefix. -/
theorem finite_field_snoc_of_growth (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (growth : DegreeGrowth A hOne hd) (U : Word) (pu : Positive U)
    {a b : Nat} (ha : 0<a) (hb : 0<b) (c : K)
    (rel : zeta A (U++[a])=scale c (zeta A (U++[b]))) : a=b ∧ c=1 := by
  let v := degreeOrder A hOne hd
  have hv (u : Nat) (hu : u∈U) := degreeOrder_spec A hOne hd (pu u hu)
  have inc (u : Nat) (hu : u∈U) := growth u (pu u hu)
  have ce : c=1 := Classical.byContradiction (fun ne =>
    scaled_profile_after_prefix A hd U pu (I:=[a]) (J:=[b]) ha hb c
      (singleton_scaled_profile A ha hb c ne) v hv inc rel)
  subst c
  rw [scale_ident] at rel
  refine ⟨?_,rfl⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,hk,hh⟩ := finite_field_uniform_packet A hp hf size hOne hd ha hb ne 1 hOne
  rw [scale_ident] at hk
  exact zeta_ne_after_every_prefix (singleton_profile_of_packet A hk hh) ha hb U pu hd v hv inc rel

/-- Every finite field with strictly growing degree orders admits
separation after an arbitrary common prefix when the residual depths are ≤2. -/
theorem finite_field_last_two_of_growth (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (growth : DegreeGrowth A hOne hd) (U I J : Word) (pu : Positive U)
    (ni : I≠[]) (nj : J≠[]) (pi : Positive I) (pj : Positive J)
    (di : I.length≤2) (dj : J.length≤2) (c : K) (hc : c≠0) :
    zeta A (U++I) = scale c (zeta A (U++J)) ↔ I=J ∧ c=1 := by
  constructor
  · intro rel
    have link : Linked (zeta A) (U++I) (U++J) :=
      ⟨by simpa using fun (_ : U=[]) => ni,by simpa using fun (_ : U=[]) => nj,
       pos_append U I pu pi,pos_append U J pu pj,Or.inl ⟨c,hc,rel⟩⟩
    rcases one_or_two I ni di with ⟨a,rfl⟩|⟨a,s,rfl⟩ <;>
      rcases one_or_two J nj dj with ⟨b,rfl⟩|⟨b,t,rfl⟩
    · obtain ⟨e,ec⟩ := finite_field_snoc_of_growth A hp hf size hOne hd growth U pu
        (pi a (by simp)) (pj b (by simp)) c rel
      exact ⟨by rw [e],ec⟩
    · exact False.elim (thakur_empty_tail A hOne hd growth
        U b a [t] pu (pj b (by simp)) (pi a (by simp)) (by simp) link.symm)
    · exact False.elim (thakur_empty_tail A hOne hd growth
        U a b [s] pu (pi a (by simp)) (pj b (by simp)) (by simp) link)
    · by_cases e : a=b
      · subst b
        have px : Positive (U++[a]) := pos_append U [a] pu (by
          intro x hx; have ex := List.mem_singleton.mp hx; subst x; exact pi a (by simp))
        obtain ⟨st,ec⟩ := finite_field_snoc_of_growth A hp hf size hOne hd growth (U++[a]) px
          (pi s (by simp)) (pj t (by simp)) c (by simpa [List.append_assoc] using rel)
        exact ⟨by rw [st],ec⟩
      · obtain ⟨k,ord,high⟩ := finite_field_uniform_packet A hp hf size hOne hd
          (pi a (by simp)) (pj b (by simp)) e c hc
        exact False.elim (double_ne_after_prefix_of_packet A hd U pu (pi a (by simp))
          (pj b (by simp)) c ord high (degreeOrder A hOne hd)
          (fun u hu => degreeOrder_spec A hOne hd (pu u hu))
          (fun u hu => growth u (pu u hu)) rel)
  · rintro ⟨rfl,rfl⟩
    exact (scale_ident _).symm

/-- Unconditional separation in every prime field, all common prefix lengths,
all positive residual depths ≤2, and every nonzero scalar. -/
theorem prime_field_last_two (A : Alphabet K) {p : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (U I J : Word) (pu : Positive U) (ni : I≠[]) (nj : J≠[]) (pi : Positive I) (pj : Positive J)
    (di : I.length≤2) (dj : J.length≤2) (c : K) (hc : c≠0) :
    zeta A (U++I)=scale c (zeta A (U++J)) ↔ I=J ∧ c=1 :=
  finite_field_last_two_of_growth A (f:=1) hp (by decide) (by simpa using size) hOne hd
    (PrimeGrowth.degree_growth_prime A hp size hOne hd) U I J pu ni nj pi pj di dj c hc

end MZV.Joint
