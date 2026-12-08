import Std

/-! The first unequal cut in the proof of two-term separation. -/
namespace MZV.WordCuts

abbrev Word := List Nat
def Positive (w : Word) : Prop := ∀ a ∈ w, 0 < a

/-- Right factor of the cut after exactly k units of left weight. -/
def atWeight : Word → Nat → Option Word
  | [], k => if k=0 then some [] else none
  | a::w, k => if k=0 then some (a::w) else if a ≤ k then atWeight w (k-a) else none

theorem at_zero (w : Word) : atWeight w 0 = some w := by
  cases w <;> simp [atWeight]

theorem strip_prefix (u w : Word) (k : Nat) (hk : 0 < k) :
    atWeight (u++w) (u.sum+k) = atWeight w k := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, List.sum_cons, atWeight]
    rw [if_neg (by omega), if_pos (by omega), show a+u.sum+k-a = u.sum+k by omega, ih]

theorem unequal_cut (u E F : Word) {a b : Nat} (ha : 0<a) (hab : a<b) :
    atWeight (u++a::E) (u.sum+a) = some E ∧
    atWeight (u++b::F) (u.sum+a) = none := by
  rw [strip_prefix u _ a ha, strip_prefix u _ a ha]
  simp [atWeight, Nat.ne_of_gt ha, Nat.not_le_of_gt hab, at_zero]

/-- Every selected right factor is a suffix of the input. -/
theorem suffix_of_cut (w : Word) (k : Nat) {t : Word} (h : atWeight w k = some t) :
    ∃ v, w = v++t := by
  induction w generalizing k with
  | nil =>
    by_cases h0 : k=0
    · simp [atWeight, h0] at h
      exact ⟨[], by simp [← h]⟩
    · simp [atWeight, h0] at h
  | cons a w ih =>
    by_cases h0 : k=0
    · simp [atWeight, h0] at h
      exact ⟨[], by simp [← h]⟩
    · by_cases hle : a≤k
      · rw [atWeight, if_neg h0, if_pos hle] at h
        obtain ⟨v,hv⟩ := ih _ h
        exact ⟨a::v, congrArg (List.cons a) hv⟩
      · simp [atWeight,h0,hle] at h

def visible (hidden : Word → Prop) (w : Word) (k : Nat) : Prop :=
  ∃ t, atWeight w k = some t ∧ ¬ hidden t

/-- Equality of visible cuts forces both residual tails to be hidden once
hidden words have hidden suffixes. The terminal cut is allowed, so a
non-hidden empty word correctly excludes an unmatched endpoint. -/
theorem residual_tails {hidden : Word → Prop}
    (suffix : ∀ {w v t}, hidden w → w=v++t → t≠[] → hidden t)
    (u E F : Word) {a b : Nat} (ha : 0<a) (hab : a<b)
    (hs : ∀ k, visible hidden (u++a::E) k ↔ visible hidden (u++b::F) k)
    (hw : (a::E).sum = (b::F).sum) (posF : Positive F) :
    E≠[] ∧ hidden E ∧ (F≠[] → hidden F) := by
  classical
  obtain ⟨hl,hr⟩ := unequal_cut u E F ha hab
  have hE : hidden E := by
    apply Classical.byContradiction
    intro he
    obtain ⟨t,h,_⟩ := (hs _).mp ⟨E,hl,he⟩
    rw [hr] at h
    contradiction
  have eNonempty : E≠[] := by
    intro h
    simp [h] at hw
    omega
  refine ⟨eNonempty,hE,?_⟩
  intro hf
  apply Classical.byContradiction
  intro hnot
  have hb : 0<b := by omega
  have right : atWeight (u++b::F) (u.sum+b) = some F := by
    rw [strip_prefix u _ b hb]
    simp [atWeight,Nat.ne_of_gt hb,at_zero]
  obtain ⟨t,ht,hvis⟩ := (hs _).mpr ⟨F,right,hnot⟩
  rw [strip_prefix u _ b hb, atWeight, if_neg (Nat.ne_of_gt hb), if_pos (by omega)] at ht
  obtain ⟨v,hv⟩ := suffix_of_cut E _ ht
  have weight_of_cut (w : Word) (k : Nat) (t : Word) (h : atWeight w k = some t) :
      k+t.sum = w.sum := by
    induction w generalizing k with
    | nil =>
      by_cases h0 : k=0
      · simp [atWeight,h0] at h; simp [h0,← h]
      · simp [atWeight,h0] at h
    | cons a w ih =>
      by_cases h0 : k=0
      · simp [atWeight,h0] at h; simp [h0,← h]
      · by_cases hk : a≤k
        · rw [atWeight,if_neg h0,if_pos hk] at h
          have H := ih _ h
          simp only [List.sum_cons]
          omega
        · simp [atWeight,h0,hk] at h
  by_cases ht0 : t=[]
  · have H := weight_of_cut E (b-a) t ht
    simp [ht0] at H
    simp only [List.sum_cons] at hw
    have hfs : F.sum=0 := by omega
    cases F with
    | nil => exact hf rfl
    | cons f fs =>
      have hpos := posF f (List.mem_cons_self ..)
      simp only [List.sum_cons] at hfs
      omega
  · exact hvis (suffix hE hv ht0)


/-- Induction at the first unequal positive entries. The analytic inputs are
supplied only for unequal residual heads whose tails have passed the cut test. -/
theorem separation_from_cuts {R : Word → Word → Prop} {hidden : Word → Prop}
    (symm : ∀ {I J}, R I J → R J I)
    (weight : ∀ {I J}, R I J → I.sum=J.sum)
    (cuts : ∀ {I J}, R I J → ∀ k, visible hidden I k ↔ visible hidden J k)
    (suffix : ∀ {w v t}, hidden w → w=v++t → t≠[] → hidden t)
    (residual : ∀ u a b E F, Positive u → 0<a → a<b → Positive E → Positive F →
      (a::E).sum=(b::F).sum → E≠[] → hidden E → (F≠[] → hidden F) →
      ¬ R (u++a::E) (u++b::F))
    {I J : Word} (pi : Positive I) (pj : Positive J) (r : R I J) : I=J := by
  have go (i j u : Word) (pi : Positive i) (pj : Positive j) (pu : Positive u)
      (w : i.sum=j.sum) (r : R (u++i) (u++j)) : i=j := by
    induction i generalizing u j with
    | nil =>
      cases j with
      | nil => rfl
      | cons b F =>
        have hb := pj b (List.mem_cons_self ..)
        simp only [List.sum_nil,List.sum_cons] at w
        omega
    | cons a E ih =>
      have ha := pi a (List.mem_cons_self ..)
      have pe : Positive E := fun t ht => pi t (List.mem_cons_of_mem a ht)
      cases j with
      | nil => simp only [List.sum_nil,List.sum_cons] at w; omega
      | cons b F =>
        have hb := pj b (List.mem_cons_self ..)
        have pf : Positive F := fun t ht => pj t (List.mem_cons_of_mem b ht)
        by_cases he : a=b
        · subst b
          have pp : Positive (u++[a]) := by
            intro t ht
            rcases List.mem_append.mp ht with ht|ht
            · exact pu t ht
            · simpa only [List.mem_singleton.mp ht] using ha
          have e := ih F (u++[a]) pe pf pp (Nat.add_left_cancel w)
            (by simpa [List.append_assoc] using r)
          rw [e]
        · have exclude {a b : Nat} {E F : Word} (ha : 0<a) (hab : a<b)
              (pe : Positive E) (pf : Positive F) (we : (a::E).sum=(b::F).sum)
              (rr : R (u++a::E) (u++b::F)) : False := by
            obtain ⟨ne,hE,hF⟩ := residual_tails suffix u E F ha hab (cuts rr) we pf
            exact residual u a b E F pu ha hab pe pf we ne hE hF rr
          rcases Nat.lt_or_gt_of_ne he with lt | gt
          · exact False.elim (exclude ha lt pe pf w r)
          · exact False.elim (exclude hb gt pf pe w.symm (symm r))
  exact go I J [] pi pj (by intro a ha; simp at ha) (weight r) r

end MZV.WordCuts
