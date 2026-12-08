import ExtensionGrowthMatrix

/-! A row of a minimizing digit allocation is indecomposable. Equivalently
one of the f cyclic residue sums is exactly p^f−1. -/
namespace MZV.ExtensionGrowth

open Packets GeneralGrowth

private theorem raw_strict_of_sublist {p : Nat} (hp : 1<p) {xs ys : List Nat}
    (sub : xs.Sublist ys) (ne : xs≠ys) : raw p xs<raw p ys := by
  induction sub with
  | slnil => exact False.elim (ne rfl)
  | cons a _ ih =>
    rename_i xs ys hs
    have le : raw p xs≤raw p ys := by
      by_cases eq : xs=ys
      · exact eq ▸ Nat.le_refl _
      · exact Nat.le_of_lt (ih eq)
    have pos : 0<p^a := Nat.pow_pos (by omega)
    change raw p xs<p^a+raw p ys
    omega
  | cons₂ a _ ih => exact Nat.add_lt_add_left (ih (fun e => ne (by rw [e]))) _

private theorem replace_subrow {p f N : Nat} {xs ys : List Nat} (hp : 1<p)
    (pre post : List (List Nat)) (opt : Optimal p f N (pre++ys::post))
    (sub : xs.Sublist ys) (valid : packet p (p^f) xs) : xs=ys := by
  apply Classical.byContradiction
  intro ne
  have less := raw_strict_of_sublist hp sub ne
  have good : RowsFeasible p (p^f) N (pre++xs::post) := by
    constructor
    · intro r mr
      rcases (by simpa only [List.mem_append,List.mem_cons] using mr : r∈pre ∨ r=xs ∨ r∈post) with h|h|h
      · exact opt.1.1 r (by simp [h])
      · exact h ▸ valid
      · exact opt.1.1 r (by simp [h])
    · intro i
      have cap := opt.1.2 i
      have le := sub.count_le i
      simp only [List.flatten_append,List.flatten_cons,List.count_append] at cap ⊢
      omega
  have bad := opt.2 (pre++xs::post) (by simp) good
  have strict : ∀ (j : Nat) (before : List Nat),
      offsetCost j (before++raw p xs::post.map (raw p)) <
        offsetCost j (before++raw p ys::post.map (raw p)) := by
    intro j before
    induction before generalizing j with
    | nil => exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left less (by omega : 0<j+1)) _
    | cons b before ih => exact Nat.add_lt_add_left (ih (j+1)) _
  have lt := strict 0 (pre.map (raw p))
  simp only [List.map_append,List.map_cons] at bad
  omega

theorem optimal_row_has_unit_rotation {p f N : Nat} (hp : 1<p) (hf : 0<f)
    (rows : List (List Nat)) (opt : Optimal p f N rows) {xs : List Nat} (inRows : xs∈rows) :
    ∃j, j<f ∧ total (weight p f j) xs = p^f-1 := by
  obtain ⟨pre,post,eq,_⟩ := List.eq_append_cons_of_mem inRows
  subst rows
  obtain ⟨nonempty,div⟩ := opt.1.1 xs (by simp)
  have large (j : Nat) : p^f-1≤total (weight p f j) xs := by
    have phase (as : List Nat) : total (weight p f j) as=total (weight p f (j%f)) as := by
      induction as with
      | nil => rfl
      | cons a as ih =>
        change p^((a+j)%f)+_=p^((a+j%f)%f)+_
        rw [Nat.add_mod_mod]
        exact congrArg (_+·) ih
    rw [phase]
    have pos : 0<total (weight p f (j%f)) xs := by
      cases xs with
      | nil => exact False.elim (nonempty rfl)
      | cons x xs => exact Nat.add_pos_left (Nat.pow_pos (by omega) : 0<p^((x+j%f)%f)) _
    exact Nat.le_of_dvd pos ((rotated_dvd hp hf (Nat.mod_lt _ hf) xs).mpr ((raw_dvd hp hf xs).mp div))
  obtain ⟨j,ys,hj,sub,he⟩ := packet_at_minimum hp hf xs large
  have feasible : packet p (p^f) ys := by
    constructor
    · intro e
      have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
      simp [e,total] at he
      omega
    · exact (raw_dvd hp hf ys).mpr ((rotated_dvd hp hf hj ys).mp (he ▸ Nat.dvd_refl _))
  have eq := replace_subrow hp pre post opt sub feasible
  exact ⟨j,hj,eq ▸ he⟩

theorem optimal_row_length_le {p f N : Nat} (hp : 1<p) (hf : 0<f)
    (rows : List (List Nat)) (opt : Optimal p f N rows) {xs : List Nat} (inRows : xs∈rows) :
    xs.length ≤ p^f-1 := by
  obtain ⟨j,_,e⟩ := optimal_row_has_unit_rotation hp hf rows opt inRows
  rw [←e]
  clear inRows e
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    have pos : 0<weight p f j a := Nat.pow_pos (by omega)
    change xs.length + 1 ≤ weight p f j a+total (weight p f j) xs
    omega

end MZV.ExtensionGrowth
