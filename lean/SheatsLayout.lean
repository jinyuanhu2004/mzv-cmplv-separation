import SheatsMatrixData

namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

theorem choose_nested (key small big : Nat → Nat) (xs : List Nat)
    (le : ∀i∈xs,small (key i)≤big (key i)) :
    (chooseUnits key small xs).Sublist (chooseUnits key big xs) := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    have step := ih (fun i hi => le i (List.mem_cons_of_mem a hi))
    have h := le a List.mem_cons_self
    rw [chooseUnits,chooseUnits]
    split <;> split
    · exact step
    · exact .cons _ step
    · omega
    · exact .cons₂ _ step

namespace Interval
variable {p f d : Nat} {U : List Nat} {w : Witness p f d U}
variable (I : Interval p f d U w) (hp : 1<p) (hf : 0<f)

private theorem pool_mono {k : Nat} (kl : k<d) (r : Nat) :
    countClass f I.s (poolAt w (k+1)) r ≤ countClass f I.s (poolAt w k) r := by
  have i : k<w.A.length := by simpa [w.aLen] using kl
  change _≤countClass f I.s (w.A.drop k).flatten r
  rw [List.drop_eq_getElem_cons i,List.flatten_cons,class_add]
  exact Nat.le_add_left ..

theorem delta_mono {k r : Nat} (kl : k<d) (rf : r<f) :
    (I.profile hp hf).δ (k+1) r≤(I.profile hp hf).δ k r := by
  let P := I.profile hp hf
  by_cases ins : I.alpha≤r ∧ r≤I.β
  · exact Nat.le_trans (P.retreat hp kl ins.1 ins.2) (Nat.sub_le ..)
  · have out : r<I.alpha ∨ I.β<r := by omega
    rw [P.fixed out,P.fixed out,I.original_counts hp hf _ _ rf,I.original_counts hp hf _ _ rf]
    exact I.pool_mono kl r

theorem source_count (r : Nat) : countClass f I.s U r =
    countClass f I.s w.A.flatten r+(if I.β=r then 1 else 0) := by
  have h := (w.aBal.map (idx f I.s)).count_eq r
  change countClass f I.s U r=countClass f I.s (w.F++w.A.flatten) r at h
  rw [class_add,I.free] at h
  simpa [countClass,List.count_cons,β,Nat.add_comm] using h

theorem delta_fits (k r : Nat) (kl : k≤d) (rf : r<f) :
    (I.profile hp hf).δ k r≤countClass f I.s U r := by
  induction k with
  | succ k ih => exact Nat.le_trans (I.delta_mono hp hf (by omega) rf) (ih (by omega))
  | zero =>
    let P := I.profile hp hf
    have e := I.original_counts hp hf 0 r rf
    rw [poolAt,List.drop_zero] at e
    rw [I.source_count]
    by_cases eq : r=I.β
    · subst r; rw [P.last_full,e,if_pos rfl];exact Nat.le_refl _
    · rw [if_neg (Ne.symm eq)]
      by_cases left : r=I.alpha
      · subst r;have h := P.boundary_full hp;change P.δ 0 I.alpha≤_;change P.orig 0 I.alpha=_ at e;omega
      · by_cases inside : I.alpha<r ∧ r<I.β
        · exact Nat.le_trans (P.first_full hp inside.1 inside.2) (Nat.le_trans (Nat.sub_le ..) (Nat.le_of_eq e))
        · rw [P.fixed (by omega),e];exact Nat.le_refl _

def sorted (xs : List Nat) := xs.mergeSort (fun a b => decide (b≤a))

def clip (k : Nat) := chooseUnits (idx f I.s) ((I.profile hp hf).δ k) (sorted U)

theorem clip_counts (k r : Nat) (kl : k≤d) (rf : r<f) :
    countClass f I.s (I.clip hp hf k) r=(I.profile hp hf).δ k r := by
  have sc := ((List.mergeSort_perm U (fun a b => decide (b≤a))).map (idx f I.s)).count_eq r
  change ((chooseUnits _ _ _).map _).count r=_
  rw [choose_count];apply Nat.min_eq_left
  exact sc ▸ I.delta_fits hp hf k r kl rf

theorem clip_nested (k : Nat) (kl : k<d) :
    (I.clip hp hf (k+1)).Sublist (I.clip hp hf k) :=
  choose_nested _ _ _ _ (fun i _ => I.delta_mono hp hf kl (r:=idx f I.s i) (Nat.mod_lt _ hf))

theorem clip_empty : I.clip hp hf d=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i im
  have pos : 0<countClass f I.s (I.clip hp hf d) (idx f I.s i) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨i,im,rfl⟩)
  rw [I.clip_counts hp hf d (idx f I.s i) (Nat.le_refl _) (Nat.mod_lt _ hf),I.coins_zero hp hf (idx f I.s i) (Nat.mod_lt _ hf)] at pos
  omega

/-- The rotated mass of the new suffix is prescribed exactly. -/
theorem clip_mass (k : Nat) (kl : k≤d) :
    total (weight p f I.s) (I.clip hp hf k)=(p^f-1)*(d-k) := by
  let P := I.profile hp hf
  let xs := I.clip hp hf k
  let old := fun j => mass p f I.s xs (f-j)
  let new := fun j => (p^f-1)*P.h k (f-j)
  let n := fun j => P.δ k (f-(j+1))
  obtain ⟨h0,hf'⟩ := I.new_endpoints hp hf k kl
  have sol := cycle_unique hp hf old new n (by simp [old,mass_end]) (by simp [new,P,h0,hf'])
    (fun i il => by
      have t := class_step hp hf I.s xs (f-(i+1)) (by omega)
      rw [show f-(i+1)+1=f-i by omega] at t
      rw [I.clip_counts hp hf k _ kl (by omega)] at t
      exact t)
    (fun i il => by
      have t := P.difference (r:=f-(i+1)) (by omega) k kl hp
      rw [show f-(i+1)+1=f-i by omega] at t
      change p*((p^f-1)*P.h k (f-i))= (p^f-1)*P.h k (f-(i+1))+(p^f-1)*P.δ k (f-(i+1))
      rw [Nat.mul_left_comm,t,Nat.mul_add]) 0 (Nat.zero_le _)
  simpa [old,new,xs,Nat.sub_zero,mass_end,mass_zero,P,hf'] using sol

noncomputable def row (k : Fin d) : List Nat := Classical.choose
  (extra (fun j => (I.clip_nested hp hf k k.isLt).count_le j))

theorem row_perm (k : Fin d) : (I.clip hp hf k).Perm (I.row hp hf k++I.clip hp hf (k+1)) :=
  Classical.choose_spec (extra (fun j => (I.clip_nested hp hf k k.isLt).count_le j))

theorem row_unit (k : Fin d) : total (weight p f I.s) (I.row hp hf k)=p^f-1 := by
  have a := total_perm (weight p f I.s) (I.row_perm hp hf k)
  have le := k.isLt
  rw [total_append,I.clip_mass hp hf k (by omega),I.clip_mass hp hf (k+1) (by omega),
    show d-k=(d-(k+1))+1 by omega,Nat.mul_succ] at a
  omega

theorem row_packet (k : Fin d) : packet p (p^f) (I.row hp hf k) := by
  have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  have unit := I.row_unit hp hf k
  refine ⟨fun e => by simp [e,total] at unit;omega,(raw_dvd hp hf _).mpr ?_⟩
  apply (rotated_dvd hp hf I.sLt _).mp
  rw [unit];exact Nat.dvd_refl _

noncomputable def candidate := List.ofFn (I.row hp hf)

theorem candidate_length : (I.candidate hp hf).length=d := List.length_ofFn

theorem candidate_suffix {k : Nat} (kl : k≤d) :
    (I.clip hp hf k).Perm ((I.candidate hp hf).drop k).flatten := by
  let Z := I.candidate hp hf
  have byLength (t : Nat) (ht : t≤d) : (I.clip hp hf (d-t)).Perm (Z.drop (d-t)).flatten := by
    induction t with
    | zero => simp [I.clip_empty hp hf,Z,I.candidate_length hp hf,List.drop_eq_nil_of_le]
    | succ t ih =>
      have ix : d-(t+1)<Z.length := by rw [show Z.length=d from I.candidate_length hp hf];omega
      rw [List.drop_eq_getElem_cons ix,List.flatten_cons]
      have next := ih (by omega)
      have eq : d-(t+1)+1=d-t := by omega
      rw [←eq] at next
      exact (I.row_perm hp hf ⟨d-(t+1),by omega⟩).trans (by
        have ze : Z[d-(t+1)]=I.row hp hf ⟨d-(t+1),by omega⟩ := List.getElem_ofFn ..
        rw [ze];exact List.Perm.append_left _ next)
  simpa [Nat.sub_sub_self kl] using byLength (d-k) (by omega)

theorem candidate_feasible : InPool p f U (I.candidate hp hf) := by
  constructor
  · intro row mem
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
    exact eq ▸ I.row_packet hp hf i
  · intro i
    have c := (I.candidate_suffix hp hf (k:=0) (by omega)).count_eq i
    rw [List.drop_zero] at c
    rw [←c]
    have sub := (choose_sub (idx f I.s) ((I.profile hp hf).δ 0) (sorted U)).count_le i
    exact Nat.le_trans sub (Nat.le_of_eq ((List.mergeSort_perm U _).count_eq _))

end Interval
end MZV.SheatsExchange
