import SheatsRange
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

def sumN (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN g n+g n

theorem sumN_add (g h : Nat → Nat) (n : Nat) :
    sumN (fun i => g i+h i) n=sumN g n+sumN h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih];omega

theorem sumN_le {g h : Nat → Nat} (n : Nat) (le : ∀i,i<n → g i≤h i) : sumN g n≤sumN h n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

theorem sumN_single {j : Nat} (v n : Nat) :
    sumN (fun i => if j=i then v else 0) n=if j<n then v else 0 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih];split <;> split <;> split <;> omega

theorem sumN_zero (n : Nat) : sumN (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,ih]

theorem sumN_swap (g : Nat → Nat → Nat) (n m : Nat) :
    sumN (fun i => sumN (g i) m) n=sumN (fun j => sumN (fun i => g i j) n) m := by
  induction n with
  | zero => exact (sumN_zero m).symm
  | succ n ih => simp only [sumN,ih,sumN_add]

theorem split_raw {p f : Nat} (hf : 0<f) (s : Nat) (xs : List Nat) :
    raw p xs=sumN (fun r => raw p (group (idx f s) r xs)) f := by
  induction xs with
  | nil => exact (sumN_zero f).symm
  | cons a xs ih =>
    have step (r : Nat) : raw p (group (idx f s) r (a::xs))=
        (if idx f s a=r then p^a else 0)+raw p (group (idx f s) r xs) := by
      by_cases eq : idx f s a=r <;> simp [group,eq,raw,total]
    change p^a+raw p xs=_
    rw [funext step,sumN_add,sumN_single,if_pos (show idx f s a<f from Nat.mod_lt _ hf),←ih]

theorem sumN_shift (g : Nat → Nat) (n : Nat) :
    sumN g (n+1)=g 0+sumN (fun i => g (i+1)) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih];simp only [sumN];omega

theorem cost_suffix (p : Nat) (rows : List (List Nat)) :
    cost p rows=sumN (fun k => raw p (rows.drop k).flatten) rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change offsetCost 0 (raw p r::rows.map (raw p))=_
    rw [PrimeGrowth.cost_cons,List.length_cons,sumN_shift]
    change _ = raw p (r++rows.flatten)+sumN _ _
    simp only [List.drop_succ_cons,List.sum_cons]
    rw [raw_join,←ih]
    simp only [cost]
    have sum (rs : List (List Nat)) : (rs.map (raw p)).sum=raw p rs.flatten := by
      induction rs with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.flatten_cons,raw_join,ih]
    rw [sum]

namespace Interval
variable {p f d : Nat} {U : List Nat} {w : Witness p f d U}
variable (I : Interval p f d U w) (hp : 1<p) (hf : 0<f)

def sourceColumn (r : Nat) := group (idx f I.s) r (sorted U)
def cell (k r : Nat) := group (idx f I.s) r (I.clip hp hf k)

theorem sourceLength (r : Nat) : (I.sourceColumn r).length=countClass f I.s U r := by
  rw [sourceColumn,group_len];exact ((List.mergeSort_perm U _).map _).count_eq r

theorem cell_eq (k r : Nat) : I.cell hp hf k r=(I.sourceColumn r).drop
    ((I.sourceColumn r).length-(I.profile hp hf).δ k r) := group_choose .. 

theorem cell_len {k r : Nat} (kl : k≤d) (rf : r<f) :
    (I.cell hp hf k r).length=(I.profile hp hf).δ k r := by
  rw [cell,group_len];exact I.clip_counts hp hf k r kl rf

theorem cell_count {k r : Nat} (cap : CountBound p U) : CountBound p (I.cell hp hf k r) := by
  intro i
  apply Nat.lt_of_le_of_lt ((List.filter_sublist ..).count_le i)
  apply Nat.lt_of_le_of_lt ((choose_sub (idx f I.s) ((I.profile hp hf).δ k) (sorted U)).count_le i)
  change (U.mergeSort _).count i<p
  rw [(List.mergeSort_perm U _).count_eq];exact cap i

theorem cell_sorted (k r : Nat) : (I.cell hp hf k r).Pairwise (fun a b => b≤a) := by
  rw [I.cell_eq hp hf];exact (group_sorted _ _ _).sublist (List.drop_sublist ..)

theorem cell_smaller {r k : Nat} (kl : k<d) (rf : r<f) :
    I.cell hp hf (k+1) r=(I.cell hp hf k r).drop ((I.profile hp hf).δ k r-(I.profile hp hf).δ (k+1) r) := by
  simp only [I.cell_eq hp hf,List.drop_drop]
  have le := I.delta_mono hp hf kl rf
  have al := I.delta_fits hp hf k r (by omega) rf
  rw [←I.sourceLength] at al
  congr 1;omega

theorem peak_step (cap : CountBound p U) {r k : Nat} (kl : k<d) (ar : I.alpha≤r) (rb : r≤I.β) :
    p^f*peak p (I.cell hp hf (k+1) r)≤peak p (I.cell hp hf k r) := by
  have rf : r<f := by have e := (I.profile hp hf).right;omega
  by_cases empty : I.cell hp hf (k+1) r=[]
  · simp [empty,peak]
  have pos : 0<(I.profile hp hf).δ (k+1) r := by
    rw [←I.cell_len hp hf (by omega) rf]
    exact List.length_pos_iff.mpr empty
  have diff := (I.profile hp hf).retreat hp kl ar rb
  rw [I.cell_smaller hp hf kl rf]
  apply peak_gap (s:=I.s) (r:=r) hp hf _ (I.cell_sorted hp hf _ _) (I.cell_count hp hf cap) _ _ (by omega)
  intro i hi
  exact beq_iff_eq.mp (List.mem_filter.mp hi).2

theorem peak_tail (cap : CountBound p U) {r : Nat} (ar : I.alpha≤r) (rb : r≤I.β)
    (k n : Nat) (end' : k+n≤d) :
    sumN (fun i => raw p (I.cell hp hf (k+(i+1)) r)) n≤peak p (I.cell hp hf k r) ∧
    (0<peak p (I.cell hp hf k r) →
      sumN (fun i => raw p (I.cell hp hf (k+(i+1)) r)) n<peak p (I.cell hp hf k r)) := by
  induction n generalizing k with
  | zero => exact ⟨Nat.zero_le _,fun h => h⟩
  | succ n ih =>
    have step := I.peak_step hp hf cap (k:=k) (by omega) ar rb
    have next := (ih (k+1) (by omega)).1
    rw [sumN_shift]
    simp only [Nat.zero_add,Nat.add_zero] 
    have re : (fun i => raw p (I.cell hp hf (k+(i+1+1)) r))=
        (fun i => raw p (I.cell hp hf (k+1+(i+1)) r)) := by funext i;congr 2;omega
    rw [re]
    by_cases empty : I.cell hp hf (k+1) r=[]
    · rw [empty] at next ⊢
      change _≤0 at next
      change 0+_≤_ ∧ (0<_ → 0+_<_)
      omega
    · have b := raw_of_group hp (I.cell_sorted hp hf (k+1) r) (I.cell_count hp hf cap) empty
      have f2 : 2≤f := by have l := I.left;have u := (I.profile hp hf).right;change I.alpha<I.β at l;omega
      have p2 := Nat.pow_le_pow_right (by omega : 0<p) f2
      have big : p+1≤p^f := by
        have u := Nat.mul_le_mul_right p (by omega : 2≤p)
        rw [Nat.pow_succ,Nat.pow_one] at p2
        omega
      have mult := Nat.mul_le_mul_right (peak p (I.cell hp hf (k+1) r)) big
      rw [Nat.succ_mul] at mult
      omega

end Interval
end MZV.SheatsExchange
