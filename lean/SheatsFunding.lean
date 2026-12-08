import SheatsCost
namespace MZV.SheatsExchange
open Packets ExtensionGrowth

theorem peak_le {p : Nat} (hp : 1<p) (xs : List Nat) (ord : xs.Pairwise (fun a b => b≤a)) (n : Nat) :
    peak p (xs.drop n)≤peak p xs := by
  cases xs with
  | nil => simp [peak]
  | cons a xs =>
    cases h : (a::xs).drop n with
    | nil => simp [peak]
    | cons b bs =>
      have bm : b∈a::xs := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
      apply Nat.pow_le_pow_right (by omega)
      rcases List.mem_cons.mp bm with e|m
      · omega
      · exact (List.pairwise_cons.mp ord).1 b m

theorem head_max {p : Nat} (hp : 1<p) {xs : List Nat} (ord : xs.Pairwise (fun a b => b≤a))
    {i : Nat} (im : i∈xs) : p^i≤peak p xs := by
  cases xs with
  | nil => simp at im
  | cons a as =>
    apply Nat.pow_le_pow_right (by omega)
    rcases List.mem_cons.mp im with e|m
    · omega
    · exact (List.pairwise_cons.mp ord).1 _ m

theorem first_funds {p : Nat} (xs : List Nat) {m : Nat} (hm : 0<m) :
    peak p xs≤raw p (xs.take m) := by
  cases xs with
  | nil => simp [peak,raw,total]
  | cons a as =>
    cases m with
    | zero => omega
    | succ m => exact Nat.le_add_right ..

theorem two_fund {p : Nat} (hp : 1<p) (xs : List Nat) (ord : xs.Pairwise (fun a b => b≤a))
    {m : Nat} (enough : 2≤m) :
    peak p xs+peak p (xs.drop m)≤raw p (xs.take m) := by
  cases xs with
  | nil => simp [peak,raw,total]
  | cons a as =>
    cases m with
    | zero => omega
    | succ m =>
      have second := first_funds (p:=p) as (m:=m) (by omega)
      exact Nat.add_le_add_left (Nat.le_trans (peak_le hp as (List.pairwise_cons.mp ord).2 m) second) _

namespace Interval
variable {p f d : Nat} {U : List Nat} {w : Witness p f d U}
variable (I : Interval p f d U w) (hp : 1<p) (hf : 0<f)

def save (r : Nat) := (I.sourceColumn r).length-(I.profile hp hf).δ 0 r
def freeColumn (r : Nat) := (I.sourceColumn r).take (I.save hp hf r)

theorem split_source (r : Nat) : I.sourceColumn r=I.freeColumn hp hf r++I.cell hp hf 0 r := by
  rw [I.cell_eq hp hf];exact (List.take_append_drop ..).symm

theorem col_mem (i r : Nat) : i∈I.sourceColumn r ↔ i∈U ∧ idx f I.s i=r := by
  simp [sourceColumn,group,sorted]

include hp hf in
theorem below_beta {i : Nat} (hi : i∈I.sourceColumn I.β) : i≤I.x := by
  obtain ⟨iu,ir⟩ := (I.col_mem ..).mp hi
  apply Nat.le_of_not_lt
  intro lt
  have used := (List.mem_append.mp (w.aBal.mem_iff.mp iu)).resolve_left (by simpa [I.free] using Nat.ne_of_gt lt)
  apply no_substitution hp hf w I.sLt used (by
    change raw p w.F<p^i;rw [I.free];simpa [raw,total] using Nat.pow_lt_pow_of_lt hp lt)
    (ys:=[I.x]) (I.free ▸ List.Sublist.refl _) 
  change p^I.β+0=p^idx f I.s i;rw [ir,Nat.add_zero]

theorem save_beta : I.save hp hf I.β=0 := by
  have e := I.original_counts hp hf 0 I.β (Nat.mod_lt _ hf)
  rw [poolAt,List.drop_zero] at e
  simp [save,I.sourceLength,I.source_count,(I.profile hp hf).last_full,e]

theorem beta_peak : peak p (I.cell hp hf 0 I.β)=p^I.x := by
  have used : I.x∈U := w.aBal.mem_iff.mpr (List.mem_append_left _ (by simp [I.free]))
  have mem := (I.col_mem I.x I.β).mpr ⟨used,rfl⟩
  have ge := head_max hp (group_sorted _ _ _) mem
  rw [I.cell_eq hp hf];change peak p ((I.sourceColumn I.β).drop (I.save hp hf I.β))=_
  rw [I.save_beta hp hf,List.drop_zero]
  apply Nat.le_antisymm _ ge
  change peak p (I.sourceColumn I.β)≤_
  cases e : I.sourceColumn I.β with
  | nil => simp [peak]
  | cons a as =>
    have m : a∈I.sourceColumn I.β := e ▸ List.mem_cons_self
    exact Nat.pow_le_pow_right (by omega) (I.below_beta hp hf m)

theorem save_front (r : Nat) (ar : I.alpha≤r) (rb : r<I.β) :
    (I.save hp hf r≥p-1 ∨ (I.profile hp hf).δ 0 r=0) ∧
    (r=I.alpha → p≤I.save hp hf r) := by
  have rf : r<f := by have e := (I.profile hp hf).right;omega
  have src := I.source_count r
  have orig := I.original_counts hp hf 0 r rf
  rw [poolAt,List.drop_zero] at orig
  rw [if_neg (show I.β≠r by omega),Nat.add_zero] at src
  change (_≤(I.sourceColumn r).length-_ ∨ _) ∧ (_ → _≤(I.sourceColumn r).length-_)
  rw [I.sourceLength,src,←orig]
  by_cases eq : r=I.alpha
  · subst r;have b := (I.profile hp hf).boundary_full hp;omega
  · have b := (I.profile hp hf).first_full hp (by omega : I.alpha<r) rb;omega

theorem one_funded {r : Nat} (ar : I.alpha≤r) (rb : r<I.β) :
    peak p (I.cell hp hf 0 r)≤raw p (I.freeColumn hp hf r) := by
  obtain ⟨either,_⟩ := I.save_front hp hf r ar rb
  rcases either with h|e
  · rw [I.cell_eq hp hf]
    exact Nat.le_trans (peak_le hp _ (group_sorted ..) _) (first_funds _ (m:=I.save hp hf r) (by omega))
  · simp [I.cell_eq hp hf,e,peak]

theorem bonus_funded (cap : CountBound p U) :
    let r := idx f I.s I.y
    2*p^I.x+peak p (I.cell hp hf 0 r)≤raw p (I.freeColumn hp hf r) := by
  let r := idx f I.s I.y
  change 2*p^I.x+peak p (I.cell hp hf 0 r)≤_
  obtain ⟨ar,rb⟩ := I.support I.y I.inG
  have ym : I.y∈I.sourceColumn r := (I.col_mem ..).mpr
    ⟨w.bBal.mem_iff.mpr (List.mem_append_left _ I.inG),rfl⟩
  have big := head_max hp (group_sorted ..) ym
  change p^I.y≤peak p (I.sourceColumn r) at big
  have base : 2*p^I.x≤p^I.y := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 2≤p))
    (by rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right (by omega) I.larger)
  have bounds := I.save_front hp hf r ar rb
  rw [I.cell_eq hp hf]
  change 2*p^I.x+peak p ((I.sourceColumn r).drop (I.save hp hf r)) ≤ raw p ((I.sourceColumn r).take (I.save hp hf r))
  by_cases two : 2≤I.save hp hf r
  · exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans base big) _)
      (two_fund hp _ (group_sorted ..) two)
  have zlen : 0<(I.sourceColumn r).length := List.length_pos_of_mem ym
  by_cases zer : (I.profile hp hf).δ 0 r=0
  · simp only [save,zer,Nat.sub_zero,List.drop_length,peak,Nat.add_zero,List.take_length]
    exact Nat.le_trans (Nat.le_trans base big) (by
      simpa using first_funds (p:=p) (I.sourceColumn r) (m:=(I.sourceColumn r).length) zlen)
  have few := bounds.1.resolve_right zer
  have p2 : p=2 := by omega
  have one : I.save hp hf r=1 := by omega
  have parity : r≠I.alpha := by intro e;have v := bounds.2 e;omega
  have sorted := group_sorted (idx f I.s) r U
  change (I.sourceColumn r).Pairwise _ at sorted
  have unit (i : Nat) (im : i∈I.sourceColumn r) : idx f I.s i=r := ((I.col_mem ..).mp im).2
  have cnt : CountBound p (I.sourceColumn r) := by
    intro i
    have v := (List.filter_sublist (p:=fun a => idx f I.s a==r) (l:=Interval.sorted U)).count_le i
    change (I.sourceColumn r).count i≤_ at v
    change _≤(U.mergeSort _).count i at v
    rw [(List.mergeSort_perm U _).count_eq] at v
    exact Nat.lt_of_le_of_lt v (cap i)
  have gap := peak_gap (s:=I.s) hp hf (I.sourceColumn r) sorted cnt unit (I.save hp hf r) few
  have xlarge : I.x+2≤I.y := by
    have l := I.larger
    by_cases e : I.y=I.x+1
    · have next : idx f I.s I.y=(I.β+1)%f := by
        change (I.y+I.s)%f=((I.x+I.s)%f+1)%f
        rw [Nat.mod_add_mod,e];congr 1;omega
      have b := (I.profile hp hf).right
      change I.alpha≤r at ar;change r<I.β at rb
      change r=(I.β+1)%f at next
      by_cases test : I.β+1<f
      · rw [Nat.mod_eq_of_lt test] at next;omega
      · rw [show I.β+1=f by omega,Nat.mod_self] at next;omega
    · omega
  have big4 : 4*p^I.x≤p^I.y := by
    have hx := Nat.pow_le_pow_right (by omega : 0<p) xlarge
    rw [Nat.pow_add,Nat.mul_comm] at hx
    have eq : p^2=4 := by rw [p2]
    rwa [eq] at hx
  have q2 : 2≤p^f := by have h := Nat.pow_lt_pow_of_lt hp hf;simpa using h
  have double := Nat.mul_le_mul_right (peak p ((I.sourceColumn r).drop (I.save hp hf r))) q2
  have fund := first_funds (p:=p) (I.sourceColumn r) (m:=I.save hp hf r) (by omega)
  omega

end Interval
end MZV.SheatsExchange
