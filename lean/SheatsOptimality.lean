import SheatsFunding
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

theorem sumN_strict {g h : Nat → Nat} (n : Nat) (le : ∀i,i<n → g i≤h i)
    {r : Nat} (rf : r<n) (lt : g r<h r) : sumN g n<sumN h n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN,sumN]
    by_cases eq : r=n
    · apply Nat.add_lt_add_of_le_of_lt (sumN_le n (fun i hi => le i (by omega)));exact eq ▸ lt
    · have q := le n (by omega)
      have v := ih (fun i hi => le i (by omega)) (by omega)
      omega

theorem sumN_ext {g h : Nat → Nat} (n : Nat) (eq : ∀i,i<n → g i=h i) : sumN g n=sumN h n :=
  Nat.le_antisymm (sumN_le n (fun i hi => Nat.le_of_eq (eq i hi))) (sumN_le n (fun i hi => Nat.le_of_eq (eq i hi).symm))

theorem raw_reverse (p : Nat) (l : List Nat) : raw p l.reverse=raw p l :=
  raw_perm p (List.reverse_perm l)

namespace Interval
variable {p f d : Nat} {U : List Nat} {w : Witness p f d U}
variable (I : Interval p f d U w) (hp : 1<p) (hf : 0<f)

def oldCell (r k : Nat) := group (idx f I.s) r (poolAt w k)

theorem oldCell_bounded (r k : Nat) (i : Nat) :
    (I.oldCell r k).count i≤(I.sourceColumn r).count i := by
  simp only [oldCell,sourceColumn,group_count]
  split
  · have base := w.best.1.2 i
    have perm : (sorted U).Perm U := List.mergeSort_perm ..
    rw [perm.count_eq]
    have eq := congrArg (fun rs : List (List Nat) => rs.flatten.count i) (List.take_append_drop k w.A)
    simp only [List.flatten_append,List.count_append] at eq
    change (w.A.drop k).flatten.count i≤_;omega
  · exact Nat.le_refl _

theorem outside_cost {k r : Nat} (rf : r<f) (out : r<I.alpha ∨ I.β<r) :
    raw p (I.cell hp hf k r)≤raw p (I.oldCell r k) := by
  let ys := I.oldCell r k
  let as := I.sourceColumn r
  have so : as.reverse.Pairwise (·≤·) := List.pairwise_reverse.mpr (group_sorted (idx f I.s) r U)
  change as.reverse.Pairwise (·≤·) at so
  have ec : (I.profile hp hf).δ k r=ys.length := by
    rw [(I.profile hp hf).fixed out,I.original_counts hp hf k r rf]
    exact (group_len ..).symm
  have h := (PrimeGrowth.sorted_prefix_min p hp as.reverse ys so
    (fun i => by rw [List.count_reverse];exact I.oldCell_bounded r k i)).2 ys.length (Nat.le_refl _)
  rw [I.cell_eq hp hf,ec]
  rwa [List.take_reverse,raw_reverse] at h

theorem col_mass_source : sumN (fun r => raw p (I.freeColumn hp hf r)) f+raw p (I.clip hp hf 0)=raw p U := by
  have a := split_raw (p:=p) hf I.s (sorted U)
  have b := split_raw (p:=p) hf I.s (I.clip hp hf 0)
  have perm : (sorted U).Perm U := List.mergeSort_perm ..
  rw [raw_perm p perm] at a
  rw [b,a]
  change sumN _ f+sumN (fun r => raw p (I.cell hp hf 0 r)) f=sumN (fun r => raw p (I.sourceColumn r)) f
  rw [←sumN_add];apply congrArg (sumN · f);funext r
  rw [I.split_source hp hf r,raw_join]

theorem shallower (cap : CountBound p U) : cost p (I.candidate hp hf)<cost p w.A := by
  let Z := I.candidate hp hf
  have posd : 0<d := by
    apply Nat.pos_of_ne_zero;intro z
    have e : w.A=[] := List.length_eq_zero_iff.mp (w.aLen.trans z)
    have t := w.better;rw [e] at t;exact Nat.not_lt_zero _ t
  let n := d-1
  have nd : d=n+1 := by dsimp [n];omega
  let loss := fun r => sumN (fun i => raw p (I.cell hp hf (0+(i+1)) r)) n
  let old := fun r => sumN (fun i => raw p (I.oldCell r (i+1))) n
  let free := fun r => raw p (I.freeColumn hp hf r)
  let X := p^I.x
  let special := idx f I.s I.y
  have sp := I.support I.y I.inG
  change I.alpha≤special ∧ special<I.β at sp
  have rb := (I.profile hp hf).right
  have local_ (r : Nat) (rf : r<f) : loss r+(if special=r then 2*X else 0)≤
      (old r+free r)+(if I.β=r then X else 0) := by
    by_cases b : I.β=r
    · subst r
      have ne : special≠I.β := by omega
      have h := (I.peak_tail hp hf cap (r:=I.β) (by have l := I.left;exact Nat.le_of_lt l)
        (Nat.le_refl _) 0 n (by omega)).1
      rw [I.beta_peak hp hf] at h
      change loss I.β≤X at h
      simp [ne];omega
    · rw [if_neg b,Nat.add_zero]
      by_cases active : I.alpha≤r ∧ r<I.β
      · have l := (I.peak_tail hp hf cap active.1 (Nat.le_of_lt active.2) 0 n (by omega)).1
        change loss r≤_ at l
        by_cases star : special=r
        · subst r;rw [if_pos rfl]
          have enough := I.bonus_funded hp hf cap
          change 2*X+peak p (I.cell hp hf 0 special)≤free special at enough
          omega
        · rw [if_neg star,Nat.add_zero];exact Nat.le_trans l (Nat.le_trans
            (I.one_funded hp hf active.1 active.2) (Nat.le_add_left ..))
      · have outside : r<I.alpha ∨ I.β<r := by omega
        have ne : special≠r := by omega
        rw [if_neg ne,Nat.add_zero]
        apply Nat.le_trans _ (Nat.le_add_right ..)
        exact sumN_le n (fun i _ => by simpa using I.outside_cost hp hf (k:=i+1) rf outside)
  have strict : loss I.β+(if special=I.β then 2*X else 0)<
      (old I.β+free I.β)+(if I.β=I.β then X else 0) := by
    have pos : 0<p^I.x := Nat.pow_pos (by omega)
    have h := (I.peak_tail hp hf cap (r:=I.β) (Nat.le_of_lt I.left) (Nat.le_refl _) 0 n (by omega)).2
    rw [I.beta_peak hp hf] at h
    have he : loss I.β<X := h pos
    simp [show special≠I.β by omega];omega
  have all := sumN_strict f local_ rb strict
  rw [sumN_add,sumN_add,sumN_add,sumN_single,sumN_single,
    if_pos (by omega : special<f),if_pos rb] at all
  have oldCost : cost p w.A=raw p w.A.flatten+sumN old f := by
    rw [cost_suffix,w.aLen.trans nd,sumN_shift,List.drop_zero]
    congr 1
    change _=sumN (fun r => sumN (fun i => raw p (I.oldCell r (i+1))) n) f
    rw [←sumN_swap (fun i r => raw p (I.oldCell r (i+1))) n f]
    apply sumN_ext n;intro i _;exact split_raw (p:=p) hf I.s _
  have newCost : cost p Z=raw p (I.clip hp hf 0)+sumN loss f := by
    rw [cost_suffix,(I.candidate_length hp hf).trans nd,sumN_shift,List.drop_zero]
    congr 1
    · exact (raw_perm p (by simpa [Z] using I.candidate_suffix hp hf (k:=0) (by omega))).symm
    · change _=sumN (fun r => sumN (fun i => raw p (I.cell hp hf (0+(i+1)) r)) n) f
      rw [←sumN_swap (fun i r => raw p (I.cell hp hf (0+(i+1)) r)) n f]
      apply sumN_ext n;intro i hi
      have e := raw_perm p (I.candidate_suffix hp hf (k:=i+1) (by omega : i+1≤d))
      rw [←e,Nat.zero_add];exact split_raw (p:=p) hf I.s _
  have src := I.col_mass_source hp hf
  change sumN free f+_=raw p U at src
  have original := raw_perm p w.aBal
  rw [raw_join,I.free] at original
  change raw p U=p^I.x+0+raw p w.A.flatten at original
  change cost p Z<cost p w.A
  rw [oldCost,newCost]
  change _=X+0+_ at original
  omega

end Interval
end MZV.SheatsExchange
