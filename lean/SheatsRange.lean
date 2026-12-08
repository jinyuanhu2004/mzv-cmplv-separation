import SheatsLayout
namespace MZV.SheatsExchange
open Packets ExtensionGrowth
/-- Residue extraction retains the original order of the coins. -/
def group (key : Nat → Nat) (r : Nat) (xs : List Nat) := xs.filter (fun i => key i==r)

theorem group_len (key : Nat → Nat) (r : Nat) (xs : List Nat) :
    (group key r xs).length=(xs.map key).count r := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [group,List.filter_cons,List.map_cons,List.count_cons,beq_iff_eq] at ih ⊢
    split <;> simp_all

theorem group_choose (key needs : Nat → Nat) (r : Nat) (xs : List Nat) :
    group key r (chooseUnits key needs xs)=
      (group key r xs).drop ((group key r xs).length-needs r) := by
  induction xs with
  | nil => simp [chooseUnits,group]
  | cons a xs ih =>
    rw [chooseUnits];by_cases e : key a=r
    · rw [show group key r (a::xs)=a::group key r xs by simp [group,e]]
      simp only [e,←group_len,List.length_cons]
      split <;> rename_i cond
      · rw [show (group key r xs).length+1-needs r=((group key r xs).length-needs r)+1 by omega,
          List.drop_succ_cons,ih]
      · rw [show group key r (a::chooseUnits key needs xs)=a::group key r (chooseUnits key needs xs) by simp [group,e],
          show (group key r xs).length+1-needs r=0 by omega,List.drop_zero,
          ih,show (group key r xs).length-needs r=0 by omega,List.drop_zero]
    · have drop : ∀as : List Nat,group key r (a::as)=group key r as := by
        intro as;simp [group,e]
      rw [drop];split
      · exact ih
      · rwa [drop]

theorem group_count (key : Nat → Nat) (r i : Nat) (xs : List Nat) :
    (group key r xs).count i=if key i=r then xs.count i else 0 := by
  induction xs with
  | nil => simp [group]
  | cons a xs ih =>
    by_cases same : a=i
    · subst a;by_cases fit : key i=r <;> simp_all [group,List.count_cons]
    · by_cases fit : key a=r <;> by_cases tgt : key i=r <;> simp_all [group,List.count_cons]

theorem group_sorted (key : Nat → Nat) (r : Nat) (xs : List Nat) :
    (group key r (Interval.sorted xs)).Pairwise (fun a b => b≤a) := by
  apply List.Pairwise.sublist (List.filter_sublist ..)
  simpa [Interval.sorted] using List.sorted_mergeSort (le:=fun a b : Nat => decide (b≤a))
    (fun a b c h₁ h₂ => by simpa only [decide_eq_true_eq] using Nat.le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁))
    (fun a b => by simp;omega) xs

theorem same_gap {f s a b : Nat} (hf : 0<f) (lt : a<b) (eq : idx f s a=idx f s b) :
    a+f≤b := by
  let g := b-a
  have de : b+s=(a+s)+g := by dsimp [g];omega
  change (a+s)%f=(b+s)%f at eq
  rw [de,Nat.add_mod (a+s) g f] at eq
  have m := Nat.mod_lt (a+s) hf
  have n := Nat.mod_lt g hf
  have zero : g%f=0 := by
    by_cases small : (a+s)%f+g%f<f
    · rw [Nat.mod_eq_of_lt small] at eq;omega
    · have wrap : ((a+s)%f+g%f)%f=(a+s)%f+g%f-f := by
        rw [Nat.mod_eq_sub_mod (show f≤(a+s)%f+g%f by omega),Nat.mod_eq_of_lt (by omega)]
      rw [wrap] at eq;omega
  have z := Nat.div_add_mod g f
  have dd : 0<g/f := by
    apply Nat.pos_of_ne_zero;intro e;rw [e,zero] at z;simp [g] at z;omega
  have lower := Nat.mul_le_mul_left f (show 1≤g/f by omega)
  rw [Nat.mul_one] at lower
  dsimp [g] at *;omega

def peak (p : Nat) : List Nat → Nat
  | [] => 0
  | x::_ => p^x

theorem raw_of_group {p : Nat} (hp : 1<p) {xs : List Nat}
    (ord : xs.Pairwise (fun a b => b≤a)) (cap : CountBound p xs) :
    xs≠[] → raw p xs<p*peak p xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    intro _
    have z := low_raw hp (x+1) (x::xs)
      (fun i hi => by rcases List.mem_cons.mp hi with e|h
                      · omega
                      · have t := (List.pairwise_cons.mp ord).1 i h;omega) cap
    simpa [peak,Nat.pow_succ'] using z

/-- Skipping p−1 places in a residue column reduces a positive leading
coin by a factor of at least p^f. -/
theorem peak_gap {p f s r : Nat} (hp : 1<p) (hf : 0<f) (xs : List Nat)
    (ord : xs.Pairwise (fun a b => b≤a)) (cap : CountBound p xs)
    (res : ∀i∈xs,idx f s i=r) (m : Nat) (enough : p-1≤m) :
    p^f*peak p (xs.drop m) ≤ peak p xs := by
  cases xs with
  | nil => simp [peak]
  | cons x xs =>
    cases hd : (x::xs).drop m with
    | nil => simp [hd,peak]
    | cons y ys =>
      have ml : m<(x::xs).length := by
        have e := congrArg List.length hd
        simp only [List.length_drop,List.length_cons] at e ⊢;omega
      have ymem : y∈x::xs := List.mem_of_mem_drop (hd ▸ List.mem_cons_self)
      have yle : y≤x := by rcases List.mem_cons.mp ymem with e|h
                           · omega
                           · exact (List.pairwise_cons.mp ord).1 y h
      have ylt : y<x := by
        apply Nat.lt_of_le_of_ne yle
        intro eq;subst y
        have same (j : Nat) (jl : j<m) : (x::xs)[j]'(by omega)=x := by
          have len := congrArg List.length hd
          simp at len
          have low := (List.pairwise_iff_getElem.mp ord) (i:=j) (j:=m) (by omega) (by omega) jl
          have atM : (x::xs)[m]'(by omega)=x := by
            have t := congrArg (fun l : List Nat => l[0]?) hd
            simpa [List.getElem?_eq_getElem (l:=x::xs) (i:=m) (by omega),List.getElem?_drop] using t
          rw [atM] at low
          have up : (x::xs)[j]'(by omega)≤x := by
            rcases List.mem_cons.mp (List.getElem_mem (l:=x::xs) (n:=j) (by omega)) with e|h
            · omega
            · exact (List.pairwise_cons.mp ord).1 _ h
          omega
        have rep : (x::xs).take m=List.replicate m x := by
          apply List.ext_getElem
          · have e := congrArg List.length hd;simp at e;simp;omega
          · intro j hj hk
            simpa [List.getElem_take,List.getElem_replicate] using same j (by simpa using hk)
        have b := cap x
        rw [←List.take_append_drop m (x::xs),List.count_append,rep,hd] at b
        simp [List.count_cons] at b;omega
      have gap := same_gap hf ylt ((res y ymem).trans (res x List.mem_cons_self).symm)
      simp only [hd,peak,←Nat.pow_add]
      apply Nat.pow_le_pow_right (by omega)
      omega

end MZV.SheatsExchange
