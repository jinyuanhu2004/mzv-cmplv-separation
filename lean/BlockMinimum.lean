import BlockDigits

namespace MZV.BlockGrowth
open Packets GeneralGrowth

def credits (q u h j : Nat) : List Nat :=
  if j<h then List.replicate (q-1) j
  else List.replicate (q-1-u) j ++ List.replicate u (j+1)

def pool (q u h : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => credits q u h d ++ pool q u h d

def plan (q u h : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => raw q (credits q u h d) :: plan q u h d

theorem plan_len (q u h d : Nat) : (plan q u h d).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [plan,ih]

theorem plan_sum (q u h d : Nat) : (plan q u h d).sum=raw q (pool q u h d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [plan,pool,raw_join,ih]

theorem pool_len {q u : Nat} (hu : u<q) (h d : Nat) : (pool q u h d).length=d*(q-1) := by
  induction d with
  | zero => simp [pool]
  | succ d ih =>
    simp only [pool,List.length_append,ih,Nat.succ_mul]
    simp [credits]; split <;> simp <;> omega

theorem pool_count {q u : Nat} (hu : u<q) (h d j : Nat) :
    (pool q u h d).count j = if j<d then (if j=h then q-1-u else q-1)
      else if d=j ∧ h<d then u else 0 := by
  induction d with
  | zero => simp [pool]
  | succ d ih =>
    rw [pool,List.count_append,ih]
    simp only [credits,List.count_append,List.count_replicate]
    split <;> simp only [List.count_append,List.count_replicate]
    all_goals by_cases b1 : j<d <;> by_cases b2 : j=d <;> by_cases b3 : j=d+1 <;>
      by_cases b4 : j=h <;> by_cases b5 : h<d <;>
      simp (disch := omega) only [beq_iff_eq,if_pos,if_neg] <;> omega

private theorem smooth (_q : Nat) (g : Nat→Nat) {xs ys : List Nat}
    (h : ∀i, 0<g i → ys.count i≤xs.count i) : total g ys ≤ total g xs := by
  induction ys generalizing xs with
  | nil => exact Nat.zero_le _
  | cons a ys ih =>
    by_cases ha : g a = 0
    · change g a+total g ys ≤ _
      rw [ha,Nat.zero_add]
      apply ih
      intro i gi
      have hc := h i gi
      simp only [List.count_cons] at hc
      omega
    · have cap := h a (Nat.pos_of_ne_zero ha)
      simp only [List.count_cons,beq_self_eq_true,if_true] at cap
      have mem : a∈xs := List.count_pos_iff.mp (by omega)
      have rawErase (zs : List Nat) (ma : a∈zs) : g a + total g (zs.erase a)=total g zs := by
        induction zs with
        | nil => simp at ma
        | cons b zs iz =>
          by_cases beq : b=a
          · subst b; simp [total]
          · rw [List.erase_cons_tail (by simpa using beq)]
            change g a+(g b+_) = g b+_
            have t := iz ((List.mem_cons.mp ma).resolve_left (Ne.symm beq))
            omega
      rw [←rawErase xs mem]
      apply Nat.add_le_add_left
      apply ih
      intro i gi
      have hh := h i gi
      have eq := (List.perm_cons_erase mem).count_eq i
      rw [eq] at hh
      simp only [List.count_cons] at hh
      omega

private theorem raw_bound {q : Nat} (hq : 1<q) (d : Nat) (xs ys : List Nat)
    (hl : xs.length≤ys.length) (top : ∀i∈xs, i≤d) (low : ∀i, i<d → ys.count i≤xs.count i) :
    raw q xs ≤ raw q ys := by
  let gain := fun i => q^d-q^i
  have saving := smooth q gain (xs:=xs) (ys:=ys) (fun i hi => low i (by
    apply Nat.lt_of_not_ge
    intro ge
    have le : q^d≤q^i := Nat.pow_le_pow_right (by omega) ge
    exact (by dsimp only [gain] at hi; omega)))
  have exactCost (as : List Nat) (cap : ∀i∈as, i≤d) :
      raw q as + total gain as = as.length * q^d := by
    induction as with
    | nil => simp [raw,total]
    | cons a as ih =>
      have le := Nat.pow_le_pow_right (by omega : 0<q) (cap a (by simp))
      have hh := ih (fun i hi => cap i (by simp [hi]))
      change q^a+raw q as+(q^d-q^a+total gain as)=(as.length+1)*q^d
      rw [Nat.succ_mul]; omega
  have lowerCost (as : List Nat) : as.length * q^d ≤ raw q as + total gain as := by
    induction as with
    | nil => simp [raw,total]
    | cons a as ih =>
      change (as.length+1)*q^d ≤ q^a+raw q as+(q^d-q^a+total gain as)
      rw [Nat.succ_mul];omega
  have e := exactCost xs top
  have b := lowerCost ys
  have l := Nat.mul_le_mul_right (q^d) hl
  omega

theorem digit_one_block {q u : Nat} (hq : 1<q) (hu : u<q) (h j : Nat) :
    digit q (q^h*u) j=if j=h then u else 0 := by
  rw [digit_single hq]
  by_cases lt : j<h
  · simp [lt,show j≠h by omega]
  · by_cases eq : j=h
    · subst j; simp [digit,Nat.mod_eq_of_lt hu]
    · have gt : 0<j-h := by omega
      have bound : u<q^(j-h) := Nat.lt_of_lt_of_le hu (by
        simpa using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤j-h by omega))
      simp [lt,eq,digit,Nat.div_eq_of_lt bound]

theorem plan_sum_lower {q u : Nat} (hq : 1<q) (hu : u<q) (h : Nat) (ys : List Nat)
    (good : admissible q q (1+q^h*u) ys) :
    (plan q u h ys.length).sum ≤ ys.sum := by
  obtain ⟨part,cap⟩ := (admissible_iff_budget hq _ _ (by omega) ys).mp good
  obtain ⟨zs,hz,hl,hc⟩ := PrimeGrowth.all_coins hq ys part
  rw [plan_sum,←hz]
  apply raw_bound hq ys.length _ _ ((pool_len hu _ _) ▸ hl)
  · intro i mem
    have pos := List.count_pos_iff.mpr mem
    rw [pool_count hu] at pos
    split at pos <;> split at pos <;> omega
  · intro i lt
    rw [hc,pool_count hu,if_pos lt]
    have hi := cap i
    rw [show 1+q^h*u-1=q^h*u by omega,digit_one_block hq hu] at hi
    split <;> (split at hi <;> omega)

theorem plan_optimal {q u : Nat} (hq : 1<q) (hu : u<q) (h : Nat) (ys : List Nat)
    (good : admissible q q (1+q^h*u) ys) :
    offsetCost 0 (plan q u h ys.length)≤offsetCost 0 ys ∧
      (offsetCost 0 ys=offsetCost 0 (plan q u h ys.length) → ys=plan q u h ys.length) := by
  induction ys with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons a ys ih =>
    have hg := (admissible_iff_budget hq _ _ (by omega) _).mp good
    have gt : admissible q q (1+q^h*u) ys :=
      (admissible_iff_budget hq _ _ (by omega) _).mpr ⟨fun x hx => hg.1 x (by simp [hx]),fun i => by
        have z := hg.2 i; simp only [digitLoad] at z; omega⟩
    obtain ⟨lt,uniq⟩ := ih gt
    have sum := plan_sum_lower hq hu h _ good
    simp only [List.length_cons,plan] at sum ⊢
    rw [PrimeGrowth.cost_cons,PrimeGrowth.cost_cons]
    refine ⟨by omega,?_⟩
    intro e
    have ht := uniq (by omega)
    have hs : (a::ys).sum=(raw q (credits q u h ys.length)::plan q u h ys.length).sum := by omega
    simp only [List.sum_cons] at hs
    have eq : a=raw q (credits q u h ys.length) := by
      have te := congrArg List.sum ht; omega
    exact (congrArg (·::ys) eq).trans (congrArg (raw q (credits q u h ys.length)::·) ht)

end MZV.BlockGrowth
