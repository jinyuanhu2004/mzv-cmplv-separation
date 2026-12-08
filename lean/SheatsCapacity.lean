import SheatsHeight

/-! All digit budgets, including q-odd budgets. The carry-free feasibility
test only uses the f cyclic weighted sums (Sheats, Proposition 4.3). -/
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

def clipped (p m : Nat) (T : Nat → Nat) : Nat → Nat
  | 0 => m
  | j+1 => min (p*clipped p m T j) (T (j+1))

private theorem clip_bounds {p m : Nat} (hp : 1<p) (T : Nat → Nat) (cap : ∀i,m≤T i) (i : Nat) :
    m≤clipped p m T i ∧ clipped p m T i≤T i := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,cap 0⟩
  | succ i ih =>
    rw [clipped]
    have l := Nat.mul_le_mul_right (clipped p m T i) (show 1≤p by omega)
    rw [Nat.one_mul] at l
    exact ⟨Nat.le_min.mpr ⟨Nat.le_trans ih.1 l,cap _⟩,Nat.min_le_right ..⟩

def Holds (p f m : Nat) (xs : List Nat) : Prop :=
  ∃ rows : List (List Nat), rows.length=m ∧ (∀r∈rows,packet p (p^f) r) ∧ ∀i,rows.flatten.count i≤xs.count i

theorem capacity_iff {p f : Nat} (hp : 1<p) (hf : 0<f) (m : Nat) (xs : List Nat) :
    Holds p f m xs ↔ ∀j, m*(p^f-1)≤total (weight p f j) xs := by
  constructor
  · rintro ⟨rows,len,good,cap⟩ j
    rw [←len]
    have small := (flatten_large hp hf rows good j).1
    suffices lim : ∀ (as bs : List Nat), (∀i,as.count i≤bs.count i) →
        total (weight p f j) as≤total (weight p f j) bs by exact Nat.le_trans small (lim _ _ cap)
    intro as
    induction as with
    | nil => exact fun _ _ => Nat.zero_le _
    | cons a as ih =>
      intro bs cnt
      have v := cnt a
      simp only [List.count_cons,beq_self_eq_true,if_true] at v
      have mem : a∈bs := List.count_pos_iff.mp (by omega)
      have perm := List.perm_cons_erase mem
      rw [total_perm _ perm]
      apply Nat.add_le_add_left
      apply ih
      intro i
      have hh := cnt i
      rw [perm.count_eq] at hh
      simp only [List.count_cons] at hh
      omega
  · intro enough
    by_cases mz : m=0
    · subst m;exact ⟨[],rfl,by simp,by simp⟩
    let e := p^f-1
    have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
    have ep : 0<e := by dsimp [e];omega
    obtain ⟨s,_,small⟩ := least_phase p hf xs
    let val := V p f s xs
    let T := fun i => val i/e
    let mm := T 0
    have cap (i : Nat) : mm≤T i := (Nat.le_div_iff_mul_le ep).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (by simpa [V,val] using small (s+i)))
    have minEnough : m≤mm := by
      apply (Nat.le_div_iff_mul_le ep).mpr
      simpa [V,val,e] using enough s
    let B := clipped p mm T
    let C := fun j => p*B j-B (j+1)
    have loop : val f=val 0 := by simpa [val] using periodic p f s 0 xs
    have endT : T f=mm := congrArg (·/e) loop
    have endB : B f=B 0 := by
      have b := clip_bounds hp T cap f
      rw [endT] at b
      exact Nat.le_antisymm b.2 b.1
    have bound (j : Nat) (hj : j<f) : C j≤(xs.map (key f s)).count j := by
      let hits := (xs.map (key f s)).count j
      have lo : e*B j≤val j := Nat.le_trans (Nat.mul_le_mul_left e (clip_bounds hp T cap j).2) (Nat.mul_div_le ..)
      have cost := Nat.mul_le_mul_left p lo
      have step : p*val j=val (j+1)+e*hits := V_step hp hf s j hj xs
      rw [step,←Nat.mul_assoc p e,Nat.mul_comm p e,Nat.mul_assoc] at cost
      have small' : val (j+1)<(T (j+1)+1)*e := (Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
      have upper : e*(p*B j)<e*(T (j+1)+hits+1) := by
        have v := Nat.add_lt_add_right small' (e*hits)
        rw [Nat.mul_comm (T (j+1)+1) e,←Nat.mul_add,show T (j+1)+1+hits=T (j+1)+hits+1 by omega] at v
        exact Nat.lt_of_le_of_lt cost v
      have ub := Nat.lt_of_mul_lt_mul_left upper
      change p*B j-min (p*B j) (T (j+1))≤hits
      by_cases le : p*B j≤T (j+1)
      · rw [Nat.min_eq_left le];omega
      · rw [Nat.min_eq_right (by omega)];omega
    let ys := chooseUnits (key f s) C xs
    have count (j : Nat) (hj : j<f) : (ys.map (key f s)).count j=C j := by
      dsimp only [ys];rw [choose_count,Nat.min_eq_left (bound j hj)]
    have eq (j : Nat) (hj : j≤f) : V p f s ys j=e*B j := by
      apply cycle_unique hp hf (V p f s ys) (fun i => e*B i) C ?_ (congrArg (e*·) endB) ?_ ?_ j hj
      · simpa using periodic p f s 0 ys
      · intro i hi;rw [←count i hi];exact V_step hp hf s i hi ys
      · intro i _
        have le : B (i+1)≤p*B i := Nat.min_le_left ..
        change p*(e*B i)=e*B (i+1)+e*(p*B i-B (i+1))
        rw [←Nat.mul_assoc,Nat.mul_comm p e,Nat.mul_assoc,←Nat.mul_add]
        congr 1;omega
    have dy : e∣raw p ys := by
      apply (raw_dvd hp hf ys).mpr
      apply (rotated_dvd hp hf (Nat.mod_lt s hf) ys).mp
      rw [phase_mod]
      have h : total (weight p f s) ys=e*B 0 := by simpa [V] using eq 0 (Nat.zero_le _)
      exact ⟨B 0,h⟩
    have ok (j : Nat) : m*e≤total (weight p f j) ys := by
      let i := ((j%f)+f-(s%f))%f
      have hi := Nat.mod_lt s hf
      have hj := Nat.mod_lt j hf
      have e1 : (s+i)%f=j%f := by
        dsimp only [i];rw [Nat.add_mod_mod,←Nat.mod_add_mod,show s%f+(j%f+f-s%f)=j%f+f by omega,Nat.add_mod_right,Nat.mod_mod]
      have e2 : V p f s ys i=total (weight p f j) ys := by
        unfold V;rw [←phase_mod p f (s+i),e1,phase_mod]
      rw [←e2,eq i (Nat.le_of_lt (Nat.mod_lt _ hf)),Nat.mul_comm m e]
      exact Nat.mul_le_mul_left _ (Nat.le_trans minEnough (clip_bounds hp T cap i).1)
    obtain ⟨rows,rl,rg,rp⟩ := partition_height hp hf m (by omega) ys dy ok
    exact ⟨rows,rl,rg,fun i => (rp.count_eq i) ▸ (choose_sub (key f s) C xs).count_le i⟩

end MZV.SheatsExchange
