import SheatsConcentration

/-! The cyclic height coordinates for the Carlitz–Sheats digit matrices. -/
namespace MZV.SheatsExchange
open Packets

def V (p f s : Nat) (xs : List Nat) (j : Nat) := total (weight p f (s+j)) xs

def key (f s i : Nat) := f-1-(i+s)%f

private theorem wrap {f : Nat} (hf : 0<f) (a s j : Nat) (hj : j<f) :
    ((a+(s+j))%f=f-1) ↔ key f s a=j := by
  have e : (a+(s+j))%f=(((a+s)%f)+j)%f := by rw [←Nat.add_assoc,Nat.mod_add_mod]
  rw [e,key]
  have hr := Nat.mod_lt (a+s) hf
  by_cases lt : (a+s)%f+j<f
  · rw [Nat.mod_eq_of_lt lt];omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega

private theorem phase_step {p f : Nat} (hp : 1<p) (hf : 0<f) (a s j : Nat) (hj : j<f) :
    p*weight p f (s+j) a = weight p f (s+(j+1)) a +
      (if key f s a=j then p^f-1 else 0) := by
  have nxt : (a+(s+(j+1)))%f=(((a+(s+j))%f)+1)%f := by
    rw [Nat.mod_add_mod,show a+(s+(j+1))=a+(s+j)+1 by omega]
  have lt := Nat.mod_lt (a+(s+j)) hf
  have pos : 0<p^f := Nat.pow_pos (by omega)
  by_cases eq : key f s a=j
  · have hr := (wrap hf a s j hj).mpr eq
    simp only [weight,nxt,hr,show f-1+1=f by omega,Nat.mod_self,Nat.pow_zero,if_pos eq]
    rw [←Nat.pow_succ',show (f-1).succ=f by omega];omega
  · have hr : (a+(s+j))%f≠f-1 := fun he => eq ((wrap hf a s j hj).mp he)
    simp only [weight,nxt,Nat.mod_eq_of_lt (by omega : (a+(s+j))%f+1<f),if_neg eq,Nat.add_zero,
      Nat.pow_succ']

theorem V_step {p f : Nat} (hp : 1<p) (hf : 0<f) (s j : Nat) (hj : j<f) (xs : List Nat) :
    p*V p f s xs j=V p f s xs (j+1) + (p^f-1)*(xs.map (key f s)).count j := by
  induction xs with
  | nil => simp [V,total]
  | cons a xs ih =>
    change p*(weight p f (s+j) a+V p f s xs j)=
      weight p f (s+(j+1)) a+V p f s xs (j+1)+(p^f-1)*_
    rw [Nat.mul_add,phase_step hp hf a s j hj,ih]
    simp only [List.map_cons,List.count_cons,beq_iff_eq,Nat.mul_add]
    by_cases e : key f s a=j <;> simp [e] <;> omega

theorem periodic (p f s j : Nat) (xs : List Nat) : V p f s xs (j+f)=V p f s xs j := by
  unfold V
  rw [←phase_mod p f (s+(j+f)),←phase_mod p f (s+j),←Nat.add_assoc,Nat.add_mod_right]

theorem V_div {p f : Nat} (hp : 1<p) (hf : 0<f) (s j : Nat) {xs : List Nat}
    (h : p^f-1∣raw p xs) : p^f-1∣V p f s xs j := by
  unfold V
  rw [←phase_mod]
  exact (rotated_dvd hp hf (Nat.mod_lt _ hf) xs).mpr ((raw_dvd hp hf xs).mp h)

def chooseUnits (key need : Nat → Nat) : List Nat → List Nat
  | [] => []
  | a::as => if need (key a)≤(as.map key).count (key a) then chooseUnits key need as
      else a::chooseUnits key need as

theorem choose_sub (key need : Nat → Nat) (xs : List Nat) :
    (chooseUnits key need xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih => rw [chooseUnits];split
                    · exact .cons _ ih
                    · exact .cons₂ _ ih

theorem choose_count (key need : Nat → Nat) (xs : List Nat) (j : Nat) :
    ((chooseUnits key need xs).map key).count j=min (need j) ((xs.map key).count j) := by
  induction xs with
  | nil => simp [chooseUnits]
  | cons a xs ih =>
    rw [chooseUnits]
    by_cases eq : key a=j
    · simp only [eq,List.map_cons,List.count_cons,beq_self_eq_true,if_true]
      split <;> rename_i cond
      · rw [ih,Nat.min_eq_left cond,Nat.min_eq_left (by omega)]
      · simp only [List.map_cons,List.count_cons,eq,beq_self_eq_true,if_true,ih,
          Nat.min_eq_right (by omega : (xs.map key).count j≤need j),
          Nat.min_eq_right (by omega : (xs.map key).count j+1≤need j)]
    · simp only [List.map_cons,List.count_cons,beq_iff_eq,if_neg eq,Nat.add_zero]
      split
      · exact ih
      · simpa [List.count_cons,eq] using ih

/-- Split the cyclic integer heights T into one positive layer and a
remainder of height at least m−1. Start where T has minimum m. -/
def layer (p m : Nat) (T : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => min (p*layer p m T j) (T (j+1)-(m-1))

theorem layer_bounds {p m : Nat} (hp : 1<p) (hm : 0<m) (T : Nat → Nat)
    (bound : ∀j,m≤T j) (j : Nat) : 0<layer p m T j ∧ layer p m T j+(m-1)≤T j := by
  induction j with
  | zero => have h := bound 0;change 0<1 ∧ 1+(m-1)≤_;omega
  | succ j ih =>
    have pos := Nat.mul_pos (by omega : 0<p) ih.1
    have h := bound (j+1)
    rw [layer]
    constructor
    · exact Nat.lt_min.mpr ⟨pos,by omega⟩
    · have l := Nat.min_le_right (p*layer p m T j) (T (j+1)-(m-1));omega

theorem layer_difference {p m : Nat} (hp : 1<p) (hm : 0<m) (T : Nat → Nat)
    (bound : ∀j,m≤T j) (j : Nat) :
    p*layer p m T j-layer p m T (j+1)≤p*T j-T (j+1) := by
  obtain ⟨_,h⟩ := layer_bounds hp hm T bound j
  have lower := Nat.mul_le_mul_left p h
  rw [Nat.mul_add] at lower
  have term := Nat.mul_le_mul_right (m-1) (show 1≤p by omega)
  rw [Nat.one_mul] at term
  have b := bound (j+1)
  rw [layer]
  by_cases le : p*layer p m T j≤T (j+1)-(m-1)
  · rw [Nat.min_eq_left le];omega
  · rw [Nat.min_eq_right (by omega)];omega

end MZV.SheatsExchange
