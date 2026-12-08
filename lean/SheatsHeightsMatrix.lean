import SheatsFreeExchange

/-! The suffix height matrix in the orientation of Sheats §6. Its r-th
coordinate sends residue r to the units place. Consecutive coordinates
satisfy p H(r+1) = H(r) + c(r). -/
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

def idx (f s i : Nat) := (i+s)%f
def countClass (f s : Nat) (xs : List Nat) (r : Nat) := (xs.map (idx f s)).count r
def mass (p f s : Nat) (xs : List Nat) (r : Nat) := V p f s xs (f-r)
def height (p f s : Nat) (xs : List Nat) (r : Nat) := mass p f s xs r/(p^f-1)

theorem mass_zero (p f s : Nat) (xs : List Nat) : mass p f s xs 0=total (weight p f s) xs := by
  change V p f s xs (f-0)=_;rw [Nat.sub_zero];simpa [V] using periodic p f s 0 xs

theorem mass_end (p f s : Nat) (xs : List Nat) : mass p f s xs f=mass p f s xs 0 := by
  rw [mass_zero];simp [mass,V]

theorem class_step {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (xs : List Nat) (r : Nat) (lt : r<f) :
    p*mass p f s xs (r+1)=mass p f s xs r+(p^f-1)*countClass f s xs r := by
  have eq (as : List Nat) : (as.map (key f s)).count (f-(r+1))=countClass f s as r := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      have lr := Nat.mod_lt (a+s) hf
      have k : key f s a=f-(r+1) ↔ idx f s a=r := by dsimp only [key,idx];omega
      change (List.map (key f s) (a::as)).count _=(List.map (idx f s) (a::as)).count _
      simp only [List.map_cons,List.count_cons,beq_iff_eq,k]
      change _+_ = countClass f s as r+_
      rw [ih]
  have step := V_step hp hf s (f-(r+1)) (by omega) xs
  rwa [show f-(r+1)+1=f-r by omega,eq] at step

theorem recover_mass {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (xs : List Nat)
    (div : p^f-1∣raw p xs) (r : Nat) : (p^f-1)*height p f s xs r=mass p f s xs r :=
  Nat.mul_div_cancel' (V_div hp hf s _ div)

theorem heights_step {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (xs : List Nat)
    (div : p^f-1∣raw p xs) (r : Nat) (lt : r<f) :
    p*height p f s xs (r+1)=height p f s xs r+countClass f s xs r := by
  have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  apply Nat.eq_of_mul_eq_mul_left (show 0<p^f-1 by omega)
  rw [Nat.mul_add,←Nat.mul_assoc (p^f-1) p,Nat.mul_comm (p^f-1) p,Nat.mul_assoc,
    recover_mass hp hf s xs div,recover_mass hp hf s xs div]
  exact class_step hp hf s xs r lt

theorem class_add (f s : Nat) (xs ys : List Nat) (r : Nat) :
    countClass f s (xs++ys) r=countClass f s xs r+countClass f s ys r := by
  simp [countClass,List.count_append]

theorem height_add {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (xs ys : List Nat)
    (dx : p^f-1∣raw p xs) (dy : p^f-1∣raw p ys) (r : Nat) :
    height p f s (xs++ys) r=height p f s xs r+height p f s ys r := by
  have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  apply Nat.eq_of_mul_eq_mul_left (show 0<p^f-1 by omega)
  have div : p^f-1∣raw p (xs++ys) := by rw [raw_join];exact Nat.dvd_add dx dy
  rw [Nat.mul_add,recover_mass hp hf _ _ dx,recover_mass hp hf _ _ dy,recover_mass hp hf _ _ div]
  exact total_append ..

theorem height_positive {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (xs : List Nat)
    (v : packet p (p^f) xs) (r : Nat) : 0<height p f s xs r := by
  have e := recover_mass hp hf s xs v.2 r
  have ne : 0<mass p f s xs r := total_pos hp _ v.1
  cases z : height p f s xs r with
  | zero => rw [z,Nat.mul_zero] at e;omega
  | succ k => omega

def layerCoins (rows : List (List Nat)) (j : Nat) := (rows.take j).flatten

theorem layer_div {p f : Nat} (rows : List (List Nat)) (v : ∀r∈rows,packet p (p^f) r)
    (j : Nat) : p^f-1∣raw p (layerCoins rows j) :=
  spent_div _ (fun r hr => v r ((List.take_sublist _ _).subset hr))

theorem layer_succ (rows : List (List Nat)) (j : Nat) (hj : j<rows.length) :
    layerCoins rows (j+1)=layerCoins rows j++rows[j] := by
  unfold layerCoins
  rw [List.take_succ_eq_append_getElem hj,List.flatten_append]
  simp

theorem height_growth {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (rows : List (List Nat))
    (v : ∀r∈rows,packet p (p^f) r) (r j : Nat) (lt : j<rows.length) :
    height p f s (layerCoins rows j) r < height p f s (layerCoins rows (j+1)) r := by
  have good := v rows[j] (List.getElem_mem ..)
  rw [layer_succ rows j lt,height_add hp hf s _ _ (layer_div rows v j) good.2]
  have pos := height_positive hp hf s _ good r;omega

theorem height_at_zero {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat) (rows : List (List Nat))
    (v : ∀r∈rows,packet p (p^f) r) (unit : ∀r∈rows,total (weight p f s) r=p^f-1)
    (j : Nat) (le : j≤rows.length) : height p f s (layerCoins rows j) 0=j := by
  induction j with
  | zero => simp [height,mass,V,layerCoins,total]
  | succ j ih =>
    have hj : j<rows.length := by omega
    have good := v rows[j] (List.getElem_mem ..)
    rw [layer_succ rows j hj,height_add hp hf s _ _ (layer_div rows v j) good.2,ih (by omega)]
    have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
    have h : height p f s rows[j] 0=1 := by
      rw [height,mass_zero,unit _ (List.getElem_mem ..),Nat.div_self (by omega)]
    rw [h]

end MZV.SheatsExchange
