import PrimeGrowth

/-! Regrouping consecutive base-p digits into base-p^f blocks. -/
namespace MZV.BlockGrowth
open Packets GeneralGrowth

def assemble (p : Nat) (g : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => g j + p * assemble p g (j+1) w

private theorem assemble_digit (p n j w : Nat) :
    assemble p (digit p n) j w = n / p^j % p^w := by
  induction w generalizing j with
  | zero => exact (Nat.mod_one _).symm
  | succ w ih =>
    rw [assemble,ih,@Nat.pow_succ' p w,Nat.mod_mul,Nat.div_div_eq_div_mul,←Nat.pow_succ]
    rfl

private theorem assemble_map_add (p : Nat) (a b : Nat → Nat) (j w : Nat) :
    assemble p (fun i => a i+b i) j w=assemble p a j w + assemble p b j w := by
  induction w generalizing j with
  | zero => rfl
  | succ w ih => simp only [assemble,ih,Nat.mul_add]; omega

private theorem assemble_small {p : Nat} (_hp : 1<p) (g : Nat → Nat) (h : ∀ i,g i<p) (j w : Nat) :
    assemble p g j w<p^w := by
  induction w generalizing j with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
    have t := ih (j+1)
    have e := Nat.mul_le_mul_left p (show assemble p g (j+1) w + 1 ≤ p^w by omega)
    have u := h j
    rw [Nat.mul_add,Nat.mul_one] at e
    rw [assemble,Nat.pow_succ']; omega

theorem block_digit (p f n j : Nat) : assemble p (digit p n) (f*j) f=digit (p^f) n j := by
  rw [assemble_digit,digit,Nat.pow_mul]

theorem block_load (p f j : Nat) (ks : List Nat) :
    assemble p (fun i => digitLoad p i ks) (f*j) f=digitLoad (p^f) j ks := by
  induction ks with
  | nil =>
    have zz (a b : Nat) : assemble p (fun _ => 0) a b=0 := by
      induction b generalizing a with
      | zero => rfl
      | succ b ih => simp [assemble,ih]
    exact zz _ _
  | cons k ks ih =>
    change assemble p (fun i => digit p k i + digitLoad p i ks) _ _ = _
    rw [assemble_map_add,block_digit,ih,digitLoad]

theorem relaxed {p f s : Nat} (hp : 1<p) (hf : 0<f) (hs : 0<s) (ks : List Nat)
    (good : admissible p (p^f) s ks) : admissible (p^f) (p^f) s ks := by
  have hq : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  obtain ⟨parts,cap⟩ := (admissible_iff_budget hp _ _ hs ks).mp good
  refine (admissible_iff_budget hq _ _ hs ks).mpr ⟨parts,?_⟩
  intro i
  have h := assemble_small hp _ cap (f*i) f
  rwa [assemble_map_add,block_digit,block_load] at h

theorem digit_chunk {p j : Nat} (hp : 1<p) (a b : Nat) (small : a<p^j) (i : Nat) :
    digit p (a+p^j*b) i = if i<j then digit p a i else digit p b (i-j) := by
  have pos : 0<p^j := Nat.pow_pos (by omega)
  by_cases hi : i<j
  · rw [if_pos hi]
    let k := j-(i+1)
    have e : j=i+(k+1) := by dsimp [k]; omega
    have pw : p^j=p^i*(p*p^k) := by conv => lhs; rw [e,Nat.pow_add,@Nat.pow_succ' p k]
    simp only [digit,pw,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0<p)),
      Nat.add_mul_mod_self_left]
  · rw [if_neg hi]
    have pw : p^i=p^j*p^(i-j) := by rw [←Nat.pow_add,show j+(i-j)=i by omega]
    simp only [digit,pw,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add]

theorem digit_single {p j : Nat} (hp : 1<p) (b i : Nat) :
    digit p (p^j*b) i=if i<j then 0 else digit p b (i-j) := by
  simpa [digit] using digit_chunk hp 0 b (Nat.pow_pos (by omega : 0<p)) i

end MZV.BlockGrowth
