import BlockMinimum

namespace MZV.BlockGrowth
open Packets GeneralGrowth

private theorem raw_replicate (q n i : Nat) : raw q (List.replicate n i)=q^i*n := by
  induction n with
  | zero => rfl
  | succ n ih => change q^i+raw q (List.replicate n i)=q^i*(n+1);rw [ih,Nat.mul_succ,Nat.add_comm]

theorem row_value (q u h d : Nat) : raw q (credits q u h d) =
    if d<h then q^d*(q-1) else q^d*(q-1-u)+q^(d+1)*u := by
  by_cases lt : d<h <;> simp [credits,lt,raw_join,raw_replicate]

theorem row_parts {q u : Nat} (hq : 1<q) (hu : u<q) (h d : Nat) :
    0<raw q (credits q u h d) ∧ q-1 ∣ raw q (credits q u h d) := by
  rw [row_value]
  have pd : 0<q^d := Nat.pow_pos (by omega)
  split
  · exact ⟨Nat.mul_pos pd (by omega),Nat.dvd_mul_left _ _⟩
  · have e : q-1-u + q*u=(q-1)*(1+u) := by
      have b : q*u=(q-1)*u+u := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
      rw [Nat.mul_add,Nat.mul_one,b]; omega
    have eq : q^d*(q-1-u)+q^(d+1)*u=q^d*((q-1)*(1+u)) := by
      rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add,e]
    rw [eq]
    exact ⟨Nat.mul_pos pd (Nat.mul_pos (by omega) (by omega)),
      Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _⟩

private theorem digits_of_chunk {p f c : Nat} (hp : 1<p) (hf : 0<f) (hc : c<p^f) (d i : Nat) :
    digit p ((p^f)^d*c) i=if i/f=d then digit p c (i%f) else 0 := by
  rw [←Nat.pow_mul,digit_single hp]
  have de := Nat.mod_add_div i f
  have rlt := Nat.mod_lt i hf
  by_cases eq : i/f=d
  · have prod : f*(i/f)=f*d := by rw [eq]
    rw [if_pos eq,if_neg (by omega),show i-f*d=i%f by omega]
  · rw [if_neg eq]
    by_cases lt : i<f*d
    · rw [if_pos lt]
    · rw [if_neg lt]
      have gt : d<i/f := by
        apply Nat.lt_of_not_ge
        intro le
        have le' := Nat.mul_le_mul_left f (show i/f+1≤d by omega)
        rw [Nat.mul_succ] at le'
        omega
      have lower := Nat.mul_le_mul_left f (show d+1≤i/f by omega)
      rw [Nat.mul_succ] at lower
      have small : c<p^(i-f*d) := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
      simp [digit,Nat.div_eq_of_lt small]

private theorem digits_of_next {p f a b : Nat} (hp : 1<p) (hf : 0<f) (ha : a<p^f) (hb : b<p^f)
    (d i : Nat) : digit p ((p^f)^d*a+(p^f)^(d+1)*b) i=
      (if i/f=d then digit p a (i%f) else 0)+(if i/f=d+1 then digit p b (i%f) else 0) := by
  have positive : 0<(p^f)^d := Nat.pow_pos (Nat.pow_pos (by omega))
  have small : (p^f)^d*a<p^(f*(d+1)) := by rw [Nat.pow_mul,Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_left ha positive
  have hs := digit_chunk hp ((p^f)^d*a) b small i
  rw [Nat.pow_mul] at hs
  rw [hs]
  have hd := digits_of_chunk hp hf hb (d+1) i
  rw [←Nat.pow_mul,digit_single hp] at hd
  split <;> rename_i cond
  · rw [if_pos cond] at hd
    rw [←hd,Nat.add_zero,digits_of_chunk hp hf ha]
  · have ne : i/f≠d := by
      intro eq
      have e := Nat.mod_add_div i f
      have r := Nat.mod_lt i hf
      rw [eq] at e
      rw [Nat.mul_succ] at cond
      omega
    rw [if_neg cond] at hd
    rw [if_neg ne,Nat.zero_add]
    exact hd

private theorem plan_load {p f u : Nat} (hp : 1<p) (hf : 0<f) (hu : u<p^f) (h d i : Nat) :
    digitLoad p i (plan (p^f) u h d) =
    if i/f<d then (if i/f=h then p-1-digit p u (i%f) else p-1)
    else if d=i/f ∧ h<d then digit p u (i%f) else 0 := by
  have qpos : 0<p^f := Nat.pow_pos (by omega)
  have rlt := Nat.mod_lt i hf
  have du : digit p u (i%f)<p := Nat.mod_lt _ (by omega)
  have maxDigit : digit p (p^f-1) (i%f)=p-1 := by
    simpa [digit] using complement_digit hp f (u:=0) qpos (i%f) rlt
  have cm := complement_digit hp f hu (i%f) rlt
  induction d with
  | zero => simp [plan,digitLoad]
  | succ d ih =>
    rw [plan,digitLoad,ih,row_value]
    by_cases lt : d<h
    all_goals first | rw [if_pos lt,digits_of_chunk hp hf (by omega),maxDigit] | rw [if_neg lt,digits_of_next hp hf (by omega) hu,cm]
    all_goals by_cases b1 : i/f<d <;> by_cases b2 : i/f=d <;> by_cases b3 : i/f=d+1 <;>
      by_cases b4 : i/f=h <;> by_cases b5 : h<d <;>
      simp (disch := omega) only [if_pos,if_neg] <;> omega

theorem plan_good {p f u : Nat} (hp : 1<p) (hf : 0<f) (hu : u<p^f) (h d : Nat) :
    admissible p (p^f) (1+(p^f)^h*u) (plan (p^f) u h d) := by
  have hq : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  apply (admissible_iff_budget hp _ _ (by omega) _).mpr
  constructor
  · intro k hk
    induction d with
    | zero => simp [plan] at hk
    | succ d ih =>
      rcases (List.mem_cons.mp hk) with eq|mem
      · exact eq ▸ row_parts hq hu h d
      · exact ih mem
  · intro i
    rw [show 1+(p^f)^h*u-1=(p^f)^h*u by omega,digits_of_chunk hp hf hu,plan_load hp hf hu]
    have bound : digit p u (i%f)<p := Nat.mod_lt _ (by omega)
    by_cases a : i/f=h <;> by_cases b : i/f<d <;> by_cases c : d=i/f ∧ h<d <;>
      simp (disch := omega) only [if_pos,if_neg] <;> omega

end MZV.BlockGrowth
