import Std

namespace MZV.Terminal

/-- Digitwise inequality in base `p`, used in the singleton cutoff order. -/
def Subdigits (p u n : Nat) : Prop :=
  ∀ i : Nat, u / p ^ i % p ≤ n / p ^ i % p

theorem splitDigits {p u n : Nat} :
    Subdigits p u n ↔ u % p ≤ n % p ∧ Subdigits p (u / p) (n / p) := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by
      simpa [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using h (i+1)⟩
  · rintro ⟨h, hs⟩ i
    cases i with
    | zero => simpa using h
    | succ i => simpa [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using hs i

private theorem step_low {p x : Nat} (hp : 0 < p) (h : x % p + 1 < p) :
    (x+1) % p = x % p + 1 ∧ (x+1) / p = x / p := by
  have e : x + 1 = p * (x / p) + (x % p + 1) := by
    have := Nat.mod_add_div x p
    omega
  simp [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div hp, Nat.div_eq_of_lt h]

private theorem step_high {p x : Nat} (hp : 0 < p) (h : x % p + 1 = p) :
    (x+1) % p = 0 ∧ (x+1) / p = x / p + 1 := by
  have e : x + 1 = p * (x / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div x p
    omega
  simp [e, Nat.mul_div_cancel_left _ hp]

private theorem zero_subdigits (p n : Nat) : Subdigits p 0 n := by
  intro i
  simp

private theorem subdigits_zero {p u : Nat} (hp : 1 < p) (h : Subdigits p u 0) : u = 0 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hz : u = 0
    · exact hz
    obtain ⟨a,b⟩ := splitDigits.mp h
    simp at a b
    have := ih (u / p) (Nat.div_lt_self (by omega) hp) b
    have := Nat.mod_add_div u p
    simp_all

/-- When incrementing a subdigit selection, at least one of the old and new
upper words contains it. This is the carry step in the terminal-interval proof. -/
theorem increment_subdigits {p : Nat} (hp : 1 < p) (n u : Nat) (h : Subdigits p u n) :
    Subdigits p (u+1) n ∨ Subdigits p (u+1) (n+1) := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      have hu := subdigits_zero hp h
      subst u
      exact Or.inr (fun _ => Nat.le_refl _)
    obtain ⟨a,b⟩ := splitDigits.mp h
    have hn := Nat.mod_lt n (by omega : 0 < p)
    by_cases hlt : u % p < n % p
    · obtain ⟨hu,hu'⟩ := step_low (x:=u) (by omega : 0 < p) (by omega)
      exact Or.inl (splitDigits.mpr ⟨by omega, by simpa [hu'] using b⟩)
    by_cases hn' : n % p + 1 < p
    · obtain ⟨hu,hu'⟩ := step_low (x:=u) (p:=p) (by omega) (by omega)
      obtain ⟨hv,hv'⟩ := step_low (by omega : 0 < p) hn'
      exact Or.inr (splitDigits.mpr ⟨by omega, by simpa [hu',hv'] using b⟩)
    obtain ⟨hu,hu'⟩ := step_high (x:=u) (p:=p) (by omega) (by omega)
    obtain ⟨hv,hv'⟩ := step_high (x:=n) (p:=p) (by omega) (by omega)
    rcases ih (n / p) (Nat.div_lt_self (by omega) hp) (u / p) b with hb | hb
    · exact Or.inl (splitDigits.mpr ⟨by omega, by simpa [hu'] using hb⟩)
    · exact Or.inr (splitDigits.mpr ⟨by omega, by simpa [hu',hv'] using hb⟩)

private theorem plus_one_cancel {p n u : Nat} (hp : 1 < p) (h : Subdigits p (u+1) (n+1)) :
    Subdigits p (u+1) n ∨ Subdigits p u n := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    obtain ⟨a,b⟩ := splitDigits.mp h
    have hr := Nat.mod_lt n (by omega : 0 < p)
    have hs := Nat.mod_lt u (by omega : 0 < p)
    by_cases hn : n % p + 1 < p
    · obtain ⟨hnl,hnh⟩ := step_low (by omega : 0 < p) hn
      rw [hnl] at a
      rw [hnh] at b
      by_cases ha : (u+1) % p ≤ n % p
      · exact Or.inl (splitDigits.mpr ⟨ha,b⟩)
      by_cases hu : u % p + 1 < p
      · obtain ⟨hul,huh⟩ := step_low (by omega : 0 < p) hu
        rw [huh] at b
        exact Or.inr (splitDigits.mpr ⟨by omega,b⟩)
      · obtain ⟨hul,_⟩ := step_high (x:=u) (p:=p) (by omega) (by omega)
        omega
    obtain ⟨hnl,hnh⟩ := step_high (x:=n) (p:=p) (by omega) (by omega)
    have hu : u % p + 1 = p := by
      apply Classical.byContradiction
      intro hf
      obtain ⟨hul,_⟩ := step_low (x:=u) (p:=p) (by omega) (by omega)
      omega
    obtain ⟨hul,huh⟩ := step_high (by omega : 0 < p) hu
    rw [huh,hnh] at b
    have hnpos : 0 < n := by
      apply Classical.byContradiction
      intro hc
      have : n = 0 := by omega
      simp_all
    rcases ih (n / p) (Nat.div_lt_self hnpos hp) b with hb | hb
    · exact Or.inl (splitDigits.mpr ⟨by omega, by simpa [huh] using hb⟩)
    · exact Or.inr (splitDigits.mpr ⟨by omega,hb⟩)


/-- A subdigit selection cannot be a positive shifted copy of itself. -/
theorem shifted {p q : Nat} (hp : 1 < p) (hq : p ∣ q) (u : Nat)
    (h : Subdigits p u (q*u)) : u = 0 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hz : u = 0
    · exact hz
    obtain ⟨lo,hi⟩ := splitDigits.mp h
    have z : (q*u) % p = 0 := by
      obtain ⟨k,hk⟩ := hq
      rw [hk, Nat.mul_assoc]
      simp
    have hmod : u % p = 0 := by omega
    have decomp : p * (u / p) = u := by
      simpa [hmod] using Nat.mod_add_div u p
    have hdiv : (q*u)/p = q*(u/p) := by
      calc
        _ = (q * (p*(u/p))) / p := by rw [decomp]
        _ = (p*(q*(u/p))) / p := by rw [Nat.mul_left_comm q p]
        _ = _ := Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv] at hi
    have := ih (u / p) (Nat.div_lt_self (by omega) hp) hi
    simp_all

/-- Finite test for the base-p digit selection. -/
def digitTest (p u n : Nat) : Bool :=
  (List.range (u+1)).all (fun i => decide (u / p ^ i % p ≤ n / p ^ i % p))

private theorem powAhead {p : Nat} (hp : 1 < p) (i : Nat) : i < p^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hm := Nat.mul_le_mul_left (p^i) (show 2 ≤ p by omega)
    rw [Nat.pow_succ]
    omega

private theorem digitTest_correct {p u n : Nat} (hp : 1 < p) :
    digitTest p u n = true ↔ Subdigits p u n := by
  simp only [digitTest, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i
    by_cases hi : i < u+1
    · exact h i hi
    have hg := powAhead hp i
    simp [Nat.div_eq_of_lt (by omega : u < p^i)]
  · intro h i _
    exact h i

/-- Largest `u ≤ cap` whose digits occur in `n` (bounded search). -/
def greatestSelection (p n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if digitTest p (k+1) n then k+1 else greatestSelection p n k

private theorem selection_le (p n k : Nat) : greatestSelection p n k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => simp only [greatestSelection]; split <;> omega

private theorem selection_fits {p : Nat} (hp : 1 < p) (n k : Nat) :
    Subdigits p (greatestSelection p n k) n := by
  induction k with
  | zero => exact zero_subdigits _ _
  | succ k ih =>
    simp only [greatestSelection]
    split
    · rename_i h
      exact (digitTest_correct hp).1 h
    · exact ih

private theorem selection_max {p n u k : Nat} (hp : 1 < p) (hu : u ≤ k)
    (h : Subdigits p u n) : u ≤ greatestSelection p n k := by
  induction k with
  | zero => simpa [greatestSelection] using hu
  | succ k ih =>
    simp only [greatestSelection]
    split
    · omega
    · rename_i hno
      by_cases he : u=k+1
      · subst u
        exact False.elim (hno ((digitTest_correct hp).2 h))
      · exact ih (by omega)

/-- The manuscript's Lucas maximum B(C). -/
def lucasMaximum (p q C : Nat) := greatestSelection p C (C/q)

/-- The terminal order at index (q−1)C. -/
def terminalOrder (p q C : Nat) := q*(C - lucasMaximum p q C)

theorem max_le (p q C : Nat) : lucasMaximum p q C ≤ C/q :=
  selection_le _ _ _
theorem max_fits {p : Nat} (hp : 1 < p) (q C : Nat) :
    Subdigits p (lucasMaximum p q C) C := selection_fits hp _ _
theorem le_max {p q C u : Nat} (hp : 1 < p) (hq : 0 < q)
    (h : q*u ≤ C) (hd : Subdigits p u C) : u ≤ lucasMaximum p q C :=
  selection_max hp ((Nat.le_div_iff_mul_le hq).2 (by simpa [Nat.mul_comm] using h)) hd

private theorem qmax_lt {p q C : Nat} (hp : 1 < p) (hq : 0 < q) (hshift : p ∣ q)
    (hc : 0 < C) : q*lucasMaximum p q C < C := by
  have h := (Nat.le_div_iff_mul_le hq).1 (max_le p q C)
  rw [Nat.mul_comm] at h
  apply Nat.lt_of_le_of_ne h
  intro he
  have hd := max_fits hp q C
  generalize hj : lucasMaximum p q C = u at hd he
  rw [←he] at hd
  have := shifted hp hshift u hd
  simp_all

theorem terminalOrder_mono {p q : Nat} (hp : 1 < p) (hq : 0 < q) (hshift : p ∣ q)
    {C D : Nat} (h : C ≤ D) : terminalOrder p q C ≤ terminalOrder p q D := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n h ih =>
    apply Nat.le_trans ih
    apply Nat.mul_le_mul_left
    have hqn := qmax_lt (C:=n+1) hp hq hshift (by omega)
    have hm : lucasMaximum p q (n+1) ≤ lucasMaximum p q n + 1 := by
      generalize hu : lucasMaximum p q (n+1) = u at *
      have hd := max_fits hp q (n+1)
      rw [hu] at hd
      cases u with
      | zero => omega
      | succ u =>
        rcases plus_one_cancel hp hd with he | he
        · have := le_max hp hq (by omega : q*(u+1) ≤ n) he
          omega
        · have hl : q*u ≤ n := by rw [Nat.mul_succ] at hqn; omega
          have := le_max hp hq hl he
          omega
    simp only [Nat.succ_eq_add_one] at *
    omega

private theorem jump {p q C : Nat} (hp : 1 < p) (hq : 0 < q)
    (h : terminalOrder p q C < terminalOrder p q (C+1)) :
    terminalOrder p q C ≤ (q-1)*(C+1) := by
  have hf : lucasMaximum p q C = C/q := by
    apply Nat.le_antisymm (max_le _ _ _)
    apply Classical.byContradiction
    intro hn
    have hl : lucasMaximum p q C + 1 ≤ C/q := by omega
    have hmul := (Nat.le_div_iff_mul_le hq).1 hl
    rw [Nat.mul_comm] at hmul
    rcases increment_subdigits hp C _ (max_fits hp q C) with h1 | h2
    · have := le_max hp hq hmul h1
      omega
    · have h' : lucasMaximum p q C + 1 ≤ lucasMaximum p q (C+1) := le_max hp hq (Nat.le_step hmul) h2
      have hh := Nat.mul_le_mul_left q (show C+1-lucasMaximum p q (C+1) ≤ C-lucasMaximum p q C by omega)
      exact Nat.not_lt_of_ge hh h
  unfold terminalOrder
  rw [hf,Nat.mul_sub,Nat.sub_mul,Nat.one_mul,Nat.mul_succ]
  have hdiv := Nat.mod_add_div C q
  have hmod := Nat.mod_lt C hq
  omega

/-- Lemma on terminal intervals: two distinct values of the singleton order
are separated by the larger terminal entry. In particular this holds for
q=p^f, f>0, in any characteristic p. -/
theorem terminalOrder_interval {p q : Nat} (hp : 1 < p) (hq : 0 < q) (hshift : p ∣ q)
    {C D : Nat} (h : terminalOrder p q C < terminalOrder p q D) :
    terminalOrder p q C ≤ (q-1)*D := by
  induction D with
  | zero => simp [terminalOrder,lucasMaximum,greatestSelection] at h
  | succ d ih =>
    by_cases h' : terminalOrder p q C < terminalOrder p q d
    · exact Nat.le_trans (ih h') (Nat.mul_le_mul_left _ (by omega))
    · have hlt : C < d+1 := by
        apply Classical.byContradiction
        intro hn
        have hh := terminalOrder_mono hp hq hshift (show d+1 ≤ C by omega)
        omega
      have hh := terminalOrder_mono hp hq hshift (show C ≤ d by omega)
      exact Nat.le_trans hh (jump hp hq (by omega))

/-- Positive terminal entries always precede their singleton order. -/
theorem entry_lt_terminalOrder {p q C : Nat} (hp : 1 < p) (hq : 0 < q)
    (hshift : p ∣ q) (hc : 0 < C) : (q-1)*C < terminalOrder p q C := by
  have hh := qmax_lt hp hq hshift hc
  unfold terminalOrder
  rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul]
  have hml := Nat.mul_le_mul_right C (show 1 ≤ q by omega)
  rw [Nat.one_mul] at hml
  omega

/-- Equal vanishing patterns through weight minus one force equal terminal
orders for two nonsingleton words whose terminal entries lie below the weight. -/
theorem terminalOrder_eq_of_jets {p q C D w : Nat} (hp : 1 < p) (hq : 0 < q)
    (hshift : p ∣ q) (hc : (q-1)*C < w) (hd : (q-1)*D < w)
    {α : Type u} {F G : Nat → α} {z : α}
    (f0 : ∀ i, i < terminalOrder p q C → F i = z)
    (f1 : F (terminalOrder p q C) ≠ z)
    (g0 : ∀ i, i < terminalOrder p q D → G i = z)
    (g1 : G (terminalOrder p q D) ≠ z)
    (jets : ∀ i, i < w → (F i = z ↔ G i = z)) :
    terminalOrder p q C = terminalOrder p q D := by
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro hn
    have hlt : terminalOrder p q D < terminalOrder p q C := by omega
    have hb := terminalOrder_interval hp hq hshift hlt
    exact g1 ((jets _ (by omega)).mp (f0 _ hlt))
  · apply Classical.byContradiction
    intro hn
    have hlt : terminalOrder p q C < terminalOrder p q D := by omega
    have hb := terminalOrder_interval hp hq hshift hlt
    exact f1 ((jets _ (by omega)).mpr (g0 _ hlt))

private theorem subdigits_power {p : Nat} (hp : 1 < p) (j u : Nat)
    (h : Subdigits p u (p^j)) : u = 0 ∨ u = p^j := by
  induction j generalizing u with
  | zero =>
    obtain ⟨lo,hi⟩ := splitDigits.mp h
    simp only [Nat.pow_zero, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp] at lo hi ⊢
    have hu := subdigits_zero hp hi
    have hh := Nat.mod_add_div u p
    rw [hu,Nat.mul_zero,Nat.add_zero] at hh
    omega
  | succ j ih =>
    obtain ⟨lo,hi⟩ := splitDigits.mp h
    have he : p^(j+1) = p*p^j := Nat.pow_succ'
    rw [he] at lo hi ⊢
    simp only [Nat.mul_mod_right, Nat.le_zero] at lo
    rw [Nat.mul_div_cancel_left _ (by omega : 0<p)] at hi
    have hh := Nat.mod_add_div u p
    rw [lo,Nat.zero_add] at hh
    rcases ih _ hi with h0 | h1
    · left
      simpa [h0] using hh.symm
    · right
      simpa [h1] using hh.symm

/-- The Lucas maximum vanishes at each p-power, so these orders are exact. -/
theorem terminalOrder_power {p q : Nat} (hp : 1 < p) (hq : 1 < q) (j : Nat) :
    terminalOrder p q (p^j) = q*p^j := by
  have hs := subdigits_power hp j _ (max_fits hp q (p^j))
  have hl := max_le p q (p^j)
  have hp' : 0 < p^j := Nat.pow_pos (by omega)
  have hdiv := Nat.div_lt_self hp' hq
  have hz : lucasMaximum p q (p^j) = 0 := by omega
  simp [terminalOrder,hz]

/-- Every subdigit of a multiple of a base power is still a multiple
of that base power. -/
theorem power_dvd_subdigits {p : Nat} (hp : 1 < p) (j u n : Nat)
    (hd : Subdigits p u (p^j*n)) : p^j ∣ u := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have he : p^(j+1)*n=p*(p^j*n) := by rw [Nat.pow_succ', Nat.mul_assoc]
    obtain ⟨lo,hi⟩ := splitDigits.mp hd
    rw [he] at lo hi
    simp only [Nat.mul_mod_right,Nat.le_zero] at lo
    rw [Nat.mul_div_cancel_left _ (by omega : 0<p)] at hi
    obtain ⟨m,hm⟩ := ih _ hi
    refine ⟨m,?_⟩
    have hh := Nat.mod_add_div u p
    rw [lo,Nat.zero_add,hm] at hh
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact hh.symm

/-- A leading block smaller than q cannot contribute to the Lucas maximum
when all lower digits are zero. -/
theorem terminalOrder_small_block {p q r : Nat} (hp : 1 < p) (hq : 0 < q)
    (j : Nat) (hr : r < q) : terminalOrder p q (r*p^j) = q*(r*p^j) := by
  let C := r*p^j
  let B := lucasMaximum p q C
  have hh : Subdigits p B (p^j*r) := by simpa [B,C,Nat.mul_comm] using max_fits hp q C
  have dvd := power_dvd_subdigits hp j B r hh
  have hj := Nat.pow_pos (by omega : 0<p) (n:=j)
  have strict : C/q < p^j := (Nat.div_lt_iff_lt_mul hq).2 (by
    simpa only [C,Nat.mul_comm (p^j) q] using Nat.mul_lt_mul_of_pos_right hr hj)
  have bound : B≤C/q := max_le p q C
  have hz : B=0 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.le_of_dvd (by omega : 0<B) dvd
    omega
  change q*(C-B)=q*C
  simp [hz]

/-- The second inequality in the manuscript's monotonicity lemma. -/
theorem terminalOrder_below_block {p q C : Nat} (hp : 1 < p) (hq : 0 < q)
    (hshift : p ∣ q) (j : Nat) (hc : C < (q-1)*p^j) :
    terminalOrder p q C ≤ (q-1)*((q-1)*p^j) := by
  apply terminalOrder_interval hp hq hshift
  rw [terminalOrder_small_block hp hq j (by omega : q-1<q)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.sub_le C _))
    (Nat.mul_lt_mul_of_pos_left hc hq)

/-- The q-scaled first orders of two p-power terminal scales, observed
through the common weight, determine the same terminal scale. -/
theorem power_scale_eq_of_jets {p q i j w : Nat} (hp : 1 < p) (hq : 1 < q)
    (hshift : p ∣ q) (hc : (q-1)*p^i < w) (hd : (q-1)*p^j < w)
    {α : Type u} {F G : Nat → α} {z : α}
    (f0 : ∀ n, n < q*p^i → F n = z) (f1 : F (q*p^i) ≠ z)
    (g0 : ∀ n, n < q*p^j → G n = z) (g1 : G (q*p^j) ≠ z)
    (jets : ∀ n, n < w → (F n = z ↔ G n = z)) : p^i=p^j := by
  have hi := terminalOrder_power hp hq i
  have hj := terminalOrder_power hp hq j
  have e := terminalOrder_eq_of_jets hp (by omega : 0<q) hshift hc hd
    (by simpa only [hi] using f0) (by simpa only [hi] using f1)
    (by simpa only [hj] using g0) (by simpa only [hj] using g1) jets
  rw [hi,hj] at e
  exact Nat.mul_left_cancel (by omega : 0<q) e

private theorem le_of_subdigits {p u n : Nat} (hp : 1 < p) (hd : Subdigits p u n) : u ≤ n := by
  induction u using Nat.strongRecOn generalizing n with
  | ind u ih =>
    by_cases hz : u=0
    · omega
    obtain ⟨lo,hi⟩ := splitDigits.mp hd
    have hh := ih (u/p) (Nat.div_lt_self (by omega) hp) hi
    have hm := Nat.mul_le_mul_left p hh
    have hu := Nat.mod_add_div u p
    have hn := Nat.mod_add_div n p
    omega

/-- A selection smaller than p^j only sees the j lowest digits. -/
private theorem below_power_subdigits {p : Nat} (hp : 1 < p) (j u D : Nat) (hu : u<p^j) :
    Subdigits p u (p^j+D) ↔ Subdigits p u D := by
  induction j generalizing u D with
  | zero =>
    simp only [Nat.pow_zero] at hu
    have hz : u=0 := by omega
    subst u
    exact ⟨fun _ => zero_subdigits _ _, fun _ => zero_subdigits _ _⟩
  | succ j ih =>
    have hp0 : 0<p := by omega
    have hu' : u/p<p^j := (Nat.div_lt_iff_lt_mul hp0).2 (by simpa only [Nat.pow_succ] using hu)
    rw [splitDigits, splitDigits (n:=D), Nat.pow_succ', Nat.mul_add_mod, Nat.mul_add_div hp0]
    exact and_congr_right (fun _ => ih _ _ hu')

/-- Order at a terminal entry e(p^j+D), as in the first chart for a
nondiagonal tail. Both inequalities in the hypothesis include the depth-one
case. -/
theorem terminalOrder_perturbation {p q D : Nat} (hp : 1 < p) (j : Nat)
    (hd : D ≤ (p^j+D)/q) (hcap : (p^j+D)/q < p^j) :
    terminalOrder p q (p^j+D) = q*p^j := by
  let B := lucasMaximum p q (p^j+D)
  have hb : B ≤ (p^j+D)/q := max_le p q _
  have less : B≤D := le_of_subdigits hp ((below_power_subdigits hp j B D (by omega)).1
    (max_fits hp q _))
  have more : D≤B := selection_max hp hd ((below_power_subdigits hp j D D (by omega)).2
    (fun _ => Nat.le_refl _))
  change q*((p^j+D)-B)=q*p^j
  rw [show B=D by omega]
  simp

end MZV.Terminal
