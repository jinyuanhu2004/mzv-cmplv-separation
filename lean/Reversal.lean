import Std

namespace MZV

/-- The geometric sum with \(j\) terms, in increasing powers of \(q\). -/
def geometricDigits (q : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => 1 + q * geometricDigits q j

theorem geometricDigits_mul (q j : Nat) (hq : 1 < q) :
    (q - 1) * geometricDigits q j + 1 = q ^ j := by
  induction j with
  | zero => simp [geometricDigits]
  | succ j ih =>
    have hq' : q - 1 + 1 = q := by omega
    rw [geometricDigits, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (q - 1),
      Nat.pow_succ, Nat.mul_comm (q ^ j)]
    have h := congrArg (fun t => q * t) ih
    simp only [Nat.mul_add, Nat.mul_one] at h
    omega

/-- The arithmetic bound controlling the witness, for powers of a common base.
Primality is not needed. -/
theorem reversal_base_bound (p f : Nat) (hp : 2 ≤ p) (hq : 2 < p ^ (f + 1)) :
    (p ^ (f + 1)) ^ 2 ≤ p * (p ^ (f + 1) - 1) ^ 2 := by
  let q := p ^ (f + 1)
  change q ^ 2 ≤ p * (q - 1) ^ 2
  have hq' : q = p ^ f * p := Nat.pow_succ p f
  have hpq : p ≤ q := by
    rw [hq']
    exact Nat.le_mul_of_pos_left p (Nat.pow_pos (by omega : 0 < p))
  have h : 2 < q := hq
  by_cases h3 : q = 3
  · have hp3 : p = 3 := by
      have hk : 0 < p ^ f := Nat.pow_pos (by omega : 0 < p)
      by_cases hp3 : p = 3
      · exact hp3
      · have hp2 : p = 2 := by omega
        rw [hp2, h3, Nat.mul_comm] at hq'
        omega
    simp [h3, hp3]
  · have h4 : 4 ≤ q := by omega
    have ha : q + 2 ≤ 2 * (q - 1) := by omega
    have hb : q ^ 2 ≤ (q - 1) * (q + 2) := by
      have hrew : (q - 1) * (q + 2) = q ^ 2 + (q - 2) := by
        have he : q - 1 + 1 = q := by omega
        have hsub : q - 2 + 2 = q := by omega
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have he' := congrArg (fun t => t * (q + 2)) he
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add] at he'
        rw [Nat.mul_add, Nat.mul_comm (q - 1) 2]
        omega
      omega
    calc
      q ^ 2 ≤ (q - 1) * (q + 2) := hb
      _ ≤ (q - 1) * (2 * (q - 1)) := Nat.mul_le_mul_left _ ha
      _ = 2 * (q - 1) ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_succ, Nat.pow_one]
      _ ≤ p * (q - 1) ^ 2 := Nat.mul_le_mul_right _ hp

/-- The witness lands in the open interval used in the reversal argument.
The threshold assumptions encode the minimality of \(j\): \(Q\le u q^j\)
and \(p u q^j\le qQ\). -/
theorem reversal_witness_interval (p q Q D L u j m₀ : Nat)
    (hq : 2 < q) (hp : 0 < p) (hQ : Q = q * D)
    (hL : u ≤ L) (hu : 0 < u) (hm : (q - 1) * m₀ + L = Q)
    (hthreshold : Q ≤ u * q ^ j) (hovershoot : p * (u * q ^ j) ≤ q * Q)
    (hbound : q ^ 2 ≤ p * (q - 1) ^ 2)
    (hstrict : L ≠ u ∨ u * q ^ j ≠ Q) :
    m₀ < u * geometricDigits q j ∧ u * geometricDigits q j < Q - D := by
  let n := u * geometricDigits q j
  have hn : (q - 1) * n + u = u * q ^ j := by
    change (q - 1) * (u * geometricDigits q j) + u = _
    rw [Nat.mul_left_comm]
    have h := congrArg (fun t => u * t) (geometricDigits_mul q j (by omega))
    simpa only [Nat.mul_add, Nat.mul_one] using h
  have hlo : (q - 1) * m₀ < (q - 1) * n := by omega
  have hd : Q - D = (q - 1) * D := by
    have he : q - 1 + 1 = q := by omega
    have h := congrArg (fun a => a * D) he
    simp only [Nat.add_mul, Nat.one_mul] at h
    omega
  have hhi : p * ((q - 1) * n) < p * ((q - 1) * (Q - D)) := by
    have hlt : (q - 1) * n < u * q ^ j := by omega
    calc
      p * ((q - 1) * n) < p * (u * q ^ j) := Nat.mul_lt_mul_of_pos_left hlt hp
      _ ≤ q * Q := hovershoot
      _ = q ^ 2 * D := by rw [hQ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
      _ ≤ (p * (q - 1) ^ 2) * D := Nat.mul_le_mul_right _ hbound
      _ = p * ((q - 1) * (Q - D)) := by
        rw [hd, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc, Nat.mul_assoc]
  constructor
  · exact Nat.lt_of_mul_lt_mul_left hlo
  · exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hhi)

/-- Overshoot bound from the strict inequality at the predecessor of the
first power crossing the threshold. -/
theorem reversal_threshold_overshoot (p f M a j : Nat) (hp : 2 ≤ p)
    (hprev : p ^ a * (p ^ f) ^ j < p ^ M) :
    p * (p ^ a * (p ^ f) ^ (j + 1)) ≤ p ^ f * p ^ M := by
  have hprev' : p ^ (a + f * j) < p ^ M := by
    simpa only [Nat.pow_add, Nat.pow_mul] using hprev
  have h := (Nat.pow_lt_pow_iff_pow_mul_le_pow (by omega : 1 < p)).mp hprev'
  have hm : p * (p ^ a * (p ^ f) ^ j) ≤ p ^ M := by
    simpa only [Nat.pow_add, Nat.pow_mul, Nat.mul_comm] using h
  calc
    p * (p ^ a * (p ^ f) ^ (j + 1)) =
        p ^ f * (p * (p ^ a * (p ^ f) ^ j)) := by
      simp only [Nat.pow_succ (p ^ f), Nat.mul_assoc]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hm

/-- In the normalized scale \(Q=q^{N+1}\), a non-power \(L\) produces
the strict witness interval as soon as the first crossing is fixed. -/
theorem reversal_nonpower_witness (p f N a j L m₀ : Nat)
    (hp : 2 ≤ p) (hq : 2 < p ^ (f + 1))
    (hL : p ^ a ≤ L)
    (hm : (p ^ (f + 1) - 1) * m₀ + L = (p ^ (f + 1)) ^ (N + 1))
    (hprev : p ^ a * (p ^ (f + 1)) ^ j < (p ^ (f + 1)) ^ (N + 1))
    (hnext : (p ^ (f + 1)) ^ (N + 1) ≤ p ^ a * (p ^ (f + 1)) ^ (j + 1))
    (hnonpower : ∀ k : Nat, L ≠ (p ^ (f + 1)) ^ k) :
    m₀ < p ^ a * geometricDigits (p ^ (f + 1)) (j + 1) ∧
    p ^ a * geometricDigits (p ^ (f + 1)) (j + 1) <
      (p ^ (f + 1)) ^ (N + 1) - (p ^ (f + 1)) ^ N := by
  let q := p ^ (f + 1)
  have hpp : 1 < p := by omega
  have hQ : q ^ (N + 1) = q * q ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
  have hprev' : p ^ a * q ^ j < p ^ ((f + 1) * (N + 1)) := by
    simpa only [q, Nat.pow_mul] using hprev
  have hstrict : L ≠ p ^ a ∨ p ^ a * q ^ (j + 1) ≠ q ^ (N + 1) := by
    by_cases hL' : L = p ^ a
    · right
      intro hcross
      have hexp : a + (f + 1) * (j + 1) = (f + 1) * (N + 1) := by
        have hpows : p ^ (a + (f + 1) * (j + 1)) =
            p ^ ((f + 1) * (N + 1)) := by
          simpa only [q, Nat.pow_mul, Nat.pow_add] using hcross
        exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right hpp).mp (Nat.le_of_eq hpows))
          ((Nat.pow_le_pow_iff_right hpp).mp (Nat.le_of_eq hpows.symm))
      have hmul : (f + 1) * (j + 1) ≤ (f + 1) * (N + 1) := by omega
      have hj : j + 1 ≤ N + 1 := Nat.le_of_mul_le_mul_left hmul (by omega)
      have ha : a = (f + 1) * ((N + 1) - (j + 1)) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      exact hnonpower ((N + 1) - (j + 1)) (by rw [hL', ha, Nat.pow_mul])
    · exact Or.inl hL'
  apply reversal_witness_interval p q (q ^ (N + 1)) (q ^ N) L (p ^ a)
    (j + 1) m₀ hq (by omega) hQ hL (Nat.pow_pos (by omega)) hm hnext
  · simpa only [q, Nat.pow_mul] using reversal_threshold_overshoot p (f + 1)
      ((f + 1) * (N + 1)) a j hp hprev'
  · exact reversal_base_bound p f hp hq
  · exact hstrict

private theorem threshold_crossing {q u Q : Nat} (hstart : u < Q) (bound : Nat)
    (hbound : Q ≤ u * q ^ bound) :
    ∃ j, u * q ^ j < Q ∧ Q ≤ u * q ^ (j + 1) := by
  induction bound with
  | zero => simp at hbound; omega
  | succ j ih =>
    by_cases h : Q ≤ u * q ^ j
    · exact ih h
    · exact ⟨j, by omega, hbound⟩

/-- Existence of the witness in the normalized scale, with its crossing
index and both strict bounds from the reversal argument. -/
theorem reversal_witness_exists (p f N a L m₀ : Nat)
    (hp : 2 ≤ p) (hq : 2 < p ^ (f + 1))
    (hL : p ^ a ≤ L) (hsmall : L < (p ^ (f + 1)) ^ (N + 1))
    (hm : (p ^ (f + 1) - 1) * m₀ + L = (p ^ (f + 1)) ^ (N + 1))
    (hnonpower : ∀ k : Nat, L ≠ (p ^ (f + 1)) ^ k) :
    ∃ j : Nat,
      p ^ a * (p ^ (f + 1)) ^ j < (p ^ (f + 1)) ^ (N + 1) ∧
      (p ^ (f + 1)) ^ (N + 1) ≤ p ^ a * (p ^ (f + 1)) ^ (j + 1) ∧
      m₀ < p ^ a * geometricDigits (p ^ (f + 1)) (j + 1) ∧
      p ^ a * geometricDigits (p ^ (f + 1)) (j + 1) <
        (p ^ (f + 1)) ^ (N + 1) - (p ^ (f + 1)) ^ N := by
  have hstart : p ^ a < (p ^ (f + 1)) ^ (N + 1) := Nat.lt_of_le_of_lt hL hsmall
  have hend : (p ^ (f + 1)) ^ (N + 1) ≤ p ^ a * (p ^ (f + 1)) ^ (N + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  obtain ⟨j, hprev, hnext⟩ := threshold_crossing hstart (N + 1) hend
  exact ⟨j, hprev, hnext, reversal_nonpower_witness p f N a j L m₀ hp hq hL hm
    hprev hnext hnonpower⟩

/-- Evaluate a little-endian list of multiplicities without restricting them
to digits. The list sum is the number of contributing powers of \(q\). -/
def digitValue (q : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + q * digitValue q cs

private def increaseUnits (t : Nat) : List Nat → List Nat
  | [] => [t]
  | c :: cs => (t + c) :: cs

private theorem digitValue_increaseUnits (q t : Nat) (cs : List Nat) :
    digitValue q (increaseUnits t cs) = t + digitValue q cs := by
  cases cs <;> simp [increaseUnits, digitValue, Nat.add_assoc]

private theorem sum_increaseUnits (t : Nat) (cs : List Nat) :
    (increaseUnits t cs).sum = t + cs.sum := by
  cases cs <;> simp [increaseUnits, Nat.add_assoc]

private theorem zero_sum_shape (cs : List Nat) (h : cs.sum = 0) :
    ∃ k, cs = List.replicate k 0 := by
  induction cs with
  | nil => exact ⟨0, rfl⟩
  | cons c cs ih =>
    change c + cs.sum = 0 at h
    obtain ⟨k, hk⟩ := ih (by omega)
    have hc : c = 0 := by omega
    exact ⟨k + 1, by simp [hc, hk, List.replicate_succ]⟩

/-- A string of \(j\) ones requires at least \(j\) summands that are powers of
\(q\). Equality forces one summand at each of the first \(j\) positions,
and no summands at higher positions. -/
theorem geometricDigits_no_carry (q j : Nat) (hq : 1 < q) (cs : List Nat)
    (hvalue : digitValue q cs = geometricDigits q j) :
    j ≤ cs.sum ∧
      (cs.sum = j → ∃ k, cs = List.replicate j 1 ++ List.replicate k 0) := by
  induction j generalizing cs with
  | zero =>
    exact ⟨Nat.zero_le _, fun hs => by simpa using zero_sum_shape cs hs⟩
  | succ j ih =>
    cases cs with
    | nil =>
      simp [geometricDigits, digitValue] at hvalue
      omega
    | cons c cs =>
      change c + q * digitValue q cs = 1 + q * geometricDigits q j at hvalue
      have hmod : c % q = 1 := by
        have h := congrArg (fun n : Nat => n % q) hvalue
        simpa [Nat.mod_eq_of_lt hq] using h
      have hdiv : c / q + digitValue q cs = geometricDigits q j := by
        have h := congrArg (fun n : Nat => n / q) hvalue
        simpa [Nat.add_mul_div_left, (by omega : 0 < q), Nat.div_eq_of_lt hq] using h
      obtain ⟨hcount, _⟩ := ih (increaseUnits (c / q) cs)
        (by simpa [digitValue_increaseUnits] using hdiv)
      rw [sum_increaseUnits] at hcount
      have hc := Nat.mod_add_div c q
      rw [hmod] at hc
      have hcarry : 2 * (c / q) ≤ q * (c / q) :=
        Nat.mul_le_mul_right _ (by omega)
      change j + 1 ≤ c + cs.sum ∧
        (c + cs.sum = j + 1 → ∃ k,
          c :: cs = List.replicate (j + 1) 1 ++ List.replicate k 0)
      refine ⟨by omega, ?_⟩
      intro hcountExact
      have ht : c / q = 0 := by omega
      have hcOne : c = 1 := by simp [ht] at hc; exact hc.symm
      obtain ⟨_, ihExact⟩ := ih cs (by simpa [ht] using hdiv)
      obtain ⟨k, hk⟩ := ihExact (by omega)
      exact ⟨k, by simp [hcOne, hk, List.replicate_succ]⟩

end MZV

