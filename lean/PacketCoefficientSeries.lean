import PacketSeparation
import CarlitzSeries

/-! Exact one- and two-degree coefficient identities over the coefficient
ring, prior to Lucas' theorem and the multiplicative power-moment rule. -/

namespace MZV.PacketCoefficients

open Thakur CutoffRing Carlitz
variable {K : Type u} [CutoffRing K]

private local instance : Std.Associative (fun x y : K => x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : K => x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : K => x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : K => x+y) := ⟨add_comm⟩

private theorem one_mul' (x : K) : 1*x=x := by rw [mul_comm, mul_one]
private theorem plus_sub_cancel (x y : K) : (x-y)+y=x := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]

def scalarPow (b : K) : Nat → K
  | 0 => 1
  | k+1 => b*scalarPow b k

/-- Signed negative binomial coefficient, with the integral Pascal recurrence.
C(s,k) = (−1)^k binom(s+k−1,k) for positive s. -/
def negBinom : Nat → Nat → K
  | 0,k => if k=0 then 1 else 0
  | _+1,0 => 1
  | s+1,k+1 => negBinom s (k+1) - negBinom (s+1) k
termination_by s k => (s,k)

theorem binom_zero (s : Nat) : negBinom (K := K) s 0 = 1 := by
  cases s <;> simp [negBinom]

theorem pascal (s k : Nat) :
    negBinom (K := K) (s+1) (k+1) + negBinom (s+1) k = negBinom s (k+1) := by
  rw [negBinom, plus_sub_cancel]

/-- Sum of f(k,l) over k+2l=n. -/
def diagonal (f : Nat → Nat → K) : Nat → K
  | 0 => f 0 0
  | 1 => f 1 0
  | n+2 => f (n+2) 0 + diagonal (fun k l => f k (l+1)) n

theorem diagonal_congr {f g : Nat → Nat → K} (n : Nat)
    (h : ∀ k l, k+2*l=n → f k l=g k l) : diagonal f n=diagonal g n := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    cases n with
    | zero => exact h 0 0 rfl
    | succ n =>
      cases n with
      | zero => exact h 1 0 rfl
      | succ n =>
        rw [diagonal, diagonal, h _ 0 (by omega)]
        exact congrArg (_+·) (ih n (by omega) (fun k l e => h k (l+1) (by omega)))

theorem diagonal_zero (n : Nat) : diagonal (fun _ _ => (0:K)) n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => rw [diagonal, ih n (by omega), add_zero]

theorem diagonal_add (f g : Nat → Nat → K) (n : Nat) :
    diagonal (fun k l => f k l+g k l) n = diagonal f n+diagonal g n := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n =>
        change (f (n+2) 0+g (n+2) 0) + diagonal (fun k l => f k (l+1)+g k (l+1)) n =
          (f (n+2) 0+diagonal (fun k l => f k (l+1)) n) +
          (g (n+2) 0+diagonal (fun k l => g k (l+1)) n)
        rw [ih n (by omega)]; ac_rfl

theorem diagonal_mul (c : K) (f : Nat → Nat → K) (n : Nat) :
    diagonal (fun k l => c*f k l) n = c*diagonal f n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => rw [diagonal, diagonal, ih n (by omega), mul_add]

def shiftK (f : Nat → Nat → K) : Nat → Nat → K
  | 0,_ => 0
  | k+1,l => f k l

def shiftL (f : Nat → Nat → K) : Nat → Nat → K
  | _,0 => 0
  | k,l+1 => f k l

theorem diag_shiftK (f : Nat → Nat → K) (n : Nat) :
    diagonal (shiftK f) (n+1) = diagonal f n := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => exact add_zero _
      | succ n =>
        change f (n+2) 0 + diagonal (fun k l => shiftK f k (l+1)) (n+1) =
          f (n+2) 0 + diagonal (fun k l => f k (l+1)) n
        have e : (fun k l => shiftK f k (l+1)) = shiftK (fun k l => f k (l+1)) := by
          funext k l; cases k <;> rfl
        rw [e, ih n (by omega)]

theorem diag_shiftL (f : Nat → Nat → K) (n : Nat) :
    diagonal (shiftL f) (n+2) = diagonal f n := zero_add _

def diagSeries (f : Nat → Nat → K) : Series K := ⟨diagonal f⟩

private theorem diag_x (b : K) (f : Nat → Nat → K) :
    monomial 1 b * diagSeries f = diagSeries (fun k l => b*shiftK f k l) := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change _ = diagonal (fun k l => b*shiftK f k l) n
  rw [diagonal_mul]
  cases n with
  | zero => exact (mul_zero _).symm
  | succ n => rw [if_pos (by omega), show n+1-1=n by omega, diag_shiftK]; rfl

private theorem diag_x2 (c : K) (f : Nat → Nat → K) :
    monomial 2 c * diagSeries f = diagSeries (fun k l => c*shiftL f k l) := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change _ = diagonal (fun k l => c*shiftL f k l) n
  rw [diagonal_mul]
  cases n with
  | zero => exact (mul_zero _).symm
  | succ n => cases n with
    | zero => exact (mul_zero _).symm
    | succ n => rw [if_pos (by omega), show n+2-2=n by omega, diag_shiftL]; rfl

def term (s : Nat) (b c : K) (k l : Nat) : K :=
  (negBinom s l * negBinom (s+l) k) * (scalarPow b k * scalarPow c l)

private theorem term_step (s : Nat) (b c : K) (k l : Nat) :
    (term (s+1) b c k l + b*shiftK (term (s+1) b c) k l) +
      c*shiftL (term (s+1) b c) k l = term s b c k l := by
  cases k with
  | zero =>
    cases l with
    | zero => simp only [term, binom_zero, scalarPow, shiftK, shiftL, mul_zero, add_zero, mul_one]
    | succ l =>
      simp only [term, shiftK, shiftL, mul_zero, add_zero, scalarPow, binom_zero, mul_one, one_mul']
      have e := pascal (K := K) s l
      calc _ = (negBinom (s+1) (l+1) + negBinom (s+1) l) * (c*scalarPow c l) := by rw [add_mul]; ac_rfl
        _ = _ := by rw [e]
  | succ k =>
    cases l with
    | zero =>
      simp only [term, shiftK, shiftL, mul_zero, add_zero, scalarPow, binom_zero,
        Nat.add_zero, mul_one, one_mul']
      calc _ = (negBinom (s+1) (k+1)+negBinom (s+1) k) * (b*scalarPow b k) := by rw [add_mul]; ac_rfl
        _ = _ := by rw [pascal]
    | succ l =>
      simp only [term, shiftK, shiftL, scalarPow]
      let t := (b*scalarPow b k)*(c*scalarPow c l)
      have en : s+1+(l+1)=(s+(l+1))+1 := by omega
      have en' : s+1+l=s+(l+1) := by omega
      rw [en, en']
      calc _ = ((negBinom (s+1) (l+1) *
          (negBinom ((s+(l+1))+1) (k+1) + negBinom ((s+(l+1))+1) k)) +
          negBinom (s+1) l * negBinom (s+(l+1)) (k+1)) * t := by
            dsimp [t]; rw [mul_add, add_mul, add_mul]; ac_rfl
        _ = _ := by rw [pascal, ← add_mul, pascal]

private theorem quadratic_den (b c : K) :
    denominator [b,c] = (1 + monomial 1 b) + monomial 2 c := by
  apply Series.ext
  funext n
  cases n with
  | zero => exact ((add_zero _).trans (add_zero _)).symm
  | succ n => cases n with
    | zero => exact ((add_zero _).trans (zero_add _)).symm
    | succ n => cases n with
      | zero =>
        change c=(0+0)+c
        rw [zero_add, zero_add]
      | succ n =>
        change (0:K)=(0+0)+0
        rw [zero_add, zero_add]

private theorem model_step (s : Nat) (b c : K) :
    denominator [b,c] * diagSeries (term (s+1) b c) = diagSeries (term s b c) := by
  rw [quadratic_den, add_mul, add_mul, mul_comm (1: Series K), mul_one, diag_x, diag_x2]
  apply Series.ext
  funext n
  change (diagonal _ n + diagonal _ n) + diagonal _ n = diagonal _ n
  rw [← diagonal_add, ← diagonal_add]
  apply diagonal_congr
  exact fun k l _ => term_step s b c k l

private theorem model_zero (b c : K) : diagSeries (term 0 b c)=1 := by
  apply Series.ext
  funext n
  cases n with
  | zero =>
    change (negBinom 0 0 * negBinom 0 0) * ((1:K)*1) = 1
    rw [binom_zero, mul_one, mul_one]
  | succ n =>
    change diagonal (term 0 b c) (n+1) = 0
    rw [← diagonal_zero (K := K) (n+1)]
    apply diagonal_congr
    intro k l h
    cases l with
    | zero =>
      have hk : k≠0 := by omega
      simp [term, negBinom, hk, mul_zero, zero_mul]
    | succ l => simp [term, negBinom, zero_mul]

theorem quadratic_inverse_power (b c : K) (s : Nat) :
    seriesPow (⟨inverseCoeff [b,c]⟩ : Series K) s = diagSeries (term s b c) := by
  induction s with
  | zero => exact (model_zero b c).symm
  | succ s ih =>
    rw [seriesPow, ih, ← model_step s b c, ← mul_assoc, mul_comm _ (denominator _),
      denominator_mul_inverse, mul_comm (1: Series K), mul_one]

end MZV.PacketCoefficients
