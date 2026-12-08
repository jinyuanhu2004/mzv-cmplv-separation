import Std

namespace MZV

/-- The ring operations and laws needed for the strict finite sums. -/
class CutoffRing (R : Type u) extends Zero R, OfNat R 1, Add R, Mul R, Neg R, Sub R where
  add_zero (x : R) : x + 0 = x
  zero_add (x : R) : 0 + x = x
  add_assoc (x y z : R) : (x + y) + z = x + (y + z)
  add_comm (x y : R) : x + y = y + x
  add_neg (x : R) : x + -x = 0
  sub_eq_add_neg (x y : R) : x - y = x + -y
  zero_mul (x : R) : 0 * x = 0
  mul_zero (x : R) : x * 0 = 0
  mul_assoc (x y z : R) : (x * y) * z = x * (y * z)
  mul_comm (x y : R) : x * y = y * x
  add_mul (x y z : R) : (x + y) * z = x * z + y * z
  mul_add (x y z : R) : x * (y + z) = x * y + x * z
  mul_one (x : R) : x * 1 = x

/-- Sum over degrees strictly below the bound. -/
def degreeSum {R : Type u} [Zero R] [Add R] (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => degreeSum f n + f n

/-- Sum over all strict degree chains. The outer degree is below the bound,
and each recursive bound is the degree just used. -/
def cutoff {R : Type u} [Zero R] [OfNat R 1] [Add R] [Mul R]
    (S : Nat → Nat → R) (n : Nat) : List Nat → R
  | [] => 1
  | a :: tail => degreeSum (fun d => S d a * cutoff S d tail) n

theorem cutoff_succ_cons {R : Type u} [Zero R] [OfNat R 1] [Add R] [Mul R]
    (S : Nat → Nat → R) (n a : Nat) (tail : List Nat) :
    cutoff S (n + 1) (a :: tail) =
      cutoff S n (a :: tail) + S n a * cutoff S n tail := rfl

/-- The part of the singleton–tail product where the singleton degree is at
most the leading tail degree. Each term fixes that leading degree. -/
def complementaryCutoff {R : Type u} [Zero R] [OfNat R 1] [Add R] [Mul R]
    (S : Nat → Nat → R) (n a b : Nat) (tail : List Nat) : R :=
  degreeSum (fun d => (S d b * cutoff S (d + 1) [a]) * cutoff S d tail) n

section Ring

variable {R : Type u} [CutoffRing R]

open CutoffRing

theorem cutoff_singleton (S : Nat → Nat → R) (n a : Nat) :
    cutoff S n [a] = degreeSum (fun d => S d a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cutoff_succ_cons, ih]
    change degreeSum (fun d => S d a) n + S n a * 1 =
      degreeSum (fun d => S d a) n + S n a
    rw [mul_one]

theorem cutoff_eq_zero_of_lt_length (S : Nat → Nat → R)
    (n : Nat) (word : List Nat) (h : n < word.length) : cutoff S n word = 0 := by
  induction n generalizing word with
  | zero =>
    cases word with
    | nil => simp at h
    | cons => rfl
  | succ n ih =>
    cases word with
    | nil => simp at h
    | cons a tail =>
      have hTail : n < tail.length := by simp only [List.length_cons] at h; omega
      have hWord : n < (a :: tail).length := by omega
      rw [cutoff_succ_cons, ih _ hWord, ih _ hTail, mul_zero, add_zero]

theorem cutoff_product_partition (S : Nat → Nat → R)
    (n a b : Nat) (tail : List Nat) :
    cutoff S n [a] * cutoff S n (b :: tail) =
      cutoff S n (a :: b :: tail) + complementaryCutoff S n a b tail := by
  induction n with
  | zero =>
    change (0 : R) * 0 = 0 + 0
    rw [zero_mul, add_zero]
  | succ n ih =>
    have hProd :
        cutoff S (n + 1) [a] * cutoff S (n + 1) (b :: tail) =
          (cutoff S n [a] * cutoff S n (b :: tail) +
            S n a * cutoff S n (b :: tail)) +
          (S n b * cutoff S (n + 1) [a]) * cutoff S n tail := by
      rw [cutoff_succ_cons S n b tail, mul_add, ← mul_assoc]
      rw [mul_comm (cutoff S (n + 1) [a]) (S n b)]
      rw [cutoff_succ_cons S n a [], add_mul]
      change _ + S n a * 1 * cutoff S n (b :: tail) + _ = _
      rw [mul_one]
    rw [hProd, ih, cutoff_succ_cons S n a (b :: tail)]
    change _ = _ + (complementaryCutoff S n a b tail + _)
    rw [add_assoc (cutoff S n (a :: b :: tail)),
      add_comm (complementaryCutoff S n a b tail) (S n a * cutoff S n (b :: tail)),
      ← add_assoc (cutoff S n (a :: b :: tail)), add_assoc]

private theorem degreeSum_congr {f g : Nat → R} (n : Nat)
    (h : ∀ d < n, f d = g d) : degreeSum f n = degreeSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hBefore : ∀ d < n, f d = g d := fun d hd => h d (by omega)
    have hLast : f n = g n := h n (Nat.lt_succ_self n)
    change degreeSum f n + f n = degreeSum g n + g n
    rw [ih hBefore, hLast]

private theorem add_right_cancel {x y c : R} (h : x + c = y + c) : x = y := by
  have h' := congrArg (fun s : R => s + -c) h
  simpa only [add_assoc, add_neg, add_zero] using h'

private theorem sub_add_cancel (x y : R) : x - y + y = x := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]

private theorem sub_of_add_eq {x y z : R} (h : x = z + y) : x - y = z := by
  apply add_right_cancel (c := y)
  simpa only [sub_add_cancel] using h

/-- Equality of the head factors at each degree cancels the complementary
parts when the two tails have the same remaining word. -/
theorem cutoff_difference_eq_product_difference (S : Nat → Nat → R)
    (n a a' b b' : Nat) (tail : List Nat)
    (h : ∀ d < n, S d b * cutoff S (d + 1) [a] =
      S d b' * cutoff S (d + 1) [a']) :
    cutoff S n (a :: b :: tail) - cutoff S n (a' :: b' :: tail) =
      cutoff S n [a] * cutoff S n (b :: tail) -
      cutoff S n [a'] * cutoff S n (b' :: tail) := by
  have hc : complementaryCutoff S n a b tail = complementaryCutoff S n a' b' tail := by
    apply degreeSum_congr
    intro d hd
    rw [h d hd]
  rw [cutoff_product_partition, cutoff_product_partition, ← hc]
  symm
  apply sub_of_add_eq
  rw [← add_assoc, sub_add_cancel]

end Ring

end MZV
