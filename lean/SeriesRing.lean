import ThakurSeries

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

/-- The same finite sum as sumBelow, with indices presented as natural
numbers so that changing the order of summation needs no Fin transports. -/
private def frontSum (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => f 0 + frontSum (fun i => f (i + 1)) n

private theorem frontSum_eq_sumBelow (f : Nat → K) (n : Nat) :
    frontSum f n = sumBelow n (fun i => f i.val) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [frontSum, sumBelow, ih]
    rfl

private theorem frontSum_congr (f g : Nat → K) (n : Nat)
    (h : ∀ i < n, f i = g i) : frontSum f n = frontSum g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [frontSum, frontSum, h 0 (by omega), ih _ _ (fun i hi => h (i+1) (by omega))]

private theorem frontSum_zero (n : Nat) :
    frontSum (fun _ => (0 : K)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [frontSum, ih, add_zero]

private theorem frontSum_snoc (f : Nat → K) (n : Nat) :
    frontSum f (n + 1) = frontSum f n + f n := by
  induction n generalizing f with
  | zero => change f 0 + 0 = 0 + f 0; rw [add_zero, zero_add]
  | succ n ih =>
    rw [frontSum, ih, ← add_assoc, ← frontSum]

private theorem frontSum_add (f g : Nat → K) (n : Nat) :
    frontSum (fun i => f i + g i) n = frontSum f n + frontSum g n := by
  induction n generalizing f g with
  | zero => exact (add_zero (0 : K)).symm
  | succ n ih =>
    simp only [frontSum, ih]
    rw [add_assoc, ← add_assoc (g 0), add_comm (g 0), add_assoc, ← add_assoc (f 0)]

private theorem frontSum_mul_left (a : K) (f : Nat → K) (n : Nat) :
    a * frontSum f n = frontSum (fun i => a * f i) n := by
  induction n generalizing f with
  | zero => exact mul_zero a
  | succ n ih => rw [frontSum, mul_add, ih, frontSum]

private theorem frontSum_reverse (f : Nat → K) (n : Nat) :
    frontSum (fun i => f (n - i)) (n + 1) = frontSum f (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [frontSum, frontSum_snoc f (n+1)]
    simp only [Nat.sub_zero, Nat.add_sub_add_right]
    rw [ih, add_comm]

/-- Swap the two indices in a finite triangular sum. -/
private theorem frontSum_triangle (f : Nat → Nat → K) (n : Nat) :
    frontSum (fun i => frontSum (f i) (n-i)) n =
      frontSum (fun i => frontSum (fun j => f j i) (n-i)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have hrow : ∀ i < n + 1,
        frontSum (fun j => f j i) (n + 1 - i) =
          f 0 i + frontSum (fun j => f (j + 1) i) (n-i) := by
      intro i hi
      have heq : n + 1 - i = (n - i) + 1 := by omega
      rw [heq, frontSum]
    rw [frontSum_congr _ _ _ hrow, frontSum_add, frontSum_snoc
      (fun i => frontSum (fun j => f (j + 1) i) (n-i)) n]
    simp only [Nat.sub_self, frontSum, add_zero, Nat.add_sub_add_right, Nat.sub_zero]
    exact congrArg (fun x => frontSum (f 0) (n + 1) + x) (ih (fun i j => f (i+1) j))

private theorem coeff_mul (f g : Series K) (n : Nat) :
    (f * g).coeff n =
      frontSum (fun i => f.coeff i * g.coeff (n-i)) (n+1) := by
  change sumBelow _ _ = _
  rw [frontSum_eq_sumBelow]

private theorem series_mul_comm (f g : Series K) : f * g = g * f := by
  apply Series.ext
  funext n
  rw [coeff_mul, coeff_mul, ← frontSum_reverse (fun i => g.coeff i * f.coeff (n-i)) n]
  apply frontSum_congr
  intro i hi
  rw [show n - (n - i) = i by omega, mul_comm]

private theorem series_mul_assoc (f g h : Series K) : f * g * h = f * (g * h) := by
  apply Series.ext
  funext n
  rw [series_mul_comm (f * g) h, coeff_mul, coeff_mul]
  have hleft : ∀ i < n + 1,
      h.coeff i * (f * g).coeff (n-i) =
        frontSum (fun j => h.coeff i * (f.coeff j * g.coeff (n-i-j))) (n+1-i) := by
    intro i hi
    rw [coeff_mul, frontSum_mul_left, show n-i+1 = n+1-i by omega]
  rw [frontSum_congr _ _ _ hleft, frontSum_triangle]
  apply frontSum_congr
  intro i hi
  rw [series_mul_comm g h, coeff_mul, frontSum_mul_left, show n-i+1 = n+1-i by omega]
  apply frontSum_congr
  intro j hj
  rw [show n-j-i = n-i-j by omega]
  rw [← mul_assoc, mul_comm (h.coeff j) (f.coeff i), mul_assoc]

private theorem series_zero_mul (f : Series K) : 0 * f = 0 := by
  apply Series.ext
  funext n
  rw [coeff_mul]
  change frontSum (fun i => (0 : K) * f.coeff (n-i)) (n+1) = 0
  simp only [zero_mul, frontSum_zero]

private theorem series_one_mul (f : Series K) : 1 * f = f := by
  apply Series.ext
  funext n
  rw [coeff_mul, frontSum]
  change (1 : K) * f.coeff n +
    frontSum (fun i => (if i+1 = 0 then 1 else 0) * f.coeff (n-(i+1))) n = f.coeff n
  simp only [Nat.succ_ne_zero, if_false, zero_mul, frontSum_zero, add_zero]
  rw [mul_comm, mul_one]

private theorem series_mul_add (f g h : Series K) : f * (g + h) = f * g + f * h := by
  apply Series.ext
  funext n
  change (f * (g + h)).coeff n = (f * g).coeff n + (f * h).coeff n
  rw [coeff_mul, coeff_mul, coeff_mul, ← frontSum_add]
  apply frontSum_congr
  intro i _
  exact mul_add _ _ _

/-- The existing pointwise operations and Cauchy product satisfy the ring
laws needed by the generic cutoff partition. Negation and subtraction act
coefficientwise. -/
instance seriesCutoffRing : CutoffRing (Series K) where
  toZero := inferInstance
  toOfNat := inferInstance
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
  toSub := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩
  add_zero f := Series.ext (funext (fun n => add_zero (f.coeff n)))
  zero_add f := Series.ext (funext (fun n => zero_add (f.coeff n)))
  add_assoc f g h := Series.ext (funext (fun n => add_assoc (f.coeff n) (g.coeff n) (h.coeff n)))
  add_comm f g := Series.ext (funext (fun n => add_comm (f.coeff n) (g.coeff n)))
  add_neg f := Series.ext (funext (fun n => add_neg (f.coeff n)))
  sub_eq_add_neg f g := Series.ext (funext (fun n => sub_eq_add_neg (f.coeff n) (g.coeff n)))
  zero_mul := series_zero_mul
  mul_zero f := (series_mul_comm f 0).trans (series_zero_mul f)
  mul_assoc := series_mul_assoc
  mul_comm := series_mul_comm
  add_mul f g h := by rw [series_mul_comm (f+g), series_mul_add, series_mul_comm h f, series_mul_comm h g]
  mul_add := series_mul_add
  mul_one f := (series_mul_comm f 1).trans (series_one_mul f)

/-- The cutoff partition for the concrete Thakur power sum series. -/
theorem thakur_cutoff_product_partition (A : Alphabet K) (n a b : Nat) (tail : List Nat) :
    cutoff (powerSum A) n [a] * cutoff (powerSum A) n (b :: tail) =
      cutoff (powerSum A) n (a :: b :: tail) +
        complementaryCutoff (powerSum A) n a b tail :=
  cutoff_product_partition (powerSum A) n a b tail

/-- Agreement of the concrete complementary head factors at every degree
gives equality with the difference of products. -/
theorem thakur_cutoff_difference (A : Alphabet K) (n a a' b b' : Nat) (tail : List Nat)
    (h : ∀ d < n, powerSum A d b * cutoff (powerSum A) (d+1) [a] =
      powerSum A d b' * cutoff (powerSum A) (d+1) [a']) :
    cutoff (powerSum A) n (a :: b :: tail) - cutoff (powerSum A) n (a' :: b' :: tail) =
      cutoff (powerSum A) n [a] * cutoff (powerSum A) n (b :: tail) -
      cutoff (powerSum A) n [a'] * cutoff (powerSum A) n (b' :: tail) :=
  cutoff_difference_eq_product_difference (powerSum A) n a a' b b' tail h

end MZV.Thakur

