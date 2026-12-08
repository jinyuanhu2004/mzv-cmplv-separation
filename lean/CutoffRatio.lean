import Cutoffs

namespace MZV

section Ring

variable {R : Type u} [CutoffRing R]

open CutoffRing

local instance : Std.Associative (fun x y : R => x + y) := ⟨add_assoc⟩
local instance : Std.Commutative (fun x y : R => x + y) := ⟨add_comm⟩
local instance : Std.Associative (fun x y : R => x * y) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun x y : R => x * y) := ⟨mul_comm⟩

private theorem ratio_eq_neg_of_add_eq_zero {x y : R} (h : x + y = 0) : y = -x := by
  have hh := congrArg (fun a : R => -x + a) h
  simpa only [← add_assoc, add_comm (-x) x, add_neg, zero_add, add_zero] using hh

private theorem ratio_neg_mul (x y : R) : (-x) * y = -(x * y) := by
  apply ratio_eq_neg_of_add_eq_zero
  rw [← add_mul, add_neg, zero_mul]

private theorem ratio_mul_neg (x y : R) : x * (-y) = -(x * y) := by
  rw [mul_comm x (-y), ratio_neg_mul, mul_comm y x]

private theorem ratio_neg_neg (x : R) : -(-x) = x := by
  symm
  exact ratio_eq_neg_of_add_eq_zero (by rw [add_comm (-x) x, add_neg])

private theorem ratio_neg_add (x y : R) : -(x + y) = -x + -y := by
  symm
  apply ratio_eq_neg_of_add_eq_zero
  calc
    (x + y) + (-x + -y) = (x + -x) + (y + -y) := by ac_rfl
    _ = 0 := by rw [add_neg, add_neg, add_zero]

private theorem ratio_sub_mul (x y z : R) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg x y, add_mul, ratio_neg_mul, sub_eq_add_neg]

private theorem ratio_sub_mul_sub (x y z w : R) :
    (x - y) * (z - w) = (x * z + y * w) + (-(x * w) + -(y * z)) := by
  simp only [sub_eq_add_neg, mul_add, add_mul, ratio_neg_mul, ratio_mul_neg,
    ratio_neg_add, ratio_neg_neg]
  ac_rfl

private theorem ratio_sub_eq_of_add_eq {x y z : R} (h : x = z + y) : x - y = z := by
  rw [h, sub_eq_add_neg, add_assoc, add_neg, add_zero]

/-- The numerator after taking the difference of the two normalized cutoff
products has the sign \((T-X)(z_H-z_h)\). -/
theorem cutoff_cross_ratio_numerator (zh zH T X : R) :
    (zH - T) * (zh - X) - (zH - X) * (zh - T) = (T - X) * (zH - zh) := by
  apply ratio_sub_eq_of_add_eq
  calc
    (zH - T) * (zh - X) = (zH * zh + T * X) + (-(zH * X) + -(T * zh)) :=
      ratio_sub_mul_sub zH T zh X
    _ = (zH * zh + T * X) + (-(zH * X) + -(T * zh)) +
          (zH * T + -(zH * T)) + (X * zh + -(X * zh)) := by
      rw [add_neg, add_neg, add_zero, add_zero]
    _ = (T - X) * (zH - zh) + (zH - X) * (zh - T) := by
      rw [ratio_sub_mul_sub T X zH zh, ratio_sub_mul_sub zH X zh T,
        mul_comm T zH, mul_comm X zH, mul_comm X T]
      ac_rfl

variable [Div R]

/-- The division laws used to clear the nonzero denominators. -/
structure CutoffDivision (R : Type u) [CutoffRing R] [Div R] : Prop where
  div_mul_cancel (x y : R) : y ≠ 0 → (x / y) * y = x
  mul_right_cancel {x y d : R} : d ≠ 0 → x * d = y * d → x = y

private theorem ratio_mul_ne_zero (law : CutoffDivision R) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  apply hx
  apply law.mul_right_cancel hy
  rwa [zero_mul]

private theorem ratio_div_ne_zero (law : CutoffDivision R) {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) : x / y ≠ 0 := by
  intro h
  have hc := law.div_mul_cancel x y hy
  rw [h, zero_mul] at hc
  exact hx hc.symm

/-- The normalized cutoff difference written as the four-term quotient. -/
theorem cutoff_cross_ratio (law : CutoffDivision R) (zh zH T X : R)
    (hhT : zh - T ≠ 0) (hhX : zh - X ≠ 0) (hHT : zH - T ≠ 0) :
    1 - ((zH - X) / (zH - T)) / ((zh - X) / (zh - T)) =
      ((T - X) * (zH - zh)) / ((zH - T) * (zh - X)) := by
  have hh := ratio_div_ne_zero law hhX hhT
  have hquot :
      (((zH - X) / (zH - T)) / ((zh - X) / (zh - T))) * ((zH - T) * (zh - X)) =
        (zH - X) * (zh - T) := by
    calc
      _ = ((((zH - X) / (zH - T)) / ((zh - X) / (zh - T))) *
          ((zh - X) / (zh - T))) * ((zH - T) * (zh - T)) := by
        rw [mul_assoc, ← mul_assoc ((zh - X) / (zh - T)),
          mul_comm ((zh - X) / (zh - T)) (zH - T), mul_assoc,
          law.div_mul_cancel (zh - X) (zh - T) hhT]
      _ = (zH - X) * (zh - T) := by
        rw [law.div_mul_cancel _ _ hh, ← mul_assoc, law.div_mul_cancel _ _ hHT]
  have hnonzero := ratio_mul_ne_zero law hHT hhX
  apply law.mul_right_cancel hnonzero
  rw [law.div_mul_cancel _ _ hnonzero, ratio_sub_mul, hquot,
    mul_comm (1 : R), mul_one, cutoff_cross_ratio_numerator]

/-- Infinity valuation on nonzero elements. At unequal valuations,
subtraction keeps the smaller one. -/
structure CutoffInfinityValuation (R : Type u) [CutoffRing R] [Div R] where
  value : R → Int
  value_mul (x y : R) : x ≠ 0 → y ≠ 0 → value (x * y) = value x + value y
  value_div (x y : R) : x ≠ 0 → y ≠ 0 → value (x / y) = value x - value y
  value_sub (x y : R) : x ≠ 0 → y ≠ 0 → value x ≠ value y →
    x - y ≠ 0 ∧ value (x - y) = min (value x) (value y)

/-- The normalized cutoff difference has valuation \(v-H\) when the
four inputs have strictly increasing degrees \(h<H<v<\deg X\). -/
theorem cutoff_cross_ratio_valuation (law : CutoffDivision R) (ord : CutoffInfinityValuation R)
    (zh zH T X : R) (h H v degX : Int)
    (hzh : zh ≠ 0) (hzH : zH ≠ 0) (hT : T ≠ 0) (hX : X ≠ 0)
    (valzh : ord.value zh = -h) (valzH : ord.value zH = -H)
    (valT : ord.value T = -v) (valX : ord.value X = -degX)
    (hLow : h < H) (hHigh : H < v) (hTop : v < degX) :
    let ratio := 1 - ((zH - X) / (zH - T)) / ((zh - X) / (zh - T))
    ratio ≠ 0 ∧ ord.value ratio = v - H := by
  dsimp only
  obtain ⟨nhT, _⟩ := ord.value_sub zh T hzh hT (by omega)
  obtain ⟨nhX, vhX⟩ := ord.value_sub zh X hzh hX (by omega)
  obtain ⟨nHT, vHT⟩ := ord.value_sub zH T hzH hT (by omega)
  obtain ⟨nTX, vTX⟩ := ord.value_sub T X hT hX (by omega)
  obtain ⟨nHh, vHh⟩ := ord.value_sub zH zh hzH hzh (by omega)
  have vhX' : ord.value (zh - X) = -degX := by
    rw [vhX, valzh, valX, Int.min_eq_right (by omega)]
  have vHT' : ord.value (zH - T) = -v := by
    rw [vHT, valzH, valT, Int.min_eq_right (by omega)]
  have vTX' : ord.value (T - X) = -degX := by
    rw [vTX, valT, valX, Int.min_eq_right (by omega)]
  have vHh' : ord.value (zH - zh) = -H := by
    rw [vHh, valzH, valzh, Int.min_eq_left (by omega)]
  have numNe := ratio_mul_ne_zero law nTX nHh
  have denNe := ratio_mul_ne_zero law nHT nhX
  rw [cutoff_cross_ratio law zh zH T X nhT nhX nHT]
  refine ⟨ratio_div_ne_zero law numNe denNe, ?_⟩
  rw [ord.value_div _ _ numNe denNe, ord.value_mul _ _ nTX nHh, ord.value_mul _ _ nHT nhX,
    vTX', vHh', vHT', vhX']
  omega

end Ring

end MZV
