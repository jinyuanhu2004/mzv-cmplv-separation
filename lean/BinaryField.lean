import ThakurSeries

namespace MZV.Thakur.Binary

/-- A concrete field instance using the standard modular operations on Fin 2. -/
instance binaryRing : CutoffRing (Fin 2) where
  toZero := inferInstance
  toOfNat := inferInstance
  toAdd := inferInstance
  toMul := inferInstance
  toSub := inferInstance
  toNeg := ⟨fun x => x⟩
  add_zero := by decide
  zero_add := by decide
  add_assoc := by decide
  add_comm := by decide
  add_neg := by decide
  sub_eq_add_neg := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  mul_comm := by decide
  add_mul := by decide
  mul_add := by decide
  mul_one := by decide

def alphabet : Alphabet (Fin 2) where
  elems := [0,1]
  nodup := by decide
  complete := by decide

theorem depth_one_vs_higher (a b c : Nat) (tail : List Nat) (scalar : Fin 2) :
    zeta alphabet [a] ≠ scale scalar (zeta alphabet (b::c::tail)) :=
  singleton_not_proportional_to_higher alphabet (by decide) a b c tail scalar

end MZV.Thakur.Binary