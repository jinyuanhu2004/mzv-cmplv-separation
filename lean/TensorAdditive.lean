import ValueTensor

namespace MZV.BalancedTensor
open CutoffRing FiniteFieldAverage
variable {R : Type u} {S : Type v} [CutoffRing R] [CutoffRing S]
variable (rat : R → Prop) (ρ : R → S)
local notation "T" => Tensor rat ρ

theorem tensor_add_assoc (x y z : T) : (x+y)+z=x+(y+z) :=
  Quotient.inductionOn₃ x y z (fun a b c => congrArg (ofRows rat ρ) (List.append_assoc a b c))

theorem tensor_add_comm (x y : T) : x+y=y+x :=
  Quotient.inductionOn₂ x y (fun _ _ => Quotient.sound (s:=setoid rat ρ) (.perm List.perm_append_comm))

theorem simple_add_left (x y : R) (s : S) : simple rat ρ (x+y) s=simple rat ρ x s+simple rat ρ y s :=
  Quotient.sound (s:=setoid rat ρ) (.left x y s)

theorem simple_add_right (x : R) (s t : S) : simple rat ρ x (s+t)=simple rat ρ x s+simple rat ρ x t :=
  Quotient.sound (s:=setoid rat ρ) (.right x s t)

private def negMap : MapLeft rat where
  f x := -x
  zero := neg_zero
  add x y := by
    have one (v : R) : 1*v=v := by rw [mul_comm,mul_one]
    rw [←one (x+y),←neg_mul,mul_add,neg_mul,neg_mul,one,one]
  linear r _ x := (mul_neg r x).symm

instance : Neg T := ⟨mapLeft ρ (negMap rat)⟩
instance : Sub T := ⟨fun x y => x + -y⟩

/-- Additive induction over the tensor product. -/
theorem induction_simple {P : T → Prop} (zero : P 0) (step : ∀ a b t, P t → P (simple rat ρ a b+t))
    (x : T) : P x := by
  induction x using Quotient.inductionOn with
  | _ xs =>
    induction xs with
    | nil => exact zero
    | cons pair xs ih => exact step pair.1 pair.2 _ ih

theorem tensor_add_neg (x : T) : x + -x=0 := by
  letI : Std.Associative (fun a b : T => a+b) := ⟨tensor_add_assoc rat ρ⟩
  letI : Std.Commutative (fun a b : T => a+b) := ⟨tensor_add_comm rat ρ⟩
  refine induction_simple rat ρ (P:=fun x => x + -x=0) (zero_add_tensor rat ρ 0) (fun a b t ih => ?_) x
  change _ + mapLeft ρ (negMap rat) (simple rat ρ a b+t)=0
  rw [map_add,map_simple]
  change (simple rat ρ a b+t)+(simple rat ρ (-a) b + -t)=0
  calc
    _ = (simple rat ρ a b+simple rat ρ (-a) b)+(t + -t) := by ac_rfl
    _ = 0 := by rw [←simple_add_left,add_neg,simple_left_zero,ih,add_zero_tensor]

theorem tensor_cancel_common (x y z : T) : (x+y)-(x+z)=y-z := by
  letI : Std.Associative (fun a b : T => a+b) := ⟨tensor_add_assoc rat ρ⟩
  letI : Std.Commutative (fun a b : T => a+b) := ⟨tensor_add_comm rat ρ⟩
  change (x+y)+mapLeft ρ (negMap rat) (x+z)=y + -z
  rw [map_add]
  change (x+y)+(-x + -z)=y + -z
  calc
    _ = (x + -x)+(y + -z) := by ac_rfl
    _ = _ := by rw [tensor_add_neg,zero_add_tensor]

theorem tensor_add_reorder (a b c d : T) : (a+b)+(c+d)=(a+c)+(b+d) := by
  letI : Std.Associative (fun a b : T => a+b) := ⟨tensor_add_assoc rat ρ⟩
  letI : Std.Commutative (fun a b : T => a+b) := ⟨tensor_add_comm rat ρ⟩
  ac_rfl

theorem mapLeft_zero (f : MapLeft rat) : mapLeft ρ f (0:T)=0 := rfl

theorem map_congr {f g : MapLeft rat} (e : ∀ a, f.f a=g.f a) (z : T) :
    mapLeft ρ f z=mapLeft ρ g z := by
  refine induction_simple rat ρ (P:=fun z => mapLeft ρ f z=mapLeft ρ g z) rfl (fun a b t ih => ?_) z
  dsimp only at ih ⊢
  rw [map_add,map_add,map_simple,map_simple,e,ih]

theorem map_left_sum (f g k : MapLeft rat) (e : ∀ a, k.f a=f.f a+g.f a) (z : T) :
    mapLeft ρ k z=mapLeft ρ f z+mapLeft ρ g z := by
  refine induction_simple rat ρ (P:=fun z => mapLeft ρ k z=mapLeft ρ f z+mapLeft ρ g z) (zero_add_tensor rat ρ 0).symm (fun a b t ih => ?_) z
  dsimp only at ih ⊢
  rw [map_add,map_add,map_add,map_simple,map_simple,map_simple,e,simple_add_left,ih,tensor_add_reorder]

theorem eq_sub_of_add_tensor (a b c : T) (h : a+b=c) : a=c-b := by
  change a=c + -b
  rw [←h,tensor_add_assoc,tensor_add_neg,add_zero_tensor]

end MZV.BalancedTensor
