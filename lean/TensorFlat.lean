import TensorDetection
import TensorAdditive

namespace MZV.BalancedTensor
open CutoffRing FiniteFieldAverage
variable {R : Type u} {S : Type v} [CutoffRing R] [CutoffRing S]

private noncomputable def retracted {rat : R → Prop} (ρ : R → S) (g : PartialForm rat) :
    Rows R S → Tensor rat ρ
  | [] => 0
  | (a,b)::s => simple rat ρ (g.read a) b+retracted ρ g s

private theorem concat_retracted {rat : R → Prop} (ρ : R → S) (g : PartialForm rat)
    (s t : Rows R S) : retracted ρ g (s++t)=retracted ρ g s+retracted ρ g t := by
  induction s with
  | nil => exact (zero_add_tensor ..).symm
  | cons a s ih =>
    rcases a with ⟨u,v⟩
    simp only [List.cons_append,retracted,ih,tensor_add_assoc]

private theorem perm_retracted {rat : R → Prop} (ρ : R → S) (g : PartialForm rat)
    {s t : Rows R S} (h : s.Perm t) : retracted ρ g s=retracted ρ g t := by
  induction h with
  | nil => rfl
  | cons a _ h => rcases a with ⟨u,v⟩; simp only [retracted,h]
  | swap a b s =>
    rcases a with ⟨x,y⟩; rcases b with ⟨u,v⟩
    letI : Std.Associative (fun a b : Tensor rat ρ => a+b) := ⟨tensor_add_assoc rat ρ⟩
    letI : Std.Commutative (fun a b : Tensor rat ρ => a+b) := ⟨tensor_add_comm rat ρ⟩
    simp only [retracted]; ac_rfl
  | trans _ _ h k => exact h.trans k

private theorem retraction_supported {rat : R → Prop} (ρ : ScalarMap R S) {s t : Rows R S}
    (h : EquivRows rat ρ.cast s t) :
    ∃ xs : List R, ∀ g : PartialForm rat, (∀ a∈xs, g.covers a) → retracted ρ.cast g s=retracted ρ.cast g t := by
  induction h with
  | perm p => exact ⟨[], fun g _ => perm_retracted ρ.cast g p⟩
  | symm _ ih =>
    obtain ⟨xs,h⟩ := ih; exact ⟨xs,fun g c => (h g c).symm⟩
  | trans _ _ ih jh =>
    obtain ⟨xs,h⟩ := ih; obtain ⟨ys,k⟩ := jh
    exact ⟨xs++ys, fun g c => (h g (fun _ m => c _ (List.mem_append_left _ m))).trans
      (k g (fun _ m => c _ (List.mem_append_right _ m)))⟩
  | join _ _ ih jh =>
    obtain ⟨xs,h⟩ := ih; obtain ⟨ys,k⟩ := jh
    refine ⟨xs++ys, fun g c => ?_⟩
    rw [concat_retracted,concat_retracted,h g (fun _ m => c _ (List.mem_append_left _ m)),
      k g (fun _ m => c _ (List.mem_append_right _ m))]
  | left a b t =>
    refine ⟨[a,b],fun g c => ?_⟩
    obtain ⟨x,hx⟩ := c a (by simp); obtain ⟨y,hy⟩ := c b (by simp)
    simp only [retracted,g.read_rel (g.add hx hy),g.read_rel hx,g.read_rel hy,simple_add_left,add_zero_tensor]
  | right a s t =>
    exact ⟨[],fun g _ => by simp only [retracted,simple_add_right,add_zero_tensor]⟩
  | left_zero t =>
    exact ⟨[],fun g _ => by simp only [retracted,g.read_rel g.zero,simple_left_zero,add_zero_tensor]⟩
  | right_zero a =>
    exact ⟨[],fun g _ => by simp only [retracted,simple_right_zero,add_zero_tensor]⟩
  | balance r hr a s =>
    refine ⟨[a],fun g c => ?_⟩
    obtain ⟨x,hx⟩ := c a (by simp)
    simp only [retracted,g.read_rel (g.smul hr hx),g.read_rel hx,add_zero_tensor]
    exact Quotient.sound (s:=setoid rat ρ.cast) (.balance r hr x s)

private def inverseGraph {rat : R → Prop} (z : R) (regular : ∀ x : R, z*x=0 → x=0) :
    PartialForm rat where
  rel a b := a=z*b
  zero := (mul_zero _).symm
  add hx hy := by rw [hx,hy,mul_add]
  neg hx := by rw [hx,mul_neg]
  smul := by
    intro r _ a b eq
    rw [eq,←mul_assoc,mul_comm r z,mul_assoc]
  zero_unique h := regular _ h.symm

/-- Tensoring with a vector space over the rational scalar field preserves
injectivity of multiplication by a regular element on the first factor. -/
theorem regular_left_action {rat : R → Prop} (F : ScalarField rat) (ρ : ScalarMap R S)
    (z : R) (regular : ∀ x : R, z*x=0 → x=0) (m : MapLeft rat) (hm : ∀ x, m.f x=z*x)
    {u v : Tensor rat ρ.cast} (eq : mapLeft ρ.cast m u=mapLeft ρ.cast m v) : u=v := by
  induction u,v using Quotient.inductionOn₂ with
  | _ xs ys =>
    have rel := Quotient.exact eq
    change EquivRows rat ρ.cast (xs.map (fun x => (m.f x.1,x.2))) (ys.map (fun y => (m.f y.1,y.2))) at rel
    obtain ⟨ls,ok⟩ := retraction_supported ρ rel
    let start : PartialForm rat := inverseGraph z regular
    obtain ⟨g,inc,covered⟩ := cover_more F start ls
    have read (a : R) : g.read (m.f a)=a := g.read_rel (inc (show start.rel (m.f a) a from hm a))
    have undo (s : Rows R S) :
        retracted ρ.cast g (s.map (fun x => (m.f x.1,x.2)))=ofRows rat ρ.cast s := by
      induction s with
      | nil => rfl
      | cons b s ih =>
        rcases b with ⟨x,y⟩
        simp only [List.map_cons,retracted,read,ih]
        rfl
    exact (undo xs).symm.trans ((ok g covered).trans (undo ys))

end MZV.BalancedTensor
