import CarlitzAllFields

/-! Detecting a cut after reduction of both tensor factors. -/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing GradedPieces Joint WordCuts BalancedTensor FiniteFieldAverage
variable {K : Type u} [CutoffRing K] (C : Context K)

def barRat (b : C.Bar) := ∃ r : C.Z, C.rat r ∧ b=C.π.cast r
def barId : ScalarMap C.Bar C.Bar := ⟨id,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
abbrev Tbar := Tensor C.barRat C.barId.cast

theorem barField : ScalarField C.barRat where
  zero := ⟨0,C.scalar_field.zero,rfl⟩
  one := ⟨1,C.scalar_field.one,rfl⟩
  add := by rintro _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩; exact ⟨r+s,C.scalar_field.add hr hs,(C.π.add ..).symm⟩
  neg := by rintro _ ⟨r,hr,rfl⟩; exact ⟨-r,C.scalar_field.neg hr,(C.π.neg _).symm⟩
  mul := by rintro _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩; exact ⟨r*s,C.scalar_field.mul hr hs,(C.π.mul ..).symm⟩
  inverse := by
    rintro _ ⟨r,hr,rfl⟩ nz
    have ne : r≠0 := fun e => nz (e ▸ C.π.zero)
    obtain ⟨s,hs,inv⟩ := C.scalar_field.inverse hr ne
    exact ⟨C.π.cast s,⟨s,hs,rfl⟩,(C.π.mul ..).symm.trans ((congrArg C.π.cast inv).trans C.π.one)⟩

private def barRows (s : Rows C.Z C.Bar) : Rows C.Bar C.Bar :=
  s.map (fun b => (C.π.cast b.1,b.2))

private theorem bar_congr {s t} (eq : EquivRows C.rat C.π.cast s t) :
    EquivRows C.barRat C.barId.cast (barRows C s) (barRows C t) := by
  induction eq with
  | perm p => exact .perm (p.map _)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | join _ _ ih jh => simpa only [barRows,List.map_append] using EquivRows.join ih jh
  | left a b y => exact .left (C.π.cast a) (C.π.cast b) y
  | right a s t => exact .right (C.π.cast a) s t
  | left_zero t => exact .left_zero t
  | right_zero a => exact .right_zero (C.π.cast a)
  | balance r hr a s => exact .balance (C.π.cast r) ⟨r,hr,rfl⟩ (C.π.cast a) s

def reduceLeft (x : C.T) : C.Tbar :=
  Quotient.liftOn x (fun s => ofRows C.barRat C.barId.cast (C.barRows s)) (fun _ _ eq =>
    Quotient.sound (s:=BalancedTensor.setoid C.barRat C.barId.cast) (C.bar_congr eq))

theorem reduceLeft_add (a b : C.T) : C.reduceLeft (a+b)=C.reduceLeft a+C.reduceLeft b :=
  Quotient.inductionOn₂ a b (fun _ _ => congrArg (ofRows C.barRat C.barId.cast) (List.map_append ..))

theorem projected_multiple_zero (h : C.Direct) (n : Nat) (y : C.Z) :
    C.π.cast (projection C.A C.one C.domain n (C.generator*y))=0 := by
  letI := ambientRing C.one C.domain
  letI := algebraRing C.A C.one C.domain
  let d := C.A.elems.length-1
  obtain ⟨s,ts,tot⟩ := represents_all C.A C.one C.domain y
  have hz := generator_weight C.A C.one C.domain C.large
  have pe := projection_of_expansion C.A C.one C.domain h n (C.generator*y)
    (timesTerms d C.generator.val s) (typed_times (H:=pieces C.A C.one C.domain) hz ts)
    (by rw [total_times,tot]; rfl)
  rw [part_times] at pe
  by_cases le : d≤n
  · rw [if_pos le] at pe
    let a : C.Z := ⟨part (n-d) s,weight_in_algebra C.A C.one C.domain (part_homogeneous
      (pieces C.A C.one C.domain) ts _)⟩
    have eq : projection C.A C.one C.domain n (C.generator*y)=C.generator*a := Subtype.ext pe
    rw [eq,C.π.mul,show C.π.cast C.generator=0 from PrincipalQuotient.proj_generator _,zero_mul]
  · rw [if_neg le] at pe
    exact (congrArg C.π.cast (show projection C.A C.one C.domain n (C.generator*y)=0 from Subtype.ext pe)).trans C.π.zero

theorem projected_tensor_multiple_zero (h : C.Direct) (n : Nat) (z : C.T) :
    C.reduceLeft (C.tensorProjection h n (mapLeft C.π.cast (C.leftMul C.generator) z))=0 := by
  apply induction_simple C.rat C.π.cast (P:=fun z =>
    C.reduceLeft (C.tensorProjection h n (mapLeft C.π.cast (C.leftMul C.generator) z))=0) rfl _ z
  intro a b t ih
  change C.reduceLeft (mapLeft _ (C.weightMap h n) (mapLeft _ (C.leftMul C.generator) (_+t)))=0
  rw [map_add,map_add,C.reduceLeft_add]
  change simple C.barRat C.barId.cast (C.π.cast (projection _ _ _ n (C.generator*a))) b+
    C.reduceLeft (C.tensorProjection h n (mapLeft _ (C.leftMul C.generator) t))=0
  rw [ih,C.projected_multiple_zero h,simple_left_zero,add_zero_tensor]

namespace Indexed
variable {C} {e : Evaluation K} (V : C.Indexed e)

/-- In a hidden word each cut with a visible suffix must have a hidden prefix.
The argument projects to its exact left weight and reduces that factor. -/
theorem hidden_prefix_of_visible_suffix (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) {l t : Word} (pl : Positive l) (pt : Positive t)
    (wh : V.hidden (l++t)) (visible : ¬V.hidden t) : V.hidden l := by
  have whole : Positive (l++t) := fun a ha => (List.mem_append.mp ha).elim (pl a) (pt a)
  obtain ⟨y,eq⟩ := (reduction_kernel C.A C.one C.domain C.large (V.val (l++t))).mp wh
  have decomp := V.descended_index h spans rel (l++t) whole
  change C.Z at y
  have ezy : V.val (l++t)=C.generator*y := Subtype.ext eq
  rw [←V.val_positive whole,ezy] at decomp
  have p := CoactionSupport.projected_cut (V.grading h) [] l t pl pt
  simp only [List.nil_append] at p
  change C.tensorProjection h l.sum (CoactionSupport.deconcat (V.grading h).tensor [] (l++t))=
    C.tensor (V.val l) (C.π.cast (V.val t)) at p
  rw [←decomp,gen] at p
  have red := (congrArg C.reduceLeft p).symm.trans (C.projected_tensor_multiple_zero h _ _)
  apply Classical.byContradiction; intro nonhidden
  apply visible
  exact simple_injective_over_scalars C.barField C.barId nonhidden
    (red.trans (simple_right_zero ..).symm)

theorem shortest_prefix_initial_segments (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) {P T L R : Word}
    (pp : Positive P) (pt : Positive T) (short : Carlitz.ShortestPrefix V.hidden P T)
    (split : P=L++R) (ne : L≠[]) : V.hidden L := by
  have pl : Positive L := fun a ha => pp a (split ▸ List.mem_append_left _ ha)
  have pq : Positive (R++T) := fun a ha => (List.mem_append.mp ha).elim
    (fun hr => pp a (split ▸ List.mem_append_right _ hr)) (pt a)
  apply V.hidden_prefix_of_visible_suffix h spans rel gen pl pq _ (short.2 L R split ne)
  simpa only [split,List.append_assoc] using short.1

end Indexed
end MZV.ValueAlgebra.Context
