import ConcreteCoaction
import TensorAdditive

/-! Descent of the graded deconcatenation formula from rational linear
combinations of positive indices. The remaining relation-preservation input
is stated for actual finite rational relations between evaluated words. -/
namespace MZV.ValueAlgebra.Context
open WordCuts Thakur Joint CutoffRing BalancedTensor

variable {K : Type u} [CutoffRing K] {C : Context K} {e : Evaluation K}
namespace Indexed
variable (V : C.Indexed e)

abbrev Letters (C : Context K) := List ({r : C.Z // C.rat r} × {w : Word // Positive w})

noncomputable def value : Letters C → C.Z
  | [] => 0
  | (r,w)::xs => r.val*V.val w.val+value xs

noncomputable def decomp (h : C.Direct) : Letters C → C.T
  | [] => 0
  | (r,w)::xs => mapLeft C.π.cast (C.leftMul r.val)
      (CoactionSupport.deconcat (V.grading h).tensor [] w.val)+decomp h xs

def spans := ∀ x : C.Z, ∃ l, V.value l=x
def preserves (h : C.Direct) := ∀ a b, V.value a=V.value b → V.decomp h a=V.decomp h b

private theorem val_append (a b : Letters C) : V.value (a++b)=V.value a+V.value b := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons y a ih => rcases y with ⟨r,w⟩; simp only [List.cons_append,value,ih,add_assoc]

private theorem decomp_append (h : C.Direct) (a b : Letters C) :
    V.decomp h (a++b)=V.decomp h a+V.decomp h b := by
  induction a with
  | nil => exact (zero_add_tensor _ _ _).symm
  | cons y a ih =>
    rcases y with ⟨r,w⟩
    simp only [List.cons_append,decomp,ih,tensor_add_assoc]

private def rescale (r : C.Z) (hr : C.rat r) (a : Letters C) : Letters C :=
  a.map fun z => (⟨r*z.1.val,C.scalar_field.mul hr z.1.property⟩,z.2)

private theorem value_rescale (r : C.Z) (hr : C.rat r) (s : Letters C) :
    V.value (rescale r hr s)=r*V.value s := by
  induction s with
  | nil => exact (mul_zero _).symm
  | cons z s ih =>
    rcases z with ⟨a,w⟩
    change (r*a.val)*V.val w.val+V.value (rescale r hr s)=r*(a.val*V.val w.val+V.value s)
    rw [ih,mul_assoc,mul_add]

private theorem compose_left (r s : C.Z) (z : C.T) :
    mapLeft C.π.cast (C.leftMul (r*s)) z =
      mapLeft C.π.cast (C.leftMul r) (mapLeft C.π.cast (C.leftMul s) z) := by
  refine induction_simple C.rat C.π.cast (P:=fun z => mapLeft _ (C.leftMul (r*s)) z=
    mapLeft _ (C.leftMul r) (mapLeft _ (C.leftMul s) z)) rfl (fun a b t ih => ?_) z
  dsimp only at ih ⊢
  rw [map_add,map_add,map_add,map_simple,map_simple,map_simple,ih]
  change simple _ _ ((r*s)*a) _+_=simple _ _ (r*(s*a)) _+_
  rw [mul_assoc]

private theorem left_one (z : C.T) : mapLeft C.π.cast (C.leftMul 1) z=z := by
  refine induction_simple C.rat C.π.cast (P:=fun z => mapLeft _ (C.leftMul 1) z=z)
    rfl (fun a b t ih => ?_) z
  dsimp only at ih ⊢
  rw [map_add,map_simple,ih]
  change simple _ _ (1*a) _+_=_
  rw [mul_comm (1:C.Z),mul_one]

private theorem decomp_rescale (h : C.Direct) (r : C.Z) (hr : C.rat r) (s : Letters C) :
    V.decomp h (rescale r hr s)=mapLeft C.π.cast (C.leftMul r) (V.decomp h s) := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨a,w⟩
    change mapLeft _ (C.leftMul (r*a.val)) _+V.decomp h (rescale r hr s)=mapLeft _ _ (_+_)
    rw [map_add,compose_left,ih]

noncomputable def descended (h : C.Direct) (spans : V.spans) (x : C.Z) : C.T :=
  V.decomp h (Classical.choose (spans x))

theorem descended_value (h : C.Direct) (spans : V.spans) (relations : V.preserves h) (s : Letters C) :
    V.descended h spans (V.value s)=V.decomp h s :=
  relations _ _ (Classical.choose_spec (spans (V.value s)))

theorem descended_add (h : C.Direct) (spans : V.spans) (relations : V.preserves h) (x y : C.Z) :
    V.descended h spans (x+y)=V.descended h spans x+V.descended h spans y := by
  obtain ⟨a,rfl⟩ := spans x
  obtain ⟨b,rfl⟩ := spans y
  rw [←val_append,descended_value V h spans relations,descended_value V h spans relations,
    descended_value V h spans relations,decomp_append]

theorem descended_linear (h : C.Direct) (spans : V.spans) (relations : V.preserves h)
    (r : C.Z) (hr : C.rat r) (x : C.Z) :
    V.descended h spans (r*x)=mapLeft C.π.cast (C.leftMul r) (V.descended h spans x) := by
  obtain ⟨s,rfl⟩ := spans x
  rw [←value_rescale V r hr,descended_value V h spans relations,descended_value V h spans relations,
    decomp_rescale]

private def basisWord (w : Word) (pw : Positive w) : Letters C :=
  [(⟨1,C.scalar_field.one⟩,⟨w,pw⟩)]

theorem descended_index (h : C.Direct) (spans : V.spans) (relations : V.preserves h)
    (w : Word) (pw : Positive w) :
    V.descended h spans (V.realization.val w)=CoactionSupport.deconcat (V.grading h).tensor [] w := by
  have eq : V.value (basisWord (C:=C) w pw)=V.realization.val w := by
    change 1*V.val w+0=_
    rw [add_zero,mul_comm (1:C.Z),mul_one,V.val_positive pw]
  rw [←eq,descended_value V h spans relations]
  change mapLeft _ (C.leftMul 1) _+0=_
  rw [add_zero_tensor,left_one]

/-- The only coaction inputs in this construction are rational spanning and
descent on actual rational relations, in the published presentation of the
value space. The tensor, its projections and left cancellation are concrete. -/
noncomputable def cuts_of_relations (h : C.Direct) (spans : V.spans) (relations : V.preserves h)
    (tails : ∀ {w u t}, Positive w → V.hidden w → w=u++t → t≠[] → V.hidden t) : CutData e :=
  V.cuts h (V.descended h spans)
    (fun c x => V.descended_linear h spans relations _ (constant_rational C.A C.one C.domain c) x)
    (V.descended_index h spans relations) tails

end Indexed
end MZV.ValueAlgebra.Context
