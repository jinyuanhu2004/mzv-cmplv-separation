import ThakurResidualTerminal
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage Carlitz FieldMoments
open CarlitzCanonical CarlitzSubspace OrdinaryGauge
variable {K : Type u} [CutoffRing K] {C : Context K} {e : Evaluation K}

private theorem append_positive {u t : Word} (pu : Positive u) (pt : Positive t) : Positive (u++t) :=
  fun x hx=>(List.mem_append.mp hx).elim (pu x) (pt x)

namespace Indexed
variable (V : C.Indexed e)

/-- Retain any final part of a common prefix and remove the rest inside
the actual coaction. Interior cuts inside the retained part cancel by
transport of the originally projected homogeneous components. -/
theorem retained_primitive (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    {U T L I J : Word} (split : U=L++T) (pu : Positive U) (pi : Positive I) (pj : Positive J) (ni : I≠[]) (nj : J≠[])
    (ti : ∀ l t,I=l++t→l≠[]→t≠[]→V.hidden t) (tj : ∀ l t,J=l++t→l≠[]→t≠[]→V.hidden t)
    {c : K} (linked : e (U++I)=scale c (e (U++J))) :
    C.Primitive (V.descended h spans) (V.val (T++I)-C.scalar c*V.val (T++J)) := by
  let G:=V.grading h
  have ps:=append_positive pu pi;have pt:=append_positive pu pj
  have pv : Positive T:=fun a ha=>pu a (split ▸ List.mem_append_right L ha)
  have qi:=append_positive pv pi;have qj:=append_positive pv pj
  have act:=V.realization.reflect_proportional ps pt linked
  rw [V.scale_val] at act
  have co : CoactionSupport.deconcat G.tensor [] (U++I)=C.tensorAct c (CoactionSupport.deconcat G.tensor [] (U++J)):=by
    rw [←V.descended_index h spans rel _ ps,←V.descended_index h spans rel _ pt,act]
    exact V.descended_linear h spans rel _ (constant_rational C.A C.one C.domain c) _
  have cut:=CoactionSupport.residual_coinvariance_of_cancel (tensor_cancel_common C.rat C.π.cast) G (C.tensorAct c) (map_add _ _)
    (C.projection_act h c) (V.transport h c) U I J pu pi pj ni nj ti tj co L T split
  let X:=V.val (T++I)
  let Y:=V.val (T++J)
  let H:=V.descended h spans
  have sub (x y : C.Z) : H (x-y)=H x-H y:=by apply eq_sub_of_add_tensor;rw [←V.descended_add h spans rel,sub_plus]
  have tensorSub (x y : C.Z) (b : C.Bar) : C.tensor (x-y) b=C.tensor x b-C.tensor y b:=by
    apply eq_sub_of_add_tensor;change simple C.rat C.π.cast (x-y) b+simple C.rat C.π.cast y b=_;rw [←simple_add_left,sub_plus];rfl
  have lin : H (C.scalar c*Y)=C.tensorAct c (H Y):=V.descended_linear h spans rel (C.scalar c) (constant_rational C.A C.one C.domain c) _
  change H (X-C.scalar c*Y)=C.tensor (X-C.scalar c*Y) 1
  rw [sub,lin,tensorSub]
  dsimp only [X,Y,H]
  rw [V.val_positive qi,V.val_positive qj,V.descended_index h spans rel _ qi,V.descended_index h spans rel _ qj,←V.val_positive qi,←V.val_positive qj]
  have empty : G.tensor (T++I) []=C.tensor X 1:=by change C.tensor _ (C.π.cast (V.realization.val []))=_;rw [V.empty,C.π.one]
  have empty' : C.tensorAct c (G.tensor (T++J) [])=C.tensor (C.scalar c*Y) 1:=by change C.tensor (C.scalar c*V.val (T++J)) (C.π.cast (V.realization.val []))=_;rw [V.empty,C.π.one]
  exact cut.trans (by rw [empty,empty'])

end Indexed

variable (C) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr

/-- Every number of prefix letters can be retained in a strict residual.
In particular this yields both periods of the two-node argument from a
single actual equality of prefixed values. -/
theorem strict_period_retained {a b : Nat} {U T L I J : Word} (split : U=L++T) (pa : 0<a) (pb : 0<b)
    (pi : Positive I) (pj : Positive J) (pu : Positive U) (wt : a+I.sum=b+J.sum)
    (ei : Thakur.Weak.Eulerian C.A I) (ej : Thakur.Weak.Eulerian C.A J) {c : K}
    (rel : zeta C.A (U++a::I)=scale c (zeta C.A (U++b::J))) :
    Analytic.Jets.PeriodLine C.A.elems.length (T.sum+(a+I.sum))
      (zeta C.A (T++a::I)-CarlitzInterpolation.Lift c*zeta C.A (T++b::J)) := by
  let V:=C.mzv hp size
  let span:=C.mzv_spans hp size sp
  let gen:=C.mzv_generator_law hp size h sp zr lr
  have pos {a : Nat} {E : Word} (pa : 0<a) (pe : Positive E) : Positive (a::E):=by
    intro z hz;rcases List.mem_cons.mp hz with e|e;exact e ▸ pa;exact pe _ e
  have tails {a:Nat} {I:Word} (pos : Positive I) (ev : Thakur.Weak.Eulerian C.A I) :
      ∀l t,a::I=l++t→l≠[]→t≠[]→V.hidden t:=by
    intro l t spl nl nt;cases l with
    | nil=>exact False.elim (nl rfl)
    | cons x l=>exact C.mzv_hidden_suffix_of_euler hp size h sp zr lr pos (List.cons.inj spl).2 nt ev
  have prim:=V.retained_primitive h span zr split pu (pos pa pi) (pos pb pj) (by simp) (by simp) (tails pi ei) (tails pj ej) rel
  have wc : Weight C.A C.one C.domain 0 (C.scalar c).val:=by
    obtain ⟨u,v,nv,hu,hv,e⟩:=constant_rational C.A C.one C.domain c
    change Weight _ _ _ 0 (constantValue C.A C.one C.domain c).val;rw [←e];exact Weight.rational nv hu hv
  have wr : Weight C.A C.one C.domain (T.sum+(a+I.sum)) (C.scalar c*V.val (T++b::J)).val:=by
    have cw:=Weight.mul wc (V.val_weight (T++b::J));simpa only [WordConvolution.sum_append,List.sum_cons,Nat.zero_add,wt] using cw
  have wx : Weight C.A C.one C.domain (T.sum+(a+I.sum)) (V.val (T++a::I)-C.scalar c*V.val (T++b::J)).val:=
    Weight.add (by simpa only [WordConvolution.sum_append,List.sum_cons] using V.val_weight (T++a::I)) (Weight.neg wr)
  apply C.analytic_period hp size _ _ _ _ (V.primitive_period h span zr gen _ wx prim)
  have pt : Positive T:=fun x hx=>pu x (split ▸ List.mem_append_right L hx)
  change plus C.domain (V.val (T++a::I)).val (opp C.domain (times C.domain (C.scalar c).val (V.val (T++b::J)).val))=_
  rw [V.word_embedding (append_positive pt (pos pa pi)),V.word_embedding (append_positive pt (pos pb pj))]
  change plus C.domain _ (opp C.domain (times C.domain (embed C.one C.domain (CarlitzInterpolation.Lift c)) _))=_
  rw [mul_embed,sub_eq_add_neg,←add_embed];rfl

end MZV.ValueAlgebra.Context

