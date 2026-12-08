import CoinvariantPeriod
import CarlitzPeriodResidual

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage
variable {K : Type u} [CutoffRing K] {C : Context K} {e : Evaluation K}

namespace Indexed
variable (V : C.Indexed e)

private theorem desc_sub (h : C.Direct) (spans : V.spans) (rel : V.preserves h) (x y : C.Z) :
    V.descended h spans (x-y)=V.descended h spans x-V.descended h spans y := by
  apply eq_sub_of_add_tensor
  rw [←V.descended_add h spans rel,sub_plus]

private theorem simple_sub (x y : C.Z) (b : C.Bar) :
    C.tensor (x-y) b=C.tensor x b-C.tensor y b := by
  apply eq_sub_of_add_tensor
  change simple C.rat C.π.cast (x-y) b+simple C.rat C.π.cast y b=_
  rw [←simple_add_left,sub_plus]
  rfl

private theorem pos_cat (u w : Word) (pu : Positive u) (pw : Positive w) : Positive (u++w) :=
  fun a ha => (List.mem_append.mp ha).elim (pu a) (pw a)

/-- Remove the common prefix at the level of the actual coaction, retaining
the residual difference as a homogeneous coinvariant. -/
theorem primitive_residual (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    {U I J : Word} (pu : Positive U) (pi : Positive I) (pj : Positive J) (ni : I≠[]) (nj : J≠[])
    (ti : ∀ l t, I=l++t → l≠[] → t≠[] → V.hidden t)
    (tj : ∀ l t, J=l++t → l≠[] → t≠[] → V.hidden t)
    {c : K} (linked : e (U++I)=scale c (e (U++J))) :
    C.Primitive (V.descended h spans) (V.val I-C.scalar c*V.val J) := by
  let G := V.grading h
  have ps := pos_cat U I pu pi
  have pt := pos_cat U J pu pj
  have act := V.realization.reflect_proportional ps pt linked
  rw [V.scale_val] at act
  have co : CoactionSupport.deconcat G.tensor [] (U++I)=C.tensorAct c
      (CoactionSupport.deconcat G.tensor [] (U++J)) := by
    rw [←V.descended_index h spans rel _ ps,←V.descended_index h spans rel _ pt,act]
    exact V.descended_linear h spans rel _ (constant_rational C.A C.one C.domain c) _
  have cut := CoactionSupport.residual_coinvariance_of_cancel
    (tensor_cancel_common C.rat C.π.cast) G (C.tensorAct c) (map_add _ _)
    (C.projection_act h c) (V.transport h c) U I J pu pi pj ni nj ti tj co U [] (List.append_nil _).symm
  simp only [List.nil_append] at cut
  change V.descended h spans (V.val I-C.scalar c*V.val J)=C.tensor (V.val I-C.scalar c*V.val J) 1
  have lin : V.descended h spans (C.scalar c*V.val J)=C.tensorAct c (V.descended h spans (V.val J)) :=
    V.descended_linear h spans rel (C.scalar c) (constant_rational C.A C.one C.domain c) _
  rw [V.desc_sub h spans rel,lin,
    V.val_positive pi,V.val_positive pj,V.descended_index h spans rel _ pi,V.descended_index h spans rel _ pj,
    simple_sub,←V.val_positive pi,←V.val_positive pj]
  have empty : (V.grading h).tensor I []=C.tensor (V.val I) 1 := by
    change C.tensor _ (C.π.cast (V.realization.val []))=_
    rw [V.empty,C.π.one]
  have empty' : C.tensorAct c ((V.grading h).tensor J [])=C.tensor (C.scalar c*V.val J) 1 := by
    change C.tensor (C.scalar c*V.val J) (C.π.cast (V.realization.val []))=_
    rw [V.empty,C.π.one]
  exact cut.trans (by change (V.grading h).tensor I [] - C.tensorAct c ((V.grading h).tensor J []) = _; rw [empty,empty'])

private theorem pos_ends {q : Word} (p : Positive q) {u v : Word} (e : q=u++v) :
    Positive u ∧ Positive v :=
  ⟨fun a h => p a (e ▸ List.mem_append_left v h),fun a h => p a (e ▸ List.mem_append_right u h)⟩

private theorem reg_orientation (C : Context K) {F G : Series K} (c : K) (hc : c≠0)
    (eq : G=scale c F) : ∃ d : K, d≠0 ∧ F=scale d G := by
  let d := FieldMoments.powK c (C.A.elems.length-2)
  have inv : d*c=1 := by
    rw [mul_comm]; change FieldMoments.powK c (C.A.elems.length-2+1)=1
    rw [show C.A.elems.length-2+1=C.A.elems.length-1 by have := C.large;omega]
    exact FieldMoments.fermat C.A C.one C.domain hc
  refine ⟨d,fun e => C.one (inv.symm.trans (by rw [e,zero_mul])),?_⟩
  apply Series.ext; funext i
  rw [eq]
  change F.coeff i=d*(c*F.coeff i)
  rw [←mul_assoc,inv,mul_comm (1:K),mul_one]

/-- The series in the period-line conclusion is the actual, normalized
difference of the two evaluations. -/
theorem residual_period (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans))
    {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f)
    (tails : ∀ {w u t}, Positive w → V.hidden w → w=u++t → t≠[] → V.hidden t)
    {U : Word} {a b : Nat} {E F : Word} (eh : V.hidden E) (fh : V.hidden F)
    (link : Linked e (U++a::E) (U++b::F)) :
    ∃ c : K, c≠0 ∧ Carlitz.Analytic.Jets.PeriodLine C.A.elems.length (a::E).sum
      (e (a::E)-Carlitz.monomial 0 c*e (b::F)) := by
  let I := a::E
  let J := b::F
  let cuts := V.cuts_of_relations h spans rel tails
  have p₁ := pos_ends link.2.2.1 (show U++a::E=U++I from rfl)
  have p₂ := pos_ends link.2.2.2.1 (show U++b::F=U++J from rfl)
  have extract {s : Nat} {t : Word} (pw : Positive (s::t)) (hh : V.hidden t) :
      ∀ l v, s::t=l++v → l≠[] → v≠[] → V.hidden v := by
    intro l v eq nl nv
    cases l with
    | nil => exact False.elim (nl rfl)
    | cons x l => exact tails (fun a ha => pw a (List.mem_cons_of_mem _ ha)) hh (List.cons.inj eq).2 nv
  have oriented : Ordered e (U++I) (U++J) := by
    rcases link.2.2.2.2 with z|⟨c,hc,he⟩
    · exact z
    · exact reg_orientation C c hc he
  obtain ⟨c,hc,he⟩ := oriented
  have prim := V.primitive_residual h spans rel p₁.1 p₁.2 p₂.2 (by simp [I]) (by simp [J])
    (extract p₁.2 eh) (extract p₂.2 fh) he
  have wt : I.sum=J.sum := by
    have full := cuts.weight link
    have cs (u v : Word) : (u++v).sum=u.sum+v.sum := by
      induction u with
      | nil => simp
      | cons x u ih => simp [ih,Nat.add_assoc]
    rw [cs,cs] at full
    exact Nat.add_left_cancel full
  have wc : Weight C.A C.one C.domain 0 (C.scalar c).val := by
    obtain ⟨u,v,nv,hu,hv,eq⟩ := constant_rational C.A C.one C.domain c
    change Weight _ _ _ 0 (constantValue C.A C.one C.domain c).val
    rw [←eq]; exact Weight.rational nv hu hv
  have wr : Weight C.A C.one C.domain I.sum (C.scalar c*V.val J).val := by
    have hx := Weight.mul wc (V.val_weight J)
    simpa only [Nat.zero_add,←wt] using hx
  have wx : Weight C.A C.one C.domain I.sum (V.val I-C.scalar c*V.val J).val :=
    Weight.add (V.val_weight I) (Weight.neg wr)
  have algebraic := V.primitive_period h spans rel gen _ wx prim
  refine ⟨c,hc,C.analytic_period hp size _ _ _ ?_ algebraic⟩
  have embed_value (w : Word) (pw : Positive w) : (V.val w).val=embed C.one C.domain (e w) := by
    rw [V.val_positive pw,←V.faithful_val,V.realization.val_eq w pw,V.into_series]
  change plus C.domain (V.val I).val (opp C.domain (times C.domain (C.scalar c).val (V.val J).val))=
    embed C.one C.domain (e I-Carlitz.monomial 0 c*e J)
  rw [embed_value _ p₁.2,embed_value _ p₂.2]
  change plus C.domain _ (opp C.domain (times C.domain (embed C.one C.domain (Carlitz.monomial 0 c)) _))=_
  rw [mul_embed,sub_eq_add_neg,←add_embed]
  rfl

end Indexed

/-- ResidualPeriodLine for the actual Carlitz realization, with the common
prefix removed by the coaction argument. -/
theorem carlitz_residual_period {p f : Nat} (C : Context K) (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h) (gen : Indexed.GeneratorLaw (C:=C) (C.carlitz.descended h spans))
    (tails : ∀ {w u t}, Positive w → C.carlitz.hidden w → w=u++t → t≠[] → C.carlitz.hidden t) :
    ResidualPeriodLine (C.carlitz.cuts_of_relations h spans rel tails) := by
  intro u a b E F _ _ _ _ eHidden fHidden link
  exact C.carlitz.residual_period h spans rel gen hp size tails eHidden.2 fHidden.2 link

end MZV.ValueAlgebra.Context
