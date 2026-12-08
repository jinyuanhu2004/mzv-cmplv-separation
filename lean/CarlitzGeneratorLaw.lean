import StuffleCoproduct
import CarlitzConcreteReduction

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor Carlitz Carlitz.Stuffle
variable {K : Type u} [CutoffRing K] (C : Context K)

private local instance : Std.Associative (fun x y : C.T => x+y) := ⟨tensor_add_assoc C.rat C.π.cast⟩
private local instance : Std.Commutative (fun x y : C.T => x+y) := ⟨tensor_add_comm C.rat C.π.cast⟩

theorem value_stuffle {c : Nat} (hc : 0<c) {w : Word} (pw : Positive w) :
    C.carlitz.val [c]*C.carlitz.val w=summap C.carlitz.val (insert c w) := by
  let V := C.carlitz
  let ev := li (K:=K) C.A.elems.length
  have embed_sum (l : List Word) (h : ∀ v∈l, Positive v) :
      (summap V.val l).val=embed C.one C.domain (summap ev l) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change plus C.domain (V.val a).val (summap V.val l).val=embed C.one C.domain (ev a+summap ev l)
      rw [V.word_embedding (h a (List.mem_cons_self ..)),ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),add_embed]
  apply Subtype.ext
  change times C.domain (V.val [c]).val (V.val w).val=_
  rw [V.word_embedding (show Positive [c] by simpa [Positive] using hc),V.word_embedding pw,mul_embed,
    li_product (Nat.lt_trans (by decide) C.large) hc C.one C.domain w pw]
  exact (embed_sum _ (positive_insert hc w pw)).symm

private theorem generator_carlitz {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f) :
    C.generator=C.carlitz.val [C.A.elems.length-1] := by
  have pos : Positive [C.A.elems.length-1] := by simp [Positive]; have := C.large; omega
  exact Subtype.ext ((generator_li C hp size).trans (C.carlitz.word_embedding pos).symm)

private theorem deconcat_sum (h : C.Direct) (w : Word) :
    CoactionSupport.deconcat (C.carlitz.grading h).tensor [] w=cutSum (C.carlitz.grading h).tensor w := by
  simpa using (as_deconcat (C.carlitz.grading h).tensor [] w).symm

private theorem word_law {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (spans : C.carlitz.spans) (rel : C.carlitz.preserves h)
    (w : Word) (pw : Positive w) :
    C.carlitz.descended h spans (C.generator*C.carlitz.val w)=
      mapLeft C.π.cast (C.leftMul C.generator) (C.carlitz.descended h spans (C.carlitz.val w)) := by
  let V := C.carlitz
  let Δ := V.descended h spans
  let M := mapLeft C.π.cast (C.leftMul C.generator)
  let k := (V.grading h).tensor
  let c := C.A.elems.length-1
  have hc : 0<c := by have := C.large; dsimp [c]; omega
  have ge : C.generator=V.val [c] := C.generator_carlitz hp size
  have gz : C.π.cast C.generator=0 := PrincipalQuotient.proj_generator C.generator
  have dz : Δ 0=0 := V.descended_value h spans rel []
  have dw {u : Word} (pu : Positive u) : Δ (V.val u)=cutSum k u :=
    (congrArg Δ (V.val_positive pu)).trans ((V.descended_index h spans rel u pu).trans (C.deconcat_sum h u))
  change Δ (C.generator*V.val w)=M (Δ (V.val w))
  rw [ge,C.value_stuffle hc pw,sum_preserve Δ dz (V.descended_add h spans rel),
    sum_agree (insert c w) (fun v hv => dw (positive_insert hc w pw v hv)),
    insert_cuts (add_zero_tensor C.rat C.π.cast),dw pw,cut_preserve M (map_add _ _)]
  apply cut_agree
  intro l r split
  have pl : Positive l := fun i hi => pw i (split ▸ List.mem_append_left r hi)
  have pr : Positive r := fun i hi => pw i (split ▸ List.mem_append_right l hi)
  have left : summap (fun v => k v r) (insert c l)=C.tensor (C.generator*V.val l) (C.π.cast (V.val r)) := by
    rw [ge,C.value_stuffle hc pl]
    exact (sum_preserve (fun x => C.tensor x (C.π.cast (V.val r))) (simple_left_zero ..)
      (fun _ _ => simple_add_left ..) V.val _).symm
  have right : summap (k l) (insert c r)=0 := by
    have fz : C.tensor (V.val l) (C.π.cast 0)=0 := simple_right_zero ..
    have add (x y : C.Z) : C.tensor (V.val l) (C.π.cast (x+y))=
        C.tensor (V.val l) (C.π.cast x)+C.tensor (V.val l) (C.π.cast y) := by rw [C.π.add]; exact simple_add_right ..
    have eq := (sum_preserve (fun y => C.tensor (V.val l) (C.π.cast y)) fz add V.val (insert c r)).symm
    change summap (k l) (insert c r)=C.tensor (V.val l) (C.π.cast (summap V.val (insert c r))) at eq
    rw [eq,←C.value_stuffle hc pr,←ge,C.π.mul,gz,zero_mul]; exact simple_right_zero ..
  rw [left,right,add_zero_tensor]; rfl

/-- The generator obeys the multiplicative coaction law on every actual
Carlitz value. Only rational spanning and descent are used to extend the
proved harmonic product from individual indices to the entire algebra. -/
theorem carlitz_generator_law {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (spans : C.carlitz.spans) (rel : C.carlitz.preserves h) :
    Indexed.GeneratorLaw (C:=C) (C.carlitz.descended h spans) := by
  intro y
  obtain ⟨s,rfl⟩ := spans y
  let V := C.carlitz
  let Δ := V.descended h spans
  let M := mapLeft C.π.cast (C.leftMul C.generator)
  have dz : Δ 0=0 := V.descended_value h spans rel []
  induction s with
  | nil =>
    change Δ (C.generator*0)=M (Δ 0)
    rw [mul_zero,dz]; rfl
  | cons z s ih =>
    rcases z with ⟨r,w⟩
    change Δ (C.generator*(r.val*V.val w.val+V.value s))=M (Δ (r.val*V.val w.val+V.value s))
    change Δ (C.generator*V.value s)=M (Δ (V.value s)) at ih
    have da (x y : C.Z) : Δ (x+y)=Δ x+Δ y := V.descended_add h spans rel x y
    have dl (x : C.Z) : Δ (r.val*x)=mapLeft C.π.cast (C.leftMul r.val) (Δ x) :=
      V.descended_linear h spans rel _ r.property x
    have ma (x y : C.T) : M (x+y)=M x+M y := map_add _ _ _ _
    have swap (x : C.Z) : C.generator*(r.val*x)=r.val*(C.generator*x) := by
      rw [←mul_assoc,mul_comm C.generator r.val,mul_assoc]
    rw [mul_add,da,da,ma,ih,swap,dl,dl]
    have word : Δ (C.generator*V.val w.val)=M (Δ (V.val w.val)) := C.word_law hp size h spans rel _ w.property
    rw [word]
    congr 1
    exact maps_commute _ _ _ (fun x => (swap x).symm) _

theorem carlitz_separation_via_stuffle (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (spans : C.carlitz.spans)
    (rel : C.carlitz.preserves h)
    (family : ∀ {i n E}, Family p C.A.elems.length i n E → Analytic.Geometric.Eulerian K C.A.elems.length E)
    (estimates : GaugeEstimates C p) : Separation (li (K:=K) C.A.elems.length) :=
  C.carlitz_separation_from_estimates hp size h spans rel (C.carlitz_generator_law hp size h spans rel) family estimates

end MZV.ValueAlgebra.Context
