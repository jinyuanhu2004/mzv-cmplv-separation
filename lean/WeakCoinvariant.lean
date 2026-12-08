import ReducedCuts
import WordConvolution

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing WordCuts Joint FiniteFieldAverage BalancedTensor Carlitz.Stuffle WordConvolution
variable {K : Type u} [CutoffRing K] {C : Context K} {e : Evaluation K}
private local instance : Std.Associative (fun x y : C.Z => x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : C.Z => x+y) := ⟨add_comm⟩
private local instance : Std.Associative (fun x y : C.T => x+y) := ⟨tensor_add_assoc C.rat C.π.cast⟩
private local instance : Std.Commutative (fun x y : C.T => x+y) := ⟨tensor_add_comm C.rat C.π.cast⟩

namespace Indexed
variable (V : C.Indexed e)

noncomputable def alpha := inverse V.val
noncomputable def mixed (P T : Word) : C.Z := cutSum (fun l r => V.alpha l*V.val (r++T)) P
def Initial (L P : Word) := ∃ r, P=L++r

private theorem val_nil : V.val []=1 := V.empty

theorem alpha_weight (w : Word) : Weight C.A C.one C.domain w.sum (V.alpha w).val := by
  by_cases nil : w=[]
  · subst w; rw [alpha,inv_nil]; exact Weight.rational _ one_poly one_poly
  · rw [alpha,inverse,if_neg nil]
    apply Weight.neg
    apply before_property (P:=fun z : C.Z => Weight C.A C.one C.domain w.sum z.val) _ _
      (Weight.zero _) (fun hx hy => Weight.add hx hy)
    intro l r eq ne
    have shorter : l.length<w.length := by rw [eq,List.length_append]; have := List.length_pos_iff.mpr ne; omega
    have hl := alpha_weight l
    have hr := V.val_weight r
    change Weight C.A C.one C.domain w.sum (V.alpha l*V.val r).val
    rw [show w.sum=l.sum+r.sum by rw [eq,WordConvolution.sum_append]]
    exact Weight.mul hl hr
termination_by w.length

theorem mixed_weight (P T : Word) : Weight C.A C.one C.domain (P.sum+T.sum) (V.mixed P T).val := by
  apply cut_property P _ (fun x : C.Z => Weight C.A C.one C.domain (P.sum+T.sum) x.val)
    (fun hx hy => Weight.add hx hy)
  intro l r eq
  have wt : P.sum+T.sum=l.sum+(r++T).sum := by simp [eq,WordConvolution.sum_append,Nat.add_assoc]
  rw [wt]; exact Weight.mul (V.alpha_weight _) (V.val_weight _)

theorem period_action (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) {n : Nat} {r : C.Z} (per : C.PeriodPower n r)
    (y : C.Z) : V.descended h spans (r*y)=mapLeft C.π.cast (C.leftMul r) (V.descended h spans y) := by
  let Δ := V.descended h spans
  let M := fun r => mapLeft C.π.cast (C.leftMul r)
  have idM (t : C.T) : M 1 t=t := by
    apply induction_simple C.rat C.π.cast (P:=fun t => M 1 t=t) rfl _ t
    intro a b u ih; change mapLeft _ _ (_+_)=_
    rw [map_add,map_simple]; change C.tensor (1*a) b+M 1 u=_; rw [one_mul,ih]; rfl
  have compose (a b : C.Z) (t : C.T) : M (a*b) t=M a (M b t) := by
    apply induction_simple C.rat C.π.cast (P:=fun t => M (a*b) t=M a (M b t)) rfl _ t
    intro x c u ih
    change mapLeft _ _ (_+_)=mapLeft _ _ (mapLeft _ _ (_+_))
    rw [map_add,map_add,map_add,map_simple,map_simple,map_simple]
    change C.tensor ((a*b)*x) c+M (a*b) u=C.tensor (a*(b*x)) c+M a (M b u)
    rw [mul_assoc,ih]
  have power (j : Nat) (x : C.Z) : Δ (FieldMoments.powK C.generator j*x)=M (FieldMoments.powK C.generator j) (Δ x) := by
    induction j with
    | zero => change Δ (1*x)=M 1 (Δ x);rw [one_mul,idM]
    | succ j ih =>
      change Δ ((C.generator*FieldMoments.powK C.generator j)*x)=M (C.generator*_) (Δ x)
      rw [mul_assoc,compose]; exact (gen _).trans (congrArg (M C.generator) ih)
  rcases per with rfl|⟨_,s,rs,rfl⟩
  · exact V.descended_linear h spans rel _ C.scalar_field.zero y
  · change Δ ((_ * _)*y)=M (_*_) (Δ y)
    rw [mul_assoc,compose]
    exact (V.descended_linear h spans rel _ rs _).trans (congrArg (M s) (power _ _))

/-- The signed mixed sum is a coinvariant if all preceding inverse prefix
values are periods, the whole class vanishes and each proper tail is hidden. -/
theorem mixed_primitive (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) {P : Word} {a : Nat} {T : Word}
    (pp : Positive P) (pt : Positive (a::T)) (whole : V.hidden (P++a::T))
    (proper : ∀ u v, a::T=u++v → u≠[] → v≠[] → V.hidden v)
    (prior : ∀ l, Initial l P → C.PeriodPower l.sum (V.alpha l)) :
    C.Primitive (V.descended h spans) (V.mixed P (a::T)) := by
  let Δ := V.descended h spans
  let M := fun r => mapLeft C.π.cast (C.leftMul r)
  let k := fun l r => C.tensor (V.val l) (C.π.cast (V.val r))
  have dc {w : Word} (pw : Positive w) : Δ (V.val w)=cutSum k w := by
    have eq := V.descended_index h spans rel w pw
    rw [←V.val_positive pw] at eq
    exact eq.trans (by simpa using (as_deconcat k [] w).symm)
  let F := fun (l m t : Word) => C.tensor (V.alpha l*V.val m) (C.π.cast (V.val t))
  have distribute (l r : Word) (e : P=l++r) :
      Δ (V.alpha l*V.val (r++a::T))=cutSum (F l) (r++a::T) := by
    have pr : Positive (r++a::T) := fun i hi => (List.mem_append.mp hi).elim
      (fun hr => pp i (e ▸ List.mem_append_right _ hr)) (pt i)
    have eq : Δ (V.alpha l*V.val (r++a::T))=M (V.alpha l) (Δ (V.val (r++a::T))) :=
      V.period_action h spans rel gen (prior _ ⟨_,e⟩) _
    rw [eq,dc pr]; exact cut_preserve (M (V.alpha l)) (map_add _ _) k _
  change Δ (cutSum (fun l r => V.alpha l*V.val (r++a::T)) P)=_
  rw [cut_preserve Δ (V.descended_add h spans rel),cut_agree P _ _ distribute]
  have split (l r : Word) := cut_append r a T (F l)
  simp only [split]
  rw [cut_add,three_cuts P (fun l m v => F l m (v++a::T)),interchange P T (fun l r u s => F l (r++a::u) s)]
  have linear (v : C.Bar) := cut_preserve (fun x => C.tensor x v) (fun x y => simple_add_left C.rat C.π.cast x y v)
  have first : cutSum (fun v s => cutSum (fun l m => F l m (s++a::T)) v) P=0 := by
    have collapse (v s : Word) : cutSum (fun l m => F l m (s++a::T)) v=
        (if v=[] then C.tensor 1 (C.π.cast (V.val (s++a::T))) else 0) := by
      let b := C.π.cast (V.val (s++a::T))
      have eq : cutSum (fun l m => F l m (s++a::T)) v=C.tensor (convolution V.alpha V.val v) b :=
        (linear b (fun l m => V.alpha l*V.val m) v).symm
      rw [eq,show convolution V.alpha V.val v=if v=[] then 1 else 0 from inv_convolution _ V.val_nil v]
      split
      · rfl
      · exact simple_left_zero ..
    simp only [collapse,cut_initial (add_zero_tensor C.rat C.π.cast)]
    change C.tensor 1 (C.π.cast (V.val (P++a::T)))=0
    rw [show C.π.cast (V.val (P++a::T))=0 from whole]; exact simple_right_zero ..
  rw [first,zero_add_tensor]
  have last (u s : Word) (sp : T=u++s) :
      cutSum (fun l r => F l (r++a::u) s) P =
        if s=[] then C.tensor (V.mixed P (a::u)) 1 else 0 := by
    have eq : cutSum (fun l r => F l (r++a::u) s) P=C.tensor (V.mixed P (a::u)) (C.π.cast (V.val s)) :=
      (linear _ (fun l r => V.alpha l*V.val (r++a::u)) P).symm
    rw [eq]; split
    · rename_i nil; rw [nil,V.val_nil,C.π.one]
    · rename_i ne
      have hid := proper (a::u) s (congrArg (List.cons a) sp) (by simp) ne
      rw [show C.π.cast (V.val s)=0 from hid]; exact simple_right_zero ..
  rw [cut_agree T _ _ last,cut_terminal (zero_add_tensor C.rat C.π.cast)]

theorem alpha_snoc (P : Word) (a : Nat) : V.alpha (P++[a])= -V.mixed P [a] := by
  have z := inv_convolution V.val V.val_nil (P++[a])
  rw [if_neg (by simp)] at z
  change cutSum (fun l r => V.alpha l*V.val r) (P++[a])=0 at z
  rw [cut_append P a []] at z
  change V.mixed P [a]+V.alpha (P++[a])*V.val []=0 at z
  rw [V.val_nil,mul_one] at z; exact neg_unique ((add_comm ..).trans z)

theorem primitive_neg (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    {x : C.Z} (p : C.Primitive (V.descended h spans) x) : C.Primitive (V.descended h spans) (-x) := by
  let Δ := V.descended h spans
  have minus (a : C.Z) : (-1)*a= -a := (neg_mul ..).trans (congrArg Neg.neg (one_mul _))
  have eq := V.descended_linear h spans rel (-1) (C.scalar_field.neg C.scalar_field.one) x
  change Δ _=mapLeft _ _ (Δ x) at eq
  change Δ x=C.tensor x 1 at p
  rw [p,minus] at eq
  change Δ (-x)=C.tensor ((-1)*x) 1 at eq
  rwa [minus] at eq

/-- Every signed weak prefix value is a period, provided all its nonempty
initial segments have zero class. Induction uses the mixed coinvariant
with a singleton at the final letter. -/
theorem prefix_inverse_period (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) (P : Word) (pp : Positive P)
    (hidden : ∀ l, Initial l P → l≠[] → V.hidden l) : C.PeriodPower P.sum (V.alpha P) := by
  by_cases hn : P=[]
  · subst P; rw [alpha,inv_nil]
    exact Or.inr ⟨Nat.dvd_zero _,1,C.scalar_field.one,by change (1:C.Z)=1*FieldMoments.powK C.generator (0/_); rw [Nat.zero_div,FieldMoments.powK,mul_one]⟩
  obtain ⟨u,a,ea⟩ : ∃ (u : Word) (a : Nat), P=u++[a] := by
    cases er : P.reverse with
    | nil => exact False.elim (hn (by simpa using congrArg List.reverse er))
    | cons a u => exact ⟨u.reverse,a,by simpa using congrArg List.reverse er⟩
  have pu : Positive u := fun b hb => pp b (ea ▸ List.mem_append_left _ hb)
  have pa : Positive [a] := fun b hb => pp b (ea ▸ List.mem_append_right _ hb)
  have all (l : Word) (il : Initial l u) : C.PeriodPower l.sum (V.alpha l) := by
    obtain ⟨r,er⟩ := il
    have shorter : l.length<P.length := by rw [ea,er];simp
    have ps : Positive l := fun b hb => pu b (er ▸ List.mem_append_left _ hb)
    exact prefix_inverse_period h spans rel gen l ps (fun v ⟨s,es⟩ ne =>
      hidden v ⟨s++r++[a],by simp [ea,er,es,List.append_assoc]⟩ ne)
  have wh := hidden P ⟨[],(List.append_nil _).symm⟩ hn
  have mix := V.mixed_primitive h spans rel gen pu pa (ea ▸ wh)
    (fun u v eq nu nv => by have ll := congrArg List.length eq; rw [List.length_append] at ll
                            have := List.length_pos_iff.mpr nu; have := List.length_pos_iff.mpr nv; simp at ll; omega) all
  have ip := V.primitive_neg h spans rel mix
  rw [←V.alpha_snoc,←ea] at ip
  exact V.primitive_period h spans rel gen _ (V.alpha_weight P) ip
termination_by P.length

theorem shortest_mixed_period (h : C.Direct) (spans : V.spans) (rel : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans)) {P : Word} {a : Nat} {T : Word}
    (pp : Positive P) (pt : Positive (a::T)) (short : Carlitz.ShortestPrefix V.hidden P (a::T))
    (proper : ∀ u v, a::T=u++v → u≠[] → v≠[] → V.hidden v) :
    C.PeriodPower (P.sum+(a::T).sum) (V.mixed P (a::T)) := by
  have prior (l : Word) (il : Initial l P) : C.PeriodPower l.sum (V.alpha l) := by
    obtain ⟨r,eq⟩ := il
    have pl : Positive l := fun b hb => pp b (eq ▸ List.mem_append_left _ hb)
    apply V.prefix_inverse_period h spans rel gen l pl
    intro v iv ne
    obtain ⟨s,es⟩ := iv
    exact V.shortest_prefix_initial_segments h spans rel gen pp pt short
      (R:=s++r) (by rw [eq,es,List.append_assoc]) ne
  exact V.primitive_period h spans rel gen _ (V.mixed_weight P (a::T))
    (V.mixed_primitive h spans rel gen pp pt short.1 proper prior)

end Indexed
end MZV.ValueAlgebra.Context
