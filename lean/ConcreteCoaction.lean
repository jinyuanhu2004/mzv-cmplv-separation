import TensorDetection
import PrefixCoinvariance

/-! The tensor space Z ⊗_{K(x)} Z/(ζ_A(q−1)) of Mishiba and Tsui, modeled by
finite sums with the actual rational balancing relations. -/
namespace MZV.ValueAlgebra
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage

variable {K : Type u} [CutoffRing K]

structure Context (K : Type u) [CutoffRing K] where
  A : Alphabet K
  one : (1:K)≠0
  domain : DomainLaw K
  large : 1<A.elems.length

namespace Context
variable (C : Context K)
def Z := Algebra C.A C.domain
def Bar := Reduced C.A C.one C.domain C.large
instance : CutoffRing C.Z := algebraRing C.A C.one C.domain
instance : CutoffRing C.Bar := reducedRing C.A C.one C.domain C.large

def π : ScalarMap C.Z C.Bar where
  cast := reduce C.A C.one C.domain C.large
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul _ _ := rfl

def rat (x : C.Z) := IsRational C.domain x.val

theorem scalar_field : ScalarField C.rat where
  zero := rational_zero C.one C.domain
  one := rational_one C.one C.domain
  add ha hb := rational_add C.domain ha hb
  neg ha := rational_neg C.domain ha
  mul ha hb := rational_mul C.domain ha hb
  inverse := by
    intro a ra ha
    obtain ⟨b,rb,e⟩ := rational_inverse C.A C.one C.domain a ra ha
    exact ⟨b,rb,Subtype.ext e⟩

abbrev T := Tensor C.rat C.π.cast
def tensor := simple C.rat C.π.cast

theorem detect {a : C.Z} (ha : a≠0) {s t : C.Bar} (h : C.tensor a s=C.tensor a t) : s=t :=
  simple_injective C.scalar_field C.π (algebra_domain C.A C.one C.domain) ha h

theorem tensor_zero_iff {a : C.Z} (ha : a≠0) (s : C.Bar) : C.tensor a s=0 ↔ s=0 := by
  have hz : C.tensor a 0=0 := simple_right_zero .. 
  exact ⟨fun h => C.detect ha (h.trans hz.symm),fun h => h ▸ hz⟩

def leftMul (r : C.Z) : MapLeft C.rat where
  f a := r*a
  zero := mul_zero _
  add _ _ := mul_add .. 
  linear c _ x := by rw [←mul_assoc,mul_comm r c,mul_assoc]

def scalar (c : K) : C.Z := constantValue C.A C.one C.domain c
def tensorAct (c : K) (x : C.T) := mapLeft C.π.cast (C.leftMul (C.scalar c)) x

theorem tensorAct_regular (c : K) (hc : c≠0) (x : C.T) : C.tensorAct c x=0 ↔ x=0 := by
  have nc : C.scalar c≠0 := by
    intro h
    have e : Carlitz.monomial 0 c=(0:Series K) := embed_injective C.one C.domain (congrArg Subtype.val h)
    exact hc (congrArg (fun s : Series K => s.coeff 0) e)
  obtain ⟨s,_,eq⟩ := C.scalar_field.inverse (constant_rational C.A C.one C.domain c) nc
  change s*C.scalar c=1 at eq
  have inv (a : C.Z) : (C.leftMul s).f ((C.leftMul (C.scalar c)).f a)=a := by
    change s*(C.scalar c*a)=a
    rw [←mul_assoc,eq,mul_comm (1:C.Z),mul_one]
  constructor
  · intro h
    have e := map_inverse C.π.cast _ _ inv x
    change mapLeft C.π.cast (C.leftMul s) (C.tensorAct c x)=x at e
    rw [h] at e
    exact e.symm
  · rintro rfl; rfl

def Direct := WeightDirect C.A C.one C.domain

noncomputable def weightMap (h : C.Direct) (n : Nat) : MapLeft C.rat where
  f := projection C.A C.one C.domain n
  zero := by
    have e := projection_homogeneous C.A C.one C.domain h (0:C.Z) (Weight.zero 0) n
    by_cases eq : 0=n <;> simpa only [eq,if_true,if_false] using e
  add x y := projection_add C.A C.one C.domain h n x y
  linear r hr x := projection_rational C.A C.one C.domain h n r x hr

noncomputable def tensorProjection (h : C.Direct) (n : Nat) : C.T → C.T :=
  mapLeft C.π.cast (C.weightMap h n)

theorem projection_act (h : C.Direct) (c : K) (n : Nat) (x : C.T) :
    C.tensorProjection h n (C.tensorAct c x)=C.tensorAct c (C.tensorProjection h n x) :=
  maps_commute _ _ _ (fun a => (C.weightMap h n).linear (C.scalar c)
    (constant_rational C.A C.one C.domain c) a) x

/-- A zero letter is erased outside the intended positive-word domain. This
extends the grading data to all lists without changing any positive word. -/
def clean (w : Word) := w.filter (fun s => decide (0<s))

theorem clean_positive (w : Word) : Positive (clean w) := by
  intro s hs; exact of_decide_eq_true (List.mem_filter.mp hs).2

theorem clean_eq {w : Word} (pw : Positive w) : clean w=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := pw a (List.mem_cons_self ..)
    simp only [clean,List.filter_cons,decide_eq_true ha,if_true]
    exact congrArg (List.cons a) (ih (fun t ht => pw t (List.mem_cons_of_mem a ht)))

theorem clean_sum (w : Word) : (clean w).sum=w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a=0
    · subst a; simp only [clean,List.filter_cons,List.sum_cons,Nat.zero_add,decide_false,if_false] at *; exact ih
    · have ha : 0<a := by omega
      simpa only [clean,List.filter_cons,decide_eq_true ha,if_true,List.sum_cons] using congrArg (a+·) ih

/-- Only weight and nonvanishing of the left evaluated factor enter the
tensor projections. The right factor is the actual principal quotient. -/
structure Indexed (e : Evaluation K) where
  realization : ValueRealization e C.Z (Ambient K C.domain)
  faithful_val : ∀ x, realization.includeZ x=x.val
  into_series : ∀ x, realization.includeSeries x=embed C.one C.domain x
  weight : ∀ w, Positive w → Weight C.A C.one C.domain w.sum (realization.val w).val
  nonzero : ∀ w, Positive w → realization.val w≠0
  scale_val : ∀ c x, realization.actZ c x=C.scalar c*x
  empty : realization.val []=1

variable {C}
namespace Indexed
variable {e : Evaluation K} (V : C.Indexed e)
noncomputable def val (w : Word) : C.Z := V.realization.val (clean w)
def hidden (w : Word) : Prop := C.π.cast (V.val w)=0

theorem val_positive {w : Word} (pw : Positive w) : V.val w=V.realization.val w := by rw [val,clean_eq pw]
theorem val_nz (w : Word) : V.val w≠0 := V.nonzero _ (clean_positive w)
theorem val_weight (w : Word) : Weight C.A C.one C.domain w.sum (V.val w).val := by
  rw [←clean_sum w]; exact V.weight _ (clean_positive w)

noncomputable def grading (h : C.Direct) : CoactionSupport.Grading C.T V.hidden where
  tensor u w := C.tensor (V.val u) (C.π.cast (V.val w))
  proj := C.tensorProjection h
  proj_add n := map_add _ (C.weightMap h n)
  own u w := by
    rw [tensorProjection,tensor,map_simple]
    change C.tensor (projection _ _ _ _ (V.val u)) _=_
    rw [projection_homogeneous C.A C.one C.domain h _ (V.val_weight u),if_pos rfl]
    rfl
  other n u w ne := by
    rw [tensorProjection,tensor,map_simple]
    change C.tensor (projection _ _ _ _ (V.val u)) _=_
    rw [projection_homogeneous C.A C.one C.domain h _ (V.val_weight u),if_neg (Ne.symm ne)]
    exact simple_left_zero .. 
  tensor_zero u w := C.tensor_zero_iff (V.val_nz u) _
  zero_add x := zero_add_tensor _ _ x
  add_zero x := add_zero_tensor _ _ x

theorem unit_visible (h : C.Direct) : ¬V.hidden [] := by
  change C.π.cast (V.realization.val []) ≠ 0
  rw [V.empty]
  exact unit_survives C.A C.one C.domain C.large h

/-- With the actual coaction formula on positive indices, the weight
projection, scalar regularity and terminal unit are the theorems above. -/
noncomputable def cuts (h : C.Direct) (Δ : C.Z → C.T)
    (linear : ∀ c x, Δ (C.scalar c*x)=C.tensorAct c (Δ x))
    (expand : ∀ w, Positive w → Δ (V.realization.val w)=CoactionSupport.deconcat (V.grading h).tensor [] w)
    (tails : ∀ {w u t}, Positive w → V.hidden w → w=u++t → t≠[] → V.hidden t) : CutData e :=
  CutData.ofValueAlgebra V.realization (V.grading h) Δ C.tensorAct
    (fun c x => (congrArg Δ (V.scale_val c x)).trans (linear c x))
    (C.projection_act h) C.tensorAct_regular expand (V.unit_visible h) tails

/-- A tensor relation at one nonzero left prefix implies that relation at
every left prefix, with the same scalar. -/
theorem transport (h : C.Direct) (c : K) (l u s t : Word)
    (rel : (V.grading h).tensor l s=C.tensorAct c ((V.grading h).tensor l t)) :
    (V.grading h).tensor u s=C.tensorAct c ((V.grading h).tensor u t) := by
  have balanced (w : Word) : C.tensorAct c ((V.grading h).tensor w t) =
      C.tensor (V.val w) (C.π.cast (C.scalar c)*C.π.cast (V.val t)) :=
    Quotient.sound (s:=BalancedTensor.setoid C.rat C.π.cast)
      (.balance (C.scalar c) (constant_rational C.A C.one C.domain c) _ _)
  have er := C.detect (V.val_nz l) (rel.trans (balanced l))
  rw [balanced u]
  exact congrArg (C.tensor (V.val u)) er

end Indexed
variable (C)

noncomputable def thakur (growth : DegreeGrowth C.A C.one C.domain) : C.Indexed (zeta C.A) where
  realization := thakur_realization C.A C.one C.domain
  faithful_val _ := rfl
  into_series _ := rfl
  weight w pw := by
    have hv : ((thakur_realization C.A C.one C.domain).val w).val=embed C.one C.domain (zeta C.A w) :=
      (thakur_realization C.A C.one C.domain).val_eq w pw
    rw [hv]; exact Weight.mz w pw
  nonzero w pw := by
    intro zero
    have eq := congrArg Subtype.val zero
    have hv : ((thakur_realization C.A C.one C.domain).val w).val=embed C.one C.domain (zeta C.A w) :=
      (thakur_realization C.A C.one C.domain).val_eq w pw
    have z : zeta C.A w=0 := embed_injective C.one C.domain (hv.symm.trans eq)
    by_cases ew : w=[]
    · subst w; exact seriesOne C.one z
    · exact (zeta_order C.A C.one C.domain growth w ew pw).2 (congrArg (fun s : Series K => s.coeff _) z)
  scale_val c x := Subtype.ext (act_constant_times C.A C.one C.domain c x.val)
  empty := by
    apply Subtype.ext
    exact (thakur_realization C.A C.one C.domain).val_eq [] (by simp [Positive])

noncomputable def carlitz : C.Indexed (Carlitz.li (K:=K) C.A.elems.length) where
  realization := carlitz_realization C.A C.one C.domain
  faithful_val _ := rfl
  into_series _ := rfl
  weight w pw := by
    have hv : ((carlitz_realization C.A C.one C.domain).val w).val=
        embed C.one C.domain (Carlitz.li C.A.elems.length w) :=
      (carlitz_realization C.A C.one C.domain).val_eq w pw
    rw [hv]; exact Weight.cm w pw
  nonzero w pw := by
    intro zero
    have eq := congrArg Subtype.val zero
    have hv : ((carlitz_realization C.A C.one C.domain).val w).val=
        embed C.one C.domain (Carlitz.li C.A.elems.length w) :=
      (carlitz_realization C.A C.one C.domain).val_eq w pw
    have z : Carlitz.li (K:=K) C.A.elems.length w=0 := embed_injective C.one C.domain (hv.symm.trans eq)
    have qpos : 0<C.A.elems.length := Nat.lt_trans (by decide) C.large
    exact (Carlitz.li_hasXOrder qpos C.one C.domain w pw).2 (congrArg (fun s : Series K => s.coeff _) z)
  scale_val c x := Subtype.ext (act_constant_times C.A C.one C.domain c x.val)
  empty := by
    apply Subtype.ext
    exact (carlitz_realization C.A C.one C.domain).val_eq [] (by simp [Positive])

end Context
end MZV.ValueAlgebra
