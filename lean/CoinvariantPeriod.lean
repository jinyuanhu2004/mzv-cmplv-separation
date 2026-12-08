import CoactionDescent
import TensorFlat
import PeriodComparison

namespace MZV.ValueAlgebra
open CutoffRing Joint WordCuts Thakur BalancedTensor
variable {K : Type u} [CutoffRing K]

private theorem empty_of_zero_sum (w : Word) (pw : Positive w) (eq : w.sum=0) : w=[] := by
  cases w with
  | nil => rfl
  | cons a w => have ha := pw a (List.mem_cons_self ..); simp only [List.sum_cons] at eq; omega

theorem rational_of_weight_zero (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {w : Nat} {x : Ambient K hd} (h : Weight A hOne hd w x) (eq : w=0) : IsRational hd x := by
  induction h with
  | zero i => exact rational_zero hOne hd
  | rational nv hu hv => exact ⟨_,_,nv,hu,hv,rfl⟩
  | mz w pw => obtain rfl := empty_of_zero_sum w pw eq; exact rational_one hOne hd
  | cm w pw => obtain rfl := empty_of_zero_sum w pw eq; exact rational_one hOne hd
  | add _ _ a b => exact rational_add hd (a eq) (b eq)
  | neg _ a => exact rational_neg hd (a eq)
  | mul _ _ a b => exact rational_mul hd (a (by omega)) (b (by omega))

namespace Context
variable {C : Context K} {e : Evaluation K}

def generator (C : Context K) : C.Z := zetaGenerator C.A C.one C.domain C.large
def Primitive (C : Context K) (Δ : C.Z → C.T) (x : C.Z) := Δ x=C.tensor x 1

def PeriodPower (C : Context K) (w : Nat) (x : C.Z) :=
  x=0 ∨ (C.A.elems.length-1)∣w ∧
    ∃ r : C.Z, C.rat r ∧ x=r*FieldMoments.powK C.generator (w/(C.A.elems.length-1))

private theorem regular_generator (C : Context K) (u : C.Z) (zero : C.generator*u=0) : u=0 :=
  Classical.byContradiction (fun ne => algebra_domain C.A C.one C.domain _ _
    (generator_nonzero C.A C.one C.domain C.large) ne zero)

namespace Indexed
variable (V : C.Indexed e)

private theorem degree_zero_word (h : C.Direct) (w : Word) (pw : Positive w) :
    C.tensorProjection h 0 (CoactionSupport.deconcat (V.grading h).tensor [] w)=
      C.tensor 1 (C.π.cast (V.val w)) := by
  have e := CoactionSupport.projected_cut (V.grading h) [] [] w (by simp [Positive]) pw
  change _ = C.tensor (V.val []) (C.π.cast (V.val w)) at e
  have unit : V.val []=1 := V.empty
  simpa only [unit] using e

/-- The left degree-zero component of the coaction is exactly 1 ⊗ x̄. -/
theorem degree_zero_component (h : C.Direct) (spans : V.spans) (relations : V.preserves h) (x : C.Z) :
    C.tensorProjection h 0 (V.descended h spans x)=C.tensor 1 (C.π.cast x) := by
  obtain ⟨s,rfl⟩ := spans x
  rw [V.descended_value h spans relations]
  induction s with
  | nil =>
    change 0=C.tensor 1 (C.π.cast 0)
    rw [C.π.zero]; exact (simple_right_zero ..).symm
  | cons z s ih =>
    rcases z with ⟨r,w⟩
    change C.tensorProjection h 0 (mapLeft _ (C.leftMul r.val)
      (CoactionSupport.deconcat (V.grading h).tensor [] w.val)+V.decomp h s)=
      C.tensor 1 (C.π.cast (r.val*V.val w.val+V.value s))
    rw [C.π.add,C.π.mul]
    change mapLeft _ (C.weightMap h 0) (_+_)=simple _ _ _ (_+_)
    rw [map_add,simple_add_right]
    congr 1
    · rw [maps_commute C.π.cast (C.weightMap h 0) (C.leftMul r.val)
        (fun a => (C.weightMap h 0).linear r.val r.property a)]
      change mapLeft _ _ (C.tensorProjection h 0 (CoactionSupport.deconcat (V.grading h).tensor [] w.val))=_
      rw [V.degree_zero_word h w.val w.property]
      exact Quotient.sound (s:=BalancedTensor.setoid C.rat C.π.cast) (.balance r.val r.property _ _)

theorem primitive_reduces_zero (h : C.Direct) (spans : V.spans) (relations : V.preserves h)
    {w : Nat} (hw : 0<w) (x : C.Z) (wx : Weight C.A C.one C.domain w x.val)
    (prim : C.Primitive (V.descended h spans) x) : C.π.cast x=0 := by
  have e := V.degree_zero_component h spans relations x
  change V.descended h spans x=C.tensor x 1 at prim
  rw [prim] at e
  change C.tensor (projection C.A C.one C.domain 0 x) 1=C.tensor 1 (C.π.cast x) at e
  rw [projection_homogeneous C.A C.one C.domain h x wx,if_neg (by omega : w≠0)] at e
  have n1 : (1:C.Z)≠0 := fun h1 =>
    seriesOne C.one (embed_injective C.one C.domain (congrArg Subtype.val h1))
  exact (C.tensor_zero_iff n1 _).mp (e.symm.trans (simple_left_zero ..))

/-- The special case of multiplicativity used in the coinvariant argument:
multiplication by ζ_A(q−1) acts on the left tensor factor. -/
def GeneratorLaw (Δ : C.Z → C.T) := ∀ y : C.Z,
  Δ (C.generator*y)=mapLeft C.π.cast (C.leftMul C.generator) (Δ y)

/-- A homogeneous coinvariant is zero or a rational multiple of the
appropriate power of ζ_A(q−1). All divisibility and tensor cancellation
steps are proved over the actual value algebra. -/
theorem primitive_period (h : C.Direct) (spans : V.spans) (relations : V.preserves h)
    (gen : GeneratorLaw (C:=C) (V.descended h spans))
    {w : Nat} (x : C.Z) (wx : Weight C.A C.one C.domain w x.val)
    (prim : C.Primitive (V.descended h spans) x) : C.PeriodPower w x := by
  let d := C.A.elems.length-1
  have pd : 0<d := by have := C.large; unfold d; omega
  induction w using Nat.strongRecOn generalizing x with
  | ind w ih =>
    by_cases wz : w=0
    · subst w
      exact Or.inr ⟨Nat.dvd_zero _,x,rational_of_weight_zero C.A C.one C.domain wx rfl,by
        simp only [Nat.zero_div,FieldMoments.powK,mul_one]⟩
    have red := V.primitive_reduces_zero h spans relations (by omega) x wx prim
    have div := divide_homogeneous C.A C.one C.domain C.large h x wx red
    by_cases small : w<d
    · exact Or.inl (div.1 small)
    · have le : d≤w := by omega
      obtain ⟨y,wy,product⟩ := div.2 le
      change C.Z at y
      have xy : x=C.generator*y := Subtype.ext product
      have py : C.Primitive (V.descended h spans) y := by
        apply regular_left_action C.scalar_field C.π C.generator (regular_generator C)
          (C.leftMul C.generator) (fun _ => rfl)
        change mapLeft _ _ (V.descended h spans y)=mapLeft _ _ (C.tensor y 1)
        rw [←gen]
        change V.descended h spans (C.generator*y)=C.tensor (C.generator*y) 1
        rw [←xy]; exact prim
      rcases ih (w-d) (by omega) y wy py with yz|⟨dv,r,hr,yr⟩
      · exact Or.inl (xy.trans (by rw [yz,mul_zero]))
      · change d∣w-d at dv
        obtain ⟨k,ek⟩ := dv
        have ew : w=d*(k+1) := by rw [Nat.mul_succ];omega
        have q₁ : (w-d)/d=k := by rw [ek,Nat.mul_div_cancel_left _ pd]
        have q₂ : w/d=k+1 := by rw [ew,Nat.mul_div_cancel_left _ pd]
        change y=r*FieldMoments.powK C.generator ((w-d)/d) at yr
        rw [q₁] at yr
        refine Or.inr ⟨⟨k+1,ew⟩,r,hr,?_⟩
        change x=r*FieldMoments.powK C.generator (w/d)
        rw [q₂,FieldMoments.powK,xy,yr,←mul_assoc,←mul_assoc,mul_comm C.generator r]

end Indexed

theorem analytic_period {p f : Nat} (C : Context K) (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (w : Nat) (x : C.Z) (F : Series K)
    (embedF : x.val=embed C.one C.domain F) (line : C.PeriodPower w x) :
    Carlitz.Analytic.Jets.PeriodLine C.A.elems.length w F := by
  rcases line with zero|⟨dv,r,hr,eq⟩
  · exact Or.inl (embed_injective C.one C.domain (embedF.symm.trans (congrArg Subtype.val zero)))
  · let s := C.A.elems.length-1
    let k := w/s
    let G := Carlitz.li (K:=K) C.A.elems.length [s]
    have ge : C.generator.val=embed C.one C.domain G := generator_li C hp size
    have eg (j : Nat) : (FieldMoments.powK C.generator j).val=embed C.one C.domain (seriesPow G j) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change times C.domain C.generator.val (FieldMoments.powK C.generator j).val=_
        rw [ge,ih,mul_embed]; rfl
    have gz : G.coeff 0=1 := by
      have ev : zeta C.A [s]=G := embed_injective C.one C.domain ge
      rw [←ev,singleton_constant]
    have constant (j : Nat) : (seriesPow G j).coeff 0=1 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [seriesPow,mul_constant,gz,ih,mul_one]
    refine Or.inr ⟨dv,rational_multiple_from_ambient C.A C.one C.domain C.large F (seriesPow G k)
      (by rw [constant]; exact C.one) r.val hr ?_⟩
    have eqv := congrArg Subtype.val eq
    change x.val=times C.domain r.val (FieldMoments.powK C.generator k).val at eqv
    rw [eg,embedF] at eqv
    exact eqv

end Context
end MZV.ValueAlgebra
