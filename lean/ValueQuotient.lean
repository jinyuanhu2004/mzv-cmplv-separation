import ValueArithmetic

/-! The principal quotient used by the deconcatenation coaction, over the actual
common value algebra. Its kernel is computed in this module. -/
namespace MZV.PrincipalQuotient
open CutoffRing
variable {R : Type u} [CutoffRing R]

private local instance : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
private local instance : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩

def Rel (z x y : R) := ∃ t, x=y+z*t

def byGenerator (z : R) : Setoid R where
  r := Rel z
  iseqv := ⟨fun _ => ⟨0,by rw [mul_zero,add_zero]⟩,by
    rintro x y ⟨t,rfl⟩
    exact ⟨-t,by rw [FiniteFieldAverage.mul_neg,add_assoc,add_neg,add_zero]⟩,by
    rintro x y u ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨t+s,by rw [mul_add,add_assoc]⟩⟩

abbrev Mod (z : R) := Quotient (byGenerator z)
def proj (z x : R) : Mod z := Quotient.mk _ x

theorem proj_eq (z x y : R) : proj z x=proj z y ↔ ∃ t, x=y+z*t :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s:=byGenerator z) h⟩

theorem kernel (z x : R) : proj z x=proj z 0 ↔ ∃ t, x=z*t := by
  rw [proj_eq]; simp only [zero_add]

private def addQ (z : R) (a b : Mod z) : Mod z :=
  Quotient.liftOn₂ a b (fun u v => proj z (u+v)) (by
    rintro x y u v ⟨s,rfl⟩ ⟨t,rfl⟩
    apply Quotient.sound
    exact ⟨s+t,by rw [mul_add]; ac_rfl⟩)

private def mulQ (z : R) (a b : Mod z) : Mod z :=
  Quotient.liftOn₂ a b (fun u v => proj z (u*v)) (by
    rintro x y u v ⟨s,rfl⟩ ⟨t,rfl⟩
    apply Quotient.sound
    exact ⟨u*t+s*v+(z*s)*t,by simp only [add_mul,mul_add]; ac_rfl⟩)

private def negQ (z : R) (a : Mod z) : Mod z :=
  Quotient.liftOn a (fun x => proj z (-x)) (by
    rintro x y ⟨t,rfl⟩
    apply Quotient.sound
    refine ⟨-t,?_⟩
    rw [FiniteFieldAverage.mul_neg]
    have c : (-(y+z*t))+(y+z*t)=0 := by rw [add_comm,add_neg]
    have d : (-y + -(z*t))+(y+z*t)=0 := by
      calc
        _ = (y + -y)+(z*t + -(z*t)) := by ac_rfl
        _ = 0 := by rw [add_neg,add_neg,add_zero]
    have eq := congrArg (fun v : R => v + -(y+z*t)) (c.trans d.symm)
    simpa only [add_assoc,add_neg,add_zero] using eq)

instance quotientRing (z : R) : CutoffRing (Mod z) where
  zero := proj z 0
  ofNat := proj z 1
  add := addQ z
  mul := mulQ z
  neg := negQ z
  sub a b := addQ z a (negQ z b)
  add_zero a := a.inductionOn (fun x => congrArg (proj z) (add_zero x))
  zero_add a := a.inductionOn (fun x => congrArg (proj z) (zero_add x))
  add_assoc a b c := Quotient.inductionOn₃ a b c (fun x y t => congrArg (proj z) (add_assoc x y t))
  add_comm a b := Quotient.inductionOn₂ a b (fun x y => congrArg (proj z) (add_comm x y))
  add_neg a := a.inductionOn (fun x => congrArg (proj z) (add_neg x))
  sub_eq_add_neg _ _ := rfl
  mul_zero a := a.inductionOn (fun x => congrArg (proj z) (mul_zero x))
  zero_mul a := a.inductionOn (fun x => congrArg (proj z) (zero_mul x))
  mul_assoc a b c := Quotient.inductionOn₃ a b c (fun x y t => congrArg (proj z) (mul_assoc x y t))
  mul_comm a b := Quotient.inductionOn₂ a b (fun x y => congrArg (proj z) (mul_comm x y))
  add_mul a b c := Quotient.inductionOn₃ a b c (fun x y t => congrArg (proj z) (add_mul x y t))
  mul_add a b c := Quotient.inductionOn₃ a b c (fun x y t => congrArg (proj z) (mul_add x y t))
  mul_one a := a.inductionOn (fun x => congrArg (proj z) (mul_one x))

theorem proj_surjective (z : R) (x : Mod z) : ∃ t, proj z t=x := x.inductionOn fun t => ⟨t,rfl⟩
theorem proj_add (z x y : R) : proj z (x+y)=proj z x+proj z y := rfl
theorem proj_mul (z x y : R) : proj z (x*y)=proj z x*proj z y := rfl
theorem proj_generator (z : R) : proj z z=0 := (kernel z z).mpr ⟨1,(mul_one _).symm⟩

end MZV.PrincipalQuotient

namespace MZV.ValueAlgebra
open CutoffRing Thakur Joint WordCuts
variable {K : Type u} [CutoffRing K]

/-- The genuine element ζ_A(q−1) in the common value algebra. -/
def zetaGenerator (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length) :
    Algebra A hd :=
  ⟨_,generator_mem A hOne hd (.thakur [A.elems.length-1] (by
    intro a ha; obtain rfl := List.mem_singleton.mp ha; omega))⟩

theorem generator_nonzero (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) :
    zetaGenerator A hOne hd hq ≠ (algebraRing A hOne hd).zero := by
  intro eq
  have h : zeta A [A.elems.length-1]=0 := embed_injective hOne hd (congrArg Subtype.val eq)
  exact hOne ((singleton_constant A _).symm.trans (congrArg (fun f : Series K => f.coeff 0) h))

abbrev Reduced (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length) :=
  @PrincipalQuotient.Mod (Algebra A hd) (algebraRing A hOne hd) (zetaGenerator A hOne hd hq)

def reduce (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length)
    (u : Algebra A hd) : Reduced A hOne hd hq :=
  @PrincipalQuotient.proj _ (algebraRing A hOne hd) (zetaGenerator A hOne hd hq) u

theorem reduction_kernel (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (x : Algebra A hd) :
    reduce A hOne hd hq x=reduce A hOne hd hq (algebraRing A hOne hd).zero ↔
      ∃ y : Algebra A hd, x.val=times hd (zetaGenerator A hOne hd hq).val y.val := by
  letI := algebraRing A hOne hd
  change PrincipalQuotient.proj _ x=PrincipalQuotient.proj _ 0 ↔ _
  rw [PrincipalQuotient.kernel]
  exact ⟨fun ⟨y,e⟩ => ⟨y,congrArg Subtype.val e⟩,fun ⟨y,e⟩ => ⟨y,Subtype.ext e⟩⟩

end MZV.ValueAlgebra
