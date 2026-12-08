import ValueAlgebra

namespace MZV.ValueAlgebra
open Thakur CutoffRing Joint
variable {K : Type u} [CutoffRing K]

private local instance : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : Series K => x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : Series K => x+y) := ⟨add_comm⟩
private theorem one_mulS (a : Series K) : 1*a=a := by rw [mul_comm,mul_one]

private theorem plus_comm (hd : DomainLaw K) (a b : Ambient K hd) :
    plus hd a b=plus hd b a := by
  induction a,b using Quotient.inductionOn₂ with
  | _ a b =>
    apply Quotient.sound
    change (a.num*b.den+b.num*a.den)*(b.den*a.den)=(b.num*a.den+a.num*b.den)*(a.den*b.den)
    ac_rfl

private theorem times_comm (hd : DomainLaw K) (a b : Ambient K hd) :
    times hd a b=times hd b a := by
  induction a,b using Quotient.inductionOn₂ with
  | _ a b =>
    apply Quotient.sound
    change (a.num*b.num)*(b.den*a.den)=(b.num*a.num)*(a.den*b.den)
    ac_rfl

private theorem plus_zero (hOne : (1:K)≠0) (hd : DomainLaw K) (a : Ambient K hd) :
    plus hd a (embed hOne hd 0)=a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    change (a.num*1+0*a.den)*a.den=a.num*(a.den*1)
    simp only [mul_one,zero_mul,add_zero]

private theorem plus_assoc (hd : DomainLaw K) (a b c : Ambient K hd) :
    plus hd (plus hd a b) c=plus hd a (plus hd b c) := by
  induction a,b,c using Quotient.inductionOn₃ with
  | _ a b c =>
    apply Quotient.sound
    change ((a.num*b.den+b.num*a.den)*c.den+c.num*(a.den*b.den))*(a.den*(b.den*c.den))=
      (a.num*(b.den*c.den)+(b.num*c.den+c.num*b.den)*a.den)*((a.den*b.den)*c.den)
    simp only [add_mul]; ac_rfl

private theorem times_assoc (hd : DomainLaw K) (a b c : Ambient K hd) :
    times hd (times hd a b) c=times hd a (times hd b c) := by
  induction a,b,c using Quotient.inductionOn₃ with
  | _ a b c =>
    apply Quotient.sound
    change ((a.num*b.num)*c.num)*(a.den*(b.den*c.den))=
      (a.num*(b.num*c.num))*((a.den*b.den)*c.den)
    ac_rfl

private theorem plus_opp (hOne : (1:K)≠0) (hd : DomainLaw K) (a : Ambient K hd) :
    plus hd a (opp hd a)=embed hOne hd 0 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    change (a.num*a.den+(-a.num)*a.den)*1=0*(a.den*a.den)
    simp only [FiniteFieldAverage.neg_mul,add_neg,mul_one,zero_mul]

private theorem times_one (hOne : (1:K)≠0) (hd : DomainLaw K) (a : Ambient K hd) :
    times hd a (embed hOne hd 1)=a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    change (a.num*1)*a.den=a.num*(a.den*1); simp only [mul_one]

private theorem times_zero (hOne : (1:K)≠0) (hd : DomainLaw K) (a : Ambient K hd) :
    times hd a (embed hOne hd 0)=embed hOne hd 0 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    apply Quotient.sound
    change (a.num*0)*1=0*(a.den*1); simp only [mul_zero,zero_mul]

private theorem right_distrib (hd : DomainLaw K) (a b c : Ambient K hd) :
    times hd (plus hd a b) c=plus hd (times hd a c) (times hd b c) := by
  induction a,b,c using Quotient.inductionOn₃ with
  | _ a b c =>
    apply Quotient.sound
    change ((a.num*b.den+b.num*a.den)*c.num)*((a.den*c.den)*(b.den*c.den)) =
      ((a.num*c.num)*(b.den*c.den)+(b.num*c.num)*(a.den*c.den))*((a.den*b.den)*c.den)
    simp only [add_mul]; ac_rfl

def ambientRing (hOne : (1:K)≠0) (hd : DomainLaw K) : CutoffRing (Ambient K hd) where
  zero := embed hOne hd 0
  ofNat := embed hOne hd 1
  add := plus hd
  mul := times hd
  neg := opp hd
  sub a b := plus hd a (opp hd b)
  add_zero := plus_zero hOne hd
  zero_add a := (plus_comm hd _ _).trans (plus_zero hOne hd a)
  add_assoc := plus_assoc hd
  add_comm := plus_comm hd
  add_neg := plus_opp hOne hd
  sub_eq_add_neg _ _ := rfl
  mul_zero := times_zero hOne hd
  zero_mul a := (times_comm hd _ _).trans (times_zero hOne hd a)
  mul_assoc := times_assoc hd
  mul_comm := times_comm hd
  add_mul := right_distrib hd
  mul_add a b c := by
    change times hd a (plus hd b c)=plus hd (times hd a b) (times hd a c)
    rw [times_comm hd a,right_distrib,times_comm hd b,times_comm hd c]
  mul_one := times_one hOne hd

private theorem zero_poly : Polynomial (0:Series K) := ⟨0, fun _ _ => rfl⟩

def algebraRing (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) :
    CutoffRing (Algebra A hd) where
  zero := ⟨embed hOne hd 0,generator_mem A hOne hd (.poly _ zero_poly)⟩
  ofNat := ⟨embed hOne hd 1,generator_mem A hOne hd (.poly _ one_poly)⟩
  add a b := ⟨plus hd a.val b.val,sum_closed A hd a.property b.property⟩
  neg a := ⟨opp hd a.val,neg_closed A hd a.property⟩
  mul a b := ⟨times hd a.val b.val,product_closed A hd a.property b.property⟩
  sub a b := ⟨_,sum_closed A hd a.property (neg_closed A hd b.property)⟩
  add_zero a := Subtype.ext (plus_zero hOne hd a.val)
  zero_add a := Subtype.ext ((ambientRing hOne hd).zero_add a.val)
  add_assoc a b c := Subtype.ext (plus_assoc hd a.val b.val c.val)
  add_comm a b := Subtype.ext (plus_comm hd a.val b.val)
  add_neg a := Subtype.ext (plus_opp hOne hd a.val)
  sub_eq_add_neg _ _ := rfl
  mul_zero a := Subtype.ext (times_zero hOne hd a.val)
  zero_mul a := Subtype.ext ((ambientRing hOne hd).zero_mul a.val)
  mul_assoc a b c := Subtype.ext (times_assoc hd a.val b.val c.val)
  mul_comm a b := Subtype.ext (times_comm hd a.val b.val)
  add_mul a b c := Subtype.ext (right_distrib hd a.val b.val c.val)
  mul_add a b c := Subtype.ext ((ambientRing hOne hd).mul_add a.val b.val c.val)
  mul_one a := Subtype.ext (times_one hOne hd a.val)

theorem frac_zero_iff (hOne : (1:K)≠0) (hd : DomainLaw K) (u v : Series K) (hv : v≠0) :
    frac hd u v hv=embed hOne hd 0 ↔ u=0 := by
  constructor
  · intro h
    have e := Quotient.exact h
    change u*1=0*v at e
    simpa only [mul_one,zero_mul] using e
  · intro e; subst u
    apply Quotient.sound
    change (0:Series K)*1=0*v
    simp only [zero_mul]

theorem ambient_domain (hOne : (1:K)≠0) (hd : DomainLaw K) :
    @DomainLaw (Ambient K hd) (ambientRing hOne hd) := by
  intro a b
  induction a,b using Quotient.inductionOn₂ with
  | _ a b =>
    intro ha hb h
    exact FieldFrobenius.series_domain hd _ _
      (fun e => ha ((frac_zero_iff hOne hd _ _ a.nz).mpr e))
      (fun e => hb ((frac_zero_iff hOne hd _ _ b.nz).mpr e))
      ((frac_zero_iff hOne hd _ _ (FieldFrobenius.series_domain hd _ _ a.nz b.nz)).mp h)

theorem algebra_domain (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) :
    @DomainLaw (Algebra A hd) (algebraRing A hOne hd) := by
  intro a b ha hb h
  exact ambient_domain hOne hd a.val b.val (fun e => ha (Subtype.ext e))
    (fun e => hb (Subtype.ext e)) (congrArg Subtype.val h)

end MZV.ValueAlgebra
