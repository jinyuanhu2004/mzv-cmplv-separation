import ValueQuotient

namespace MZV.ValueAlgebra
open Thakur CutoffRing Joint Carlitz

variable {K : Type u} [CutoffRing K]

def IsRational (hd : DomainLaw K) (r : Ambient K hd) :=
  ∃ (u v : Series K) (nv : v≠0), Polynomial u ∧ Polynomial v ∧ frac hd u v nv=r

theorem rational_in_algebra (A : Alphabet K) {hd : DomainLaw K} {r : Ambient K hd}
    (h : IsRational hd r) : InAlgebra A hd r := by
  obtain ⟨u,v,nv,hu,hv,rfl⟩ := h
  exact rational_mem A hd hu hv nv

theorem rational_inverse (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (r : Algebra A hd) (rat : IsRational hd r.val) (nr : r≠(algebraRing A hOne hd).zero) :
    ∃ s : Algebra A hd, IsRational hd s.val ∧ times hd s.val r.val=embed hOne hd 1 := by
  obtain ⟨u,v,nv,hu,hv,eq⟩ := rat
  have nu : u≠0 := by
    intro e
    apply nr
    exact Subtype.ext (eq.symm.trans ((frac_zero_iff hOne hd u v nv).mpr e))
  have inv : IsRational hd (frac hd v u nu) := ⟨v,u,nu,hv,hu,rfl⟩
  refine ⟨⟨_,rational_in_algebra A inv⟩,inv,?_⟩
  rw [←eq]
  apply Quotient.sound
  change (v*u)*1=1*(u*v)
  rw [mul_one,mul_comm (1:Series K),mul_one,mul_comm]

def reducedRing (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length) :
    CutoffRing (Reduced A hOne hd hq) :=
  @PrincipalQuotient.quotientRing _ (algebraRing A hOne hd) (zetaGenerator A hOne hd hq)

def action (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length)
    (s : Algebra A hd) (x : Reduced A hOne hd hq) : Reduced A hOne hd hq :=
  (reducedRing A hOne hd hq).mul (reduce A hOne hd hq s) x

/-- Nonzero rational functions act regularly on the reduced value algebra,
even though this argument places no domain assumption on that quotient. -/
theorem rational_regular (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (r : Algebra A hd) (rat : IsRational hd r.val)
    (nr : r≠(algebraRing A hOne hd).zero) (x : Reduced A hOne hd hq) :
    action A hOne hd hq r x=(reducedRing A hOne hd hq).zero ↔ x=(reducedRing A hOne hd hq).zero := by
  letI := algebraRing A hOne hd
  letI := reducedRing A hOne hd hq
  obtain ⟨s,_,inv⟩ := rational_inverse A hOne hd r rat nr
  have si : s*r=1 := Subtype.ext inv
  let π := reduce A hOne hd hq
  have e : π s * π r=1 := congrArg π si
  change π r*x=0 ↔ x=0
  constructor
  · intro h
    have v := congrArg (fun t => π s*t) h
    change π s*(π r*x)=π s*0 at v
    rwa [←mul_assoc,e,mul_comm (1:Reduced A hOne hd hq) x,mul_one,mul_zero] at v
  · rintro rfl; exact mul_zero _

def constantValue (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (c : K) :
    Algebra A hd :=
  ⟨embed hOne hd (monomial 0 c), generator_mem A hOne hd (.poly _ ⟨0,by
    intro n hn; exact if_neg (by omega)⟩)⟩

theorem constant_rational (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) (c : K) :
    IsRational hd (constantValue A hOne hd c).val :=
  ⟨_,1,seriesOne hOne,⟨0,fun _ h => if_neg (by omega)⟩,one_poly,rfl⟩

theorem constant_regular (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) {c : K} (hc : c≠0) (x : Reduced A hOne hd hq) :
    action A hOne hd hq (constantValue A hOne hd c) x=(reducedRing A hOne hd hq).zero ↔
      x=(reducedRing A hOne hd hq).zero := by
  apply rational_regular A hOne hd hq _ (constant_rational A hOne hd c)
  intro eq
  have e : monomial 0 c = (0:Series K) := embed_injective hOne hd (congrArg Subtype.val eq)
  exact hc (congrArg (fun t : Series K => t.coeff 0) e)

theorem act_constant_times (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (c : K) (x : Ambient K hd) : act hd c x=times hd (constantValue A hOne hd c).val x := by
  induction x using Quotient.inductionOn with
  | _ r =>
    apply Quotient.sound
    change (monomial 0 c*r.num)*(1*r.den)=(monomial 0 c*r.num)*r.den
    rw [mul_comm (1:Series K),mul_one]

theorem rational_zero (hOne : (1:K)≠0) (hd : DomainLaw K) : IsRational hd (embed hOne hd 0) :=
  ⟨0,1,seriesOne hOne,⟨0,by intro n h; rfl⟩,one_poly,rfl⟩

theorem rational_one (hOne : (1:K)≠0) (hd : DomainLaw K) : IsRational hd (embed hOne hd 1) :=
  ⟨1,1,seriesOne hOne,one_poly,one_poly,rfl⟩

private theorem poly_add {a b : Series K} (ha : Polynomial a) (hb : Polynomial b) :
    Polynomial (a+b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i+j,Analytic.bounded_add (fun n h => hi n (by omega)) (fun n h => hj n (by omega))⟩

private theorem poly_mul {a b : Series K} (ha : Polynomial a) (hb : Polynomial b) :
    Polynomial (a*b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨_,Analytic.bounded_mul hi hj⟩

theorem rational_mul (hd : DomainLaw K) {a b : Ambient K hd} (ha : IsRational hd a)
    (hb : IsRational hd b) : IsRational hd (times hd a b) := by
  obtain ⟨u,v,nv,hu,hv,rfl⟩ := ha
  obtain ⟨r,s,ns,hr,hs,rfl⟩ := hb
  exact ⟨_,_,_,poly_mul hu hr,poly_mul hv hs,rfl⟩

theorem rational_add (hd : DomainLaw K) {a b : Ambient K hd} (ha : IsRational hd a)
    (hb : IsRational hd b) : IsRational hd (plus hd a b) := by
  obtain ⟨u,v,nv,hu,hv,rfl⟩ := ha
  obtain ⟨r,s,ns,hr,hs,rfl⟩ := hb
  exact ⟨_,_,_,poly_add (poly_mul hu hs) (poly_mul hr hv),poly_mul hv hs,rfl⟩

theorem rational_neg (hd : DomainLaw K) {a : Ambient K hd} (ha : IsRational hd a) :
    IsRational hd (opp hd a) := by
  obtain ⟨u,v,nv,⟨i,hu⟩,hv,rfl⟩ := ha
  refine ⟨-u,v,nv,⟨i,?_⟩,hv,rfl⟩
  intro n hn
  change -u.coeff n=0
  rw [hu _ hn,FiniteFieldAverage.neg_zero]

end MZV.ValueAlgebra
