import ValueGrading
import ValueScalars

namespace MZV.GradedPieces
open CutoffRing
variable {R : Type u} [CutoffRing R]

theorem part_append (k : Nat) (s t : Terms R) : part k (s++t)=part k s+part k t := by
  induction s with
  | nil => exact (zero_add _).symm
  | cons x s ih =>
    by_cases e : x.1=k <;> simp only [List.cons_append,part,e,if_true,if_false,ih,add_assoc]

private theorem minus_one_mul (v : R) : (-1)*v= -v := by
  rw [FiniteFieldAverage.neg_mul,mul_comm (1:R),mul_one]

/-- Projected components do not depend on the chosen expansion. -/
theorem part_independent (H : Pieces R) (one : H.atWeight 0 1) (direct : Direct H)
    {s t : Terms R} (hs : Typed H s) (ht : Typed H t) (e : total s=total t) (k : Nat) :
    part k s=part k t := by
  let opp := timesTerms 0 (-1:R) t
  have to : Typed H opp := typed_times (H.opp one) ht
  have ty : Typed H (s++opp) := fun u h => (List.mem_append.mp h).elim (hs u) (to u)
  have zero : total (s++opp)=0 := by
    rw [total_append,total_times,minus_one_mul,e,add_neg]
  have comp := direct _ ty zero k
  rw [part_append,part_times,if_pos (Nat.zero_le k),Nat.sub_zero,minus_one_mul] at comp
  have c := congrArg (fun v : R => v+part k t) comp
  simpa only [add_assoc,add_comm (-(part k t)) (part k t),add_neg,add_zero,zero_add] using c

end MZV.GradedPieces

namespace MZV.ValueAlgebra
open CutoffRing Joint WordCuts GradedPieces Thakur
variable {K : Type u} [CutoffRing K]

theorem weight_in_algebra (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {n x} (h : Weight A hOne hd n x) : InAlgebra A hd x := by
  induction h with
  | zero _ => exact generator_mem A hOne hd (.poly _ ⟨0, by intro i hi; rfl⟩)
  | rational nv hu hv => exact rational_mem A hd hu hv nv
  | mz w pw => exact generator_mem A hOne hd (.thakur w pw)
  | cm w pw => exact generator_mem A hOne hd (.carlitz w pw)
  | add _ _ hx hy => exact sum_closed A hd hx hy
  | mul _ _ hx hy => exact product_closed A hd hx hy
  | neg _ hx => exact neg_closed A hd hx

private noncomputable def expansion (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (x : Algebra A hd) : Terms (Ambient K hd) := Classical.choose (represents_all A hOne hd x)

private theorem expansion_spec (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (x : Algebra A hd) :
    @Typed _ (ambientRing hOne hd) (pieces A hOne hd) (expansion A hOne hd x) ∧
    @total _ (ambientRing hOne hd) (expansion A hOne hd x)=x.val :=
  Classical.choose_spec (represents_all A hOne hd x)

noncomputable def projection (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (n : Nat) (x : Algebra A hd) : Algebra A hd := by
  letI := ambientRing hOne hd
  exact ⟨part n (expansion A hOne hd x),weight_in_algebra A hOne hd
    (part_homogeneous (pieces A hOne hd) (expansion_spec A hOne hd x).1 n)⟩

theorem projection_of_expansion (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (direct : WeightDirect A hOne hd) (n : Nat) (x : Algebra A hd) (s : Terms (Ambient K hd))
    (hs : @Typed _ (ambientRing hOne hd) (pieces A hOne hd) s)
    (eq : @total _ (ambientRing hOne hd) s=x.val) :
    (projection A hOne hd n x).val=@part _ (ambientRing hOne hd) n s := by
  letI := ambientRing hOne hd
  have one : Weight A hOne hd 0 (1:Ambient K hd) := Weight.rational _ one_poly one_poly
  exact part_independent (pieces A hOne hd) one direct (expansion_spec A hOne hd x).1 hs
    ((expansion_spec A hOne hd x).2.trans eq.symm) n

theorem projection_homogeneous (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (direct : WeightDirect A hOne hd) {m : Nat} (x : Algebra A hd) (hx : Weight A hOne hd m x.val)
    (n : Nat) : projection A hOne hd n x=if m=n then x else (algebraRing A hOne hd).zero := by
  letI := ambientRing hOne hd
  apply Subtype.ext
  rw [projection_of_expansion A hOne hd direct n x [(m,x.val)]
    (fun _ hu => (List.mem_singleton.mp hu) ▸ hx) (add_zero _)]
  by_cases ex : m=n <;> simp only [part,ex,if_true,if_false,add_zero] <;> rfl

theorem projection_add (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (direct : WeightDirect A hOne hd) (n : Nat) (x y : Algebra A hd) :
    projection A hOne hd n ((algebraRing A hOne hd).add x y)=
    (algebraRing A hOne hd).add (projection A hOne hd n x) (projection A hOne hd n y) := by
  letI := ambientRing hOne hd
  letI := algebraRing A hOne hd
  let s := expansion A hOne hd x
  let t := expansion A hOne hd y
  have hx := expansion_spec A hOne hd x
  have hy := expansion_spec A hOne hd y
  apply Subtype.ext
  change (projection A hOne hd n (x+y)).val=_
  rw [projection_of_expansion A hOne hd direct n (x+y) (s++t)
    (fun a ha => (List.mem_append.mp ha).elim (hx.1 a) (hy.1 a))
    (by change total (s++t)=x.val+y.val; rw [total_append,hx.2,hy.2]),part_append]
  rfl

theorem projection_rational (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (direct : WeightDirect A hOne hd) (n : Nat) (r x : Algebra A hd) (hr : IsRational hd r.val) :
    projection A hOne hd n ((algebraRing A hOne hd).mul r x)=
    (algebraRing A hOne hd).mul r (projection A hOne hd n x) := by
  letI := ambientRing hOne hd
  letI := algebraRing A hOne hd
  have wr : Weight A hOne hd 0 r.val := by
    obtain ⟨u,v,nv,hu,hv,ev⟩ := hr
    rw [←ev]; exact Weight.rational nv hu hv
  let s := expansion A hOne hd x
  have hx := expansion_spec A hOne hd x
  apply Subtype.ext
  change (projection A hOne hd n (r*x)).val=_
  rw [projection_of_expansion A hOne hd direct n (r*x) (timesTerms 0 r.val s)
    (typed_times (H:=pieces A hOne hd) wr hx.1) (by
      change total (timesTerms 0 r.val s)=r.val*x.val
      rw [total_times,hx.2]),part_times,if_pos (Nat.zero_le _),Nat.sub_zero]
  rfl

theorem weight_of_rational_multiple (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (direct : WeightDirect A hOne hd) {i j : Nat} (x y r : Algebra A hd)
    (hx : Weight A hOne hd i x.val) (hy : Weight A hOne hd j y.val)
    (rat : IsRational hd r.val) (ne : x≠(algebraRing A hOne hd).zero)
    (eq : x=(algebraRing A hOne hd).mul r y) : i=j := by
  letI := algebraRing A hOne hd
  apply Classical.byContradiction
  intro ij
  have e := congrArg (projection A hOne hd i) eq
  rw [projection_homogeneous A hOne hd direct x hx,if_pos rfl,
    projection_rational A hOne hd direct i r y rat,
    projection_homogeneous A hOne hd direct y hy,if_neg (Ne.symm ij)] at e
  change x=r*0 at e
  exact ne (e.trans (mul_zero r))

theorem thakur_weight_of_relation (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (direct : WeightDirect A hOne hd) {I J : Word} (pi : Positive I) (pj : Positive J)
    {c : K} (ne : zeta A I≠0) (rel : zeta A I=scale c (zeta A J)) : I.sum=J.sum := by
  let D := thakur_realization A hOne hd
  let x := D.val I
  let y := D.val J
  have ex : x.val=embed hOne hd (zeta A I) := D.val_eq I pi
  have ey : y.val=embed hOne hd (zeta A J) := D.val_eq J pj
  have hx : Weight A hOne hd I.sum x.val := ex ▸ Weight.mz I pi
  have hy : Weight A hOne hd J.sum y.val := ey ▸ Weight.mz J pj
  apply weight_of_rational_multiple A hOne hd direct x y (constantValue A hOne hd c)
    hx hy (constant_rational A hOne hd c)
  · intro zero; exact ne (embed_injective hOne hd (ex.symm.trans (congrArg Subtype.val zero)))
  · apply Subtype.ext
    change x.val=times hd (constantValue A hOne hd c).val y.val
    rw [ex,ey,rel,act_embed,act_constant_times A]

end MZV.ValueAlgebra
