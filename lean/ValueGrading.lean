import ValueQuotient

namespace MZV.GradedPieces

open CutoffRing
variable {R : Type u} [CutoffRing R]

structure Pieces (R : Type u) [CutoffRing R] where
  atWeight : Nat → R → Prop
  zero : ∀ i, atWeight i 0
  add : ∀ {i a b}, atWeight i a → atWeight i b → atWeight i (a+b)
  opp : ∀ {i a}, atWeight i a → atWeight i (-a)
  mul : ∀ {i j a b}, atWeight i a → atWeight j b → atWeight (i+j) (a*b)

abbrev Terms (R : Type u) := List (Nat × R)
def Typed (H : Pieces R) (s : Terms R) := ∀ u∈s, H.atWeight u.1 u.2
def total : Terms R → R
  | [] => 0
  | x::s => x.2+total s

def part (n : Nat) : Terms R → R
  | [] => 0
  | x::s => if x.1=n then x.2+part n s else part n s

def Direct (H : Pieces R) := ∀ s, Typed H s → total s=0 → ∀ n, part n s=0
def Represents (H : Pieces R) (x : R) := ∃ s, Typed H s ∧ total s=x

private theorem typed_tail {H : Pieces R} {x s} (h : Typed H (x::s)) : Typed H s :=
  fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem part_homogeneous (H : Pieces R) {s : Terms R} (typed : Typed H s) (n : Nat) :
    H.atWeight n (part n s) := by
  induction s with
  | nil => exact H.zero n
  | cons x s ih =>
    have hx := typed x (List.mem_cons_self ..)
    by_cases e : x.1=n
    · rw [part,if_pos e]
      rw [e] at hx
      exact H.add hx (ih (typed_tail typed))
    · rw [part,if_neg e]
      exact ih (typed_tail typed)

theorem rep_one (H : Pieces R) {i : Nat} {x : R} (h : H.atWeight i x) : Represents H x :=
  ⟨[(i,x)],fun _ hy => (List.mem_singleton.mp hy) ▸ h,add_zero _⟩

theorem total_append (s t : Terms R) : total (s++t)=total s+total t := by
  induction s with
  | nil => exact (zero_add _).symm
  | cons x s ih => simp only [List.cons_append,total,ih,add_assoc]

theorem rep_add {H : Pieces R} {a b : R} (ha : Represents H a) (hb : Represents H b) :
    Represents H (a+b) := by
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨t,ht,rfl⟩ := hb
  exact ⟨s++t,fun x hx => (List.mem_append.mp hx).elim (hs x) (ht x),total_append ..⟩

theorem rep_neg {H : Pieces R} {a : R} (ha : Represents H a) : Represents H (-a) := by
  obtain ⟨s,hs,rfl⟩ := ha
  induction s with
  | nil => rw [total,FiniteFieldAverage.neg_zero]; exact rep_one H (H.zero 0)
  | cons x s ih =>
    have hx := hs x (List.mem_cons_self ..)
    have e : -(x.2+total s)= -x.2 + -(total s) := by
      have E := FiniteFieldAverage.neg_mul (1:R) (x.2+total s)
      have E₁ := FiniteFieldAverage.neg_mul (1:R) x.2
      have E₂ := FiniteFieldAverage.neg_mul (1:R) (total s)
      have one (v : R) : 1*v=v := by rw [mul_comm,mul_one]
      simp only [one] at E E₁ E₂
      rw [←E,mul_add,E₁,E₂]
    rw [total,e]
    exact rep_add (rep_one H (H.opp hx)) (ih (typed_tail hs))

def timesTerms (i : Nat) (z : R) (s : Terms R) : Terms R :=
  s.map (fun x => (i+x.1,z*x.2))

theorem typed_times {H : Pieces R} {z : R} {i : Nat} (hz : H.atWeight i z)
    {s : Terms R} (hs : Typed H s) : Typed H (timesTerms i z s) := by
  intro u hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  exact H.mul hz (hs y hy)

theorem total_times (i : Nat) (z : R) (s : Terms R) :
    total (timesTerms i z s)=z*total s := by
  induction s with
  | nil => exact (mul_zero _).symm
  | cons x s ih => change z*x.2+total (timesTerms i z s)=z*(x.2+total s); rw [ih,mul_add]

theorem rep_mul {H : Pieces R} {a b : R} (ha : Represents H a) (hb : Represents H b) :
    Represents H (a*b) := by
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨t,ht,rfl⟩ := hb
  induction s with
  | nil => rw [total,zero_mul]; exact rep_one H (H.zero 0)
  | cons x s ih =>
    rw [total,add_mul]
    exact rep_add ⟨_,typed_times (hs x (List.mem_cons_self ..)) ht,total_times ..⟩ (ih (typed_tail hs))

theorem part_times (i k : Nat) (z : R) (s : Terms R) : part k (timesTerms i z s)=
    if i≤k then z*part (k-i) s else 0 := by
  induction s with
  | nil => by_cases h : i≤k <;> simp [part,timesTerms,h,mul_zero]
  | cons x s ih =>
    change (if i+x.1=k then z*x.2+part k (timesTerms i z s) else part k (timesTerms i z s))=_
    rw [ih,part]
    by_cases h : i≤k
    · rw [if_pos h,if_pos h]
      by_cases e : i+x.1=k
      · rw [if_pos e,if_pos (by omega : x.1=k-i),mul_add]
      · rw [if_neg e,if_neg (by omega : x.1≠k-i)]
    · rw [if_neg (by omega : i+x.1≠k),if_neg h,if_neg h]

/-- In a direct grading a homogeneous product z*y of weight w is zero for w<e.
At higher weight, y has a representative in the single homogeneous piece w−e. -/
theorem divide_piece (H : Pieces R) (direct : Direct H) {w e : Nat} {x z y : R}
    (hx : H.atWeight w x) (hz : H.atWeight e z) (hy : Represents H y) (eq : x=z*y) :
    (w<e → x=0) ∧ (e≤w → ∃ t, H.atWeight (w-e) t ∧ x=z*t) := by
  obtain ⟨s,ts,rfl⟩ := hy
  let terms := (w,-x)::timesTerms e z s
  have ty : Typed H terms := by
    intro b hb
    rcases List.mem_cons.mp hb with eb|tb
    · subst b; exact H.opp hx
    · exact typed_times hz ts b tb
  have v : total terms=0 := by
    change -x+total (timesTerms e z s)=0
    rw [total_times,←eq,add_comm,add_neg]
  have c := direct terms ty v w
  change (if w=w then -x+part w (timesTerms e z s) else _)=0 at c
  rw [if_pos rfl,part_times] at c
  have recover (b : R) (h : -x+b=0) : x=b := by
    have q := congrArg (fun t => x+t) h
    simpa only [←add_assoc,add_neg,zero_add,add_zero] using q.symm
  constructor
  · intro lt; rw [if_neg (by omega : ¬e≤w)] at c; exact recover 0 c
  · intro le; rw [if_pos le] at c
    exact ⟨_,part_homogeneous H ts _,recover _ c⟩

end MZV.GradedPieces

namespace MZV.ValueAlgebra
open Thakur CutoffRing Joint WordCuts GradedPieces
variable {K : Type u} [CutoffRing K]

/-- Homogeneous expressions in the actual fraction space. Rational functions
have degree zero and each value generator has its word weight. -/
inductive Weight (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) :
    Nat → Ambient K hd → Prop
  | zero (i) : Weight A hOne hd i (embed hOne hd 0)
  | rational {u v} (nv : v≠0) : Polynomial u → Polynomial v → Weight A hOne hd 0 (frac hd u v nv)
  | mz (w) : Positive w → Weight A hOne hd w.sum (embed hOne hd (zeta A w))
  | cm (w) : Positive w → Weight A hOne hd w.sum (embed hOne hd (Carlitz.li A.elems.length w))
  | add {i x y} : Weight A hOne hd i x → Weight A hOne hd i y → Weight A hOne hd i (plus hd x y)
  | neg {i x} : Weight A hOne hd i x → Weight A hOne hd i (opp hd x)
  | mul {i j x y} : Weight A hOne hd i x → Weight A hOne hd j y → Weight A hOne hd (i+j) (times hd x y)

def pieces (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) :
    @Pieces (Ambient K hd) (ambientRing hOne hd) := by
  letI := ambientRing hOne hd
  exact {
    atWeight := Weight A hOne hd
    zero := Weight.zero
    add := Weight.add
    opp := Weight.neg
    mul := Weight.mul }

theorem represents_all (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (x : Algebra A hd) :
    @Represents _ (ambientRing hOne hd) (pieces A hOne hd) x.val := by
  letI := ambientRing hOne hd
  let P := pieces A hOne hd
  exact algebra_least A hOne hd (Represents P)
    (fun _ _ nv hu hv => rep_one P (Weight.rational nv hu hv))
    (fun w pw => rep_one P (Weight.mz w pw)) (fun w pw => rep_one P (Weight.cm w pw))
    (fun ha hb => rep_add ha hb) (fun ha hb => rep_mul ha hb) (fun ha => rep_neg ha) x.property

theorem generator_weight (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) :
    Weight A hOne hd (A.elems.length-1) (zetaGenerator A hOne hd hq).val := by
  have pos : Positive [A.elems.length-1] := by intro u hu; obtain rfl := List.mem_singleton.mp hu; omega
  simpa using Weight.mz (A:=A) (hOne:=hOne) (hd:=hd) [A.elems.length-1] pos

/-- Directness of the actual homogeneous weight spaces, the weight-grading
input of Chang's Theorems 2.2.1 and 5.4.3. -/
def WeightDirect (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K) :=
  @Direct _ (ambientRing hOne hd) (pieces A hOne hd)

/-- Dividing a homogeneous element in the actual principal ideal by its
generator lowers the weight by q−1. Below that weight the element is zero. -/
theorem divide_homogeneous (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (direct : WeightDirect A hOne hd) {w : Nat} (x : Algebra A hd)
    (hw : Weight A hOne hd w x.val)
    (hz : reduce A hOne hd hq x=reduce A hOne hd hq (algebraRing A hOne hd).zero) :
    (w<A.elems.length-1 → x=(algebraRing A hOne hd).zero) ∧
    (A.elems.length-1≤w → ∃ y : Algebra A hd, Weight A hOne hd (w-(A.elems.length-1)) y.val ∧
        x.val=times hd (zetaGenerator A hOne hd hq).val y.val) := by
  letI := ambientRing hOne hd
  obtain ⟨y,eq⟩ := (reduction_kernel A hOne hd hq x).mp hz
  change x.val=(zetaGenerator A hOne hd hq).val*y.val at eq
  obtain ⟨low,high⟩ := divide_piece (pieces A hOne hd) direct hw
    (generator_weight A hOne hd hq) (represents_all A hOne hd y) eq
  refine ⟨fun lt => Subtype.ext (low lt),?_⟩
  intro le
  obtain ⟨t,ht,eqt⟩ := high le
  have yn : y.val=t := by
    have nz : (zetaGenerator A hOne hd hq).val ≠ (0:Ambient K hd) :=
      fun e => generator_nonzero A hOne hd hq (Subtype.ext e)
    have h' : (zetaGenerator A hOne hd hq).val*(y.val-t)=0 := by
      rw [FiniteFieldAverage.mul_sub,←eq,←eqt,sub_eq_add_neg,add_neg]
    by_cases e : y.val-t=0
    · have h : y.val-t+t=y.val := by rw [sub_eq_add_neg,add_assoc,add_comm (-t) t,add_neg,add_zero]
      rw [e,zero_add] at h; exact h.symm
    · exact False.elim (ambient_domain hOne hd _ _ nz e h')
  exact ⟨y,yn ▸ ht,eq⟩

theorem unit_survives (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (direct : WeightDirect A hOne hd) :
    reduce A hOne hd hq (algebraRing A hOne hd).toOfNat.ofNat ≠
      reduce A hOne hd hq (algebraRing A hOne hd).zero := by
  letI := algebraRing A hOne hd
  intro h
  have w : Weight A hOne hd 0 (1:Algebra A hd).val := Weight.rational _ one_poly one_poly
  have zero := (divide_homogeneous A hOne hd hq direct 1 w h).1 (by omega)
  exact seriesOne hOne (embed_injective hOne hd (congrArg Subtype.val zero))

end MZV.ValueAlgebra
