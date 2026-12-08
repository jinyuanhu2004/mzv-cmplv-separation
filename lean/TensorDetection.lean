import ValueTensor

/-! A simple tensor with a nonzero first factor detects the second factor
over a scalar field. The proof extends a linear functional only to the
finitely many first factors occurring in a derivation of tensor equality. -/
namespace MZV.BalancedTensor

open CutoffRing FiniteFieldAverage
variable {R : Type u} {S : Type v} [CutoffRing R] [CutoffRing S]

structure ScalarField (rat : R → Prop) : Prop where
  zero : rat 0
  one : rat 1
  add : ∀ {a b}, rat a → rat b → rat (a+b)
  neg : ∀ {a}, rat a → rat (-a)
  mul : ∀ {a b}, rat a → rat b → rat (a*b)
  inverse : ∀ {a}, rat a → a≠0 → ∃ b, rat b ∧ b*a=1

private theorem one_mulR (v : R) : 1*v=v := by rw [mul_comm,mul_one]

/-- Graph of a rational linear functional on a possibly proper subspace. -/
structure PartialForm (rat : R → Prop) where
  rel : R → R → Prop
  zero : rel 0 0
  add : ∀ {a b x y}, rel a x → rel b y → rel (a+b) (x+y)
  neg : ∀ {a x}, rel a x → rel (-a) (-x)
  smul : ∀ {c}, rat c → ∀ {a x}, rel a x → rel (c*a) (c*x)
  zero_unique : ∀ {x}, rel 0 x → x=0

def PartialForm.covers {rat : R → Prop} (g : PartialForm rat) (a : R) := ∃ x, g.rel a x

theorem PartialForm.unique {rat : R → Prop} (g : PartialForm rat) {a x y : R}
    (hx : g.rel a x) (hy : g.rel a y) : x=y := by
  have h := g.add hx (g.neg hy)
  rw [add_neg] at h
  have e := g.zero_unique h
  have r := congrArg (fun n : R => n+y) e
  simpa only [add_assoc,left_neg,add_zero,zero_add] using r

noncomputable def PartialForm.read {rat : R → Prop} (g : PartialForm rat) (a : R) : R := by
  classical
  exact if h : g.covers a then Classical.choose h else 0

theorem PartialForm.read_rel {rat : R → Prop} (g : PartialForm rat) {a x : R}
    (h : g.rel a x) : g.read a=x := by
  have v : g.covers a := ⟨_,h⟩
  rw [read,dif_pos v]
  exact g.unique (Classical.choose_spec v) h

private def atLine {rat : R → Prop} (F : ScalarField rat) (a : R) (ha : a≠0) : PartialForm rat where
  rel x c := rat c ∧ x=c*a
  zero := ⟨F.zero,(zero_mul _).symm⟩
  add hx hy := ⟨F.add hx.1 hy.1,by rw [hx.2,hy.2,add_mul]⟩
  neg hx := ⟨F.neg hx.1,by rw [hx.2,neg_mul]⟩
  smul := by
    rintro c hc x v ⟨hv,rfl⟩
    exact ⟨F.mul hc hv,(mul_assoc ..).symm⟩
  zero_unique := by
    intro c h
    apply Classical.byContradiction; intro ne
    obtain ⟨v,_,iv⟩ := F.inverse h.1 ne
    have e := congrArg (fun x => v*x) h.2
    change v*0=v*(c*a) at e
    rw [mul_zero,←mul_assoc,iv,one_mulR] at e
    exact ha e.symm

def Inc {rat : R → Prop} (g h : PartialForm rat) := ∀ {a x}, g.rel a x → h.rel a x

private local instance : Std.Associative (fun a b : R => a+b) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun a b : R => a+b) := ⟨add_comm⟩
private local instance : Std.Associative (fun a b : R => a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : R => a*b) := ⟨mul_comm⟩

private theorem negative_add (a b : R) : -(a+b)= -a + -b := by
  rw [←one_mulR (a+b),←neg_mul,mul_add,neg_mul,neg_mul,one_mulR,one_mulR]

private def extend {rat : R → Prop} (F : ScalarField rat) (g : PartialForm rat)
    (t : R) (absent : ¬g.covers t) : PartialForm rat where
  rel x y := ∃ u c, g.rel u y ∧ rat c ∧ x=u+c*t
  zero := ⟨0,0,g.zero,F.zero,by rw [zero_mul,add_zero]⟩
  add := by
    rintro _ _ _ _ ⟨u,c,hu,hc,rfl⟩ ⟨v,d,hv,hd,rfl⟩
    exact ⟨u+v,c+d,g.add hu hv,F.add hc hd,by rw [add_mul]; ac_rfl⟩
  neg := by
    rintro _ _ ⟨u,c,hu,hc,rfl⟩
    exact ⟨-u,-c,g.neg hu,F.neg hc,by rw [negative_add,neg_mul]⟩
  smul := by
    rintro r hr _ _ ⟨u,c,hu,hc,rfl⟩
    exact ⟨r*u,r*c,g.smul hr hu,F.mul hr hc,by rw [mul_add,mul_assoc]⟩
  zero_unique := by
    rintro b ⟨u,c,hu,hc,e⟩
    by_cases nz : c=0
    · subst c; rw [zero_mul,add_zero] at e
      exact g.zero_unique (e ▸ hu)
    · obtain ⟨d,rd,inv⟩ := F.inverse hc nz
      have h : c*t= -u := by
        have e' := congrArg (fun v : R => -u+v) e
        simpa only [add_zero,←add_assoc,left_neg,zero_add] using e'.symm
      have et : d*(-u)=t := by rw [←h,←mul_assoc,inv,one_mulR]
      exact False.elim (absent ⟨_,et ▸ g.smul rd (g.neg hu)⟩)

theorem cover_more {rat : R → Prop} (F : ScalarField rat) (g : PartialForm rat)
    (xs : List R) : ∃ h : PartialForm rat, Inc g h ∧ ∀ a∈xs, h.covers a := by
  classical
  induction xs generalizing g with
  | nil => exact ⟨g,fun h => h,by simp⟩
  | cons a xs ih =>
    by_cases seen : g.covers a
    · obtain ⟨h,inc,all⟩ := ih g
      exact ⟨h,inc,fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸
        (show h.covers a from ⟨_,inc (Classical.choose_spec seen)⟩)) (all b)⟩
    · let g' := extend F g a seen
      have incl : Inc g g' := fun {b x} h => ⟨b,0,h,F.zero,by rw [zero_mul,add_zero]⟩
      have new : g'.rel a 0 := ⟨0,1,g.zero,F.one,by rw [one_mulR,zero_add]⟩
      obtain ⟨h,sub,all⟩ := ih g'
      exact ⟨h,fun hh => sub (incl hh),fun b hb => (List.mem_cons.mp hb).elim
        (fun eq => eq ▸ (show h.covers a from ⟨0,sub new⟩)) (all b)⟩

noncomputable def evaluate {rat : R → Prop} (ρ : ScalarMap R S) (g : PartialForm rat) :
    Rows R S → S
  | [] => 0
  | (a,b)::rest => ρ.cast (g.read a)*b+evaluate ρ g rest

private theorem eval_append {rat : R → Prop} (ρ : ScalarMap R S) (g : PartialForm rat)
    (xs ys : Rows R S) : evaluate ρ g (xs++ys)=evaluate ρ g xs+evaluate ρ g ys := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons x xs ih => rcases x with ⟨a,b⟩; simp only [List.cons_append,evaluate,ih,add_assoc]

private theorem eval_perm {rat : R → Prop} (ρ : ScalarMap R S) (g : PartialForm rat)
    {xs ys : Rows R S} (p : xs.Perm ys) : evaluate ρ g xs=evaluate ρ g ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => rcases a with ⟨a,b⟩; simp only [evaluate,ih]
  | swap pairA pairB xs =>
    rcases pairA with ⟨a,b⟩; rcases pairB with ⟨c,d⟩
    simp only [evaluate,←add_assoc,add_comm (ρ.cast (g.read c)*d) (ρ.cast (g.read a)*b)]
  | trans _ _ h k => exact h.trans k

private theorem supported {rat : R → Prop} (ρ : ScalarMap R S) {s t : Rows R S}
    (h : EquivRows rat ρ.cast s t) :
    ∃ xs : List R, ∀ g : PartialForm rat, (∀ a∈xs, g.covers a) → evaluate ρ g s=evaluate ρ g t := by
  induction h with
  | perm p => exact ⟨[], fun g _ => eval_perm ρ g p⟩
  | symm _ ih =>
    obtain ⟨xs,h⟩ := ih; exact ⟨xs,fun g c => (h g c).symm⟩
  | trans _ _ ih jh =>
    obtain ⟨xs,h⟩ := ih; obtain ⟨ys,k⟩ := jh
    exact ⟨xs++ys, fun g c => (h g (fun _ m => c _ (List.mem_append_left _ m))).trans
      (k g (fun _ m => c _ (List.mem_append_right _ m)))⟩
  | join _ _ ih jh =>
    obtain ⟨xs,h⟩ := ih; obtain ⟨ys,k⟩ := jh
    refine ⟨xs++ys, fun g c => ?_⟩
    rw [eval_append,eval_append,h g (fun _ m => c _ (List.mem_append_left _ m)),
      k g (fun _ m => c _ (List.mem_append_right _ m))]
  | left a b t =>
    refine ⟨[a,b],fun g c => ?_⟩
    obtain ⟨x,hx⟩ := c a (by simp); obtain ⟨y,hy⟩ := c b (by simp)
    simp only [evaluate,g.read_rel (g.add hx hy),g.read_rel hx,g.read_rel hy,ρ.add,add_mul,add_zero]
  | right a s t =>
    exact ⟨[],fun g _ => by simp only [evaluate,mul_add,add_zero]⟩
  | left_zero t =>
    exact ⟨[],fun g _ => by simp only [evaluate,g.read_rel g.zero,ρ.zero,zero_mul,add_zero]⟩
  | right_zero a =>
    exact ⟨[],fun g _ => by simp only [evaluate,mul_zero,add_zero]⟩
  | balance r hr a s =>
    refine ⟨[a],fun g c => ?_⟩
    obtain ⟨x,hx⟩ := c a (by simp)
    simp only [evaluate,g.read_rel (g.smul hr hx),g.read_rel hx,ρ.mul,add_zero,←mul_assoc,
      mul_comm (ρ.cast r) (ρ.cast x)]

/-- Cancellation of a fixed nonzero left tensor factor over a field. -/
theorem simple_injective_over_scalars {rat : R → Prop} (F : ScalarField rat) (ρ : ScalarMap R S)
    {a : R} (ha : a≠0) {s t : S}
    (e : simple rat ρ.cast a s=simple rat ρ.cast a t) : s=t := by
  obtain ⟨xs,legitimate⟩ := supported ρ (Quotient.exact e)
  let start := atLine F a ha
  have line : start.rel a 1 := ⟨F.one,(one_mulR a).symm⟩
  obtain ⟨g,sub,all⟩ := cover_more F start xs
  have eq := legitimate g all
  change ρ.cast (g.read a)*s+0=ρ.cast (g.read a)*t+0 at eq
  rw [g.read_rel (sub line),ρ.one,mul_comm (1:S) s,mul_comm (1:S) t,mul_one,mul_one,
    add_zero,add_zero] at eq
  exact eq

theorem simple_injective {rat : R → Prop} (F : ScalarField rat) (ρ : ScalarMap R S)
    (_hd : ∀ x y : R, x≠0 → y≠0 → x*y≠0) {a : R} (ha : a≠0) {s t : S}
    (e : simple rat ρ.cast a s=simple rat ρ.cast a t) : s=t :=
  simple_injective_over_scalars F ρ ha e

end MZV.BalancedTensor
