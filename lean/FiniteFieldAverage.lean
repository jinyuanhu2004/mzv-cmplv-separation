import FieldMoments
import CarlitzSeries

namespace MZV.FiniteFieldAverage

open CutoffRing Thakur FieldMoments

variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]

theorem one_mul (x : R) : 1*x=x := (mul_comm _ _).trans (mul_one _)
theorem add_cancel {a b c : R} (h : a+c=b+c) : a=b := by
  simpa only [add_assoc,add_neg,add_zero] using congrArg (fun v : R => v + -c) h
theorem left_neg (a : R) : -a+a=0 := (add_comm _ _).trans (add_neg a)
theorem neg_unique {a b : R} (h : a+b=0) : a= -b :=
  add_cancel (h.trans (left_neg b).symm)
theorem negneg (a : R) : - -a=a := (neg_unique (add_neg a)).symm
theorem neg_zero : -(0:R)=0 := (neg_unique (add_zero _)).symm
theorem neg_mul (a b : R) : (-a)*b= -(a*b) := by
  apply neg_unique
  rw [←add_mul,left_neg,zero_mul]
theorem mul_neg (a b : R) : a*(-b)= -(a*b) := by rw [mul_comm,neg_mul,mul_comm]
theorem sub_mul (a b c : R) : (a-b)*c=a*c-b*c := by rw [sub_eq_add_neg,add_mul,neg_mul,sub_eq_add_neg]
theorem mul_sub (a b c : R) : a*(b-c)=a*b-a*c := by rw [mul_comm,sub_mul,mul_comm b,mul_comm c]
theorem sub_chain (a b c : R) : (a-b)+(b-c)=a-c := by
  simp only [sub_eq_add_neg,add_assoc]
  rw [←add_assoc (-b) b,left_neg,zero_add]
theorem sub_plus (a b : R) : a-b+b=a := by rw [sub_eq_add_neg,add_assoc,left_neg,add_zero]
theorem sub_sub (a b c : R) : (a-c)-(b-c)=a-b := by
  apply add_cancel (c:=(b-c))
  rw [sub_plus]
  exact (sub_chain a b c).symm

structure ScalarMap (K : Type u) (R : Type v) [CutoffRing K] [CutoffRing R] where
  cast : K → R
  zero : cast 0=0
  one : cast 1=1
  add : ∀ a b, cast (a+b)=cast a+cast b
  mul : ∀ a b, cast (a*b)=cast a*cast b

theorem ScalarMap.neg (C : ScalarMap K R) (a : K) : C.cast (-a)= -C.cast a := by
  apply neg_unique
  rw [←C.add,left_neg,C.zero]

theorem ScalarMap.pow (C : ScalarMap K R) (a : K) (k : Nat) :
    C.cast (powK a k)=powK (C.cast a) k := by
  induction k with
  | zero => exact C.one
  | succ k ih => rw [powK,C.mul,ih,powK]

def trace {α : Type s} (L : List α) (g : α → R) : R :=
  L.foldr (fun a z => g a+z) 0

theorem trace_congr {α : Type s} (L : List α) (f g : α → R) (h : ∀ a∈L, f a=g a) :
    trace L f=trace L g := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg₂' (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
where
  congrArg₂' {a b c d : R} (h : a=b) (h' : c=d) : a+c=b+d := h ▸ h' ▸ rfl

theorem trace_add {α : Type s} (L : List α) (f g : α → R) :
    trace L (fun a => f a+g a)=trace L f+trace L g := by
  induction L with
  | nil => exact (add_zero _).symm
  | cons a L ih =>
    change (f a+g a)+trace L _=(f a+trace L f)+(g a+trace L g)
    rw [ih,add_assoc,←add_assoc (g a),add_comm (g a),add_assoc,←add_assoc]

theorem trace_mul {α : Type s} (L : List α) (c : R) (f : α → R) :
    trace L (fun a => c*f a)=c*trace L f := by
  induction L with
  | nil => exact (mul_zero _).symm
  | cons a L ih => change c*f a+trace L _=c*(f a+trace L f); rw [ih,mul_add]

theorem trace_zero {α : Type s} (L : List α) : trace L (fun _ => (0:R))=0 := by
  induction L with
  | nil => rfl
  | cons a L ih => exact (congrArg (fun z : R => 0+z) ih).trans (add_zero _)

theorem trace_map {α : Type s} {β : Type w} (L : List α) (g : α → β) (f : β → R) :
    trace (L.map g) f=trace L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (fun z : R => f (g a)+z) ih

theorem trace_perm {α : Type s} {L M : List α} (h : L.Perm M) (f : α → R) :
    trace L f=trace M f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun z : R => f a+z) ih
  | swap a b L => exact (add_assoc _ _ _).symm.trans ((congrArg (·+trace L f) (add_comm _ _)).trans (add_assoc _ _ _))
  | trans _ _ ih ih' => exact ih.trans ih'

theorem trace_cast (C : ScalarMap K R) (L : List K) (f : K → K) :
    trace L (fun a => C.cast (f a))=C.cast (fieldSum f L) := by
  induction L with
  | nil => exact C.zero.symm
  | cons a L ih => change C.cast _+trace L _=C.cast (_+_); rw [ih,C.add]

def geom (x y : R) : Nat → R
  | 0 => 0
  | n+1 => powK x n+y*geom x y n

theorem geom_factor (x y : R) (n : Nat) : (x-y)*geom x y n=powK x n-powK y n := by
  induction n with
  | zero => simp only [geom,mul_zero,powK,sub_eq_add_neg,add_neg]
  | succ n ih =>
    rw [geom,mul_add,sub_mul,mul_comm y (geom x y n),←mul_assoc,ih,sub_mul]
    rw [mul_comm (powK x n) y,mul_comm (powK y n) y,sub_chain,powK,powK]

theorem fixed (A : Alphabet K) (hq : 1<A.elems.length) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (a : K) : powK a A.elems.length=a := by
  rw [show A.elems.length=(A.elems.length-1)+1 by omega,powK]
  by_cases nz : a=0
  · simp [nz,zero_mul]
  · rw [fermat A hOne hd nz,mul_one]

theorem block_factor (C : ScalarMap K R) (A : Alphabet K) (hq : 1<A.elems.length) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (x v : R) (a : K) :
    (x-C.cast a*v)*(geom x (C.cast a*v) A.elems.length-powK v (A.elems.length-1))=
      powK x A.elems.length-x*powK v (A.elems.length-1) := by
  rw [mul_sub,geom_factor,sub_mul,pow_mul,←C.pow,fixed A hq hOne hd]
  have eq : (C.cast a*v)*powK v (A.elems.length-1)=C.cast a*powK v A.elems.length := by
    rw [mul_assoc,show v*powK v (A.elems.length-1)=powK v A.elems.length from
      (congrArg (powK v) (show (A.elems.length-1)+1=A.elems.length by omega))]
  rw [eq,sub_sub]

private theorem trace_constant (C : ScalarMap K R) (A : Alphabet K) (v : R) :
    trace A.elems (fun _ => v)=0 := by
  have h : (fun _ : K => v)=(fun a : K => v*C.cast (powK a 0)) := by funext a; rw [powK,C.one,mul_one]
  rw [h,trace_mul,trace_cast]
  change v*C.cast (moment A 0)=0
  rw [moment_zero,C.zero,mul_zero]

private theorem trace_geom (C : ScalarMap K R) (A : Alphabet K) (hq : 1<A.elems.length)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (x v : R)
    (n k : Nat) (hkn : k+n=A.elems.length-1) :
    trace A.elems (fun a => C.cast (powK a k)*geom x (C.cast a*v) (n+1))= -powK v n := by
  induction n generalizing k with
  | zero =>
    have he : k=A.elems.length-1 := by omega
    subst k
    simp only [geom,powK,mul_zero,add_zero,mul_one,trace_cast]
    change C.cast (moment A (A.elems.length-1))= -1
    rw [moment_formula A hq hOne hd,if_pos ⟨by omega,Nat.dvd_refl _⟩,C.neg,C.one]
  | succ n ih =>
    have hrow : (fun a => C.cast (powK a k)*geom x (C.cast a*v) (n+1+1)) =
        fun a => powK x (n+1)*C.cast (powK a k) +
          v*(C.cast (powK a (k+1))*geom x (C.cast a*v) (n+1)) := by
      funext a
      rw [geom,mul_add,mul_comm (C.cast (powK a k)) (powK x (n+1)),show powK a (k+1)=a*powK a k from rfl,C.mul]
      exact congrArg (fun z : R => powK x (n+1)*C.cast (powK a k)+z) (by
        letI : Std.Associative (fun a b : R => a*b) := ⟨mul_assoc⟩
        letI : Std.Commutative (fun a b : R => a*b) := ⟨mul_comm⟩
        ac_rfl)
    rw [hrow,trace_add,trace_mul,trace_mul,trace_cast,ih (k+1) (by omega)]
    change powK x _*C.cast (moment A k)+_=_
    have fail : ¬ (0<k ∧ A.elems.length-1 ∣ k) := by
      rintro ⟨hk,dv⟩
      have := Nat.le_of_dvd hk dv
      omega
    rw [moment_formula A hq hOne hd,if_neg fail,C.zero,mul_zero,zero_add,mul_neg]
    rfl

/-- A common multiplier for all terms in a finite-field line sum.
Neither the inputs nor the output need to be invertible. -/
theorem finite_field_line (C : ScalarMap K R) (A : Alphabet K) (hq : 1<A.elems.length)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (x v : R) :
    ∃ T : K → R,
      (∀ a, (x+C.cast a*v)*T a=powK x A.elems.length-powK v (A.elems.length-1)*x) ∧
      trace A.elems T= -powK v (A.elems.length-1) := by
  let q := A.elems.length
  let F (a : K) := geom x (C.cast a*v) q-powK v (q-1)
  refine ⟨fun a => F (-a),?_,?_⟩
  · intro a
    have fact := block_factor C A hq hOne hd x v (-a)
    rw [C.neg,neg_mul,sub_eq_add_neg x,negneg,mul_comm x (powK v _)] at fact
    simpa only [F,q,C.neg,neg_mul] using fact
  · rw [← trace_map A.elems (fun a : K => -a) F,trace_perm (map_perm A (fun a : K => -a)
        (fun e => by simpa only [negneg] using congrArg (fun b : K => -b) e)) F]
    have hg := trace_geom C A hq hOne hd x v (q-1) 0 (by simp [q])
    simp only [powK,C.one,one_mul,show q-1+1=q by dsimp [q]; omega] at hg
    change trace A.elems (fun a => geom x (C.cast a*v) q-powK v (q-1))=_
    simp only [sub_eq_add_neg,trace_add,trace_constant C A,add_zero]
    exact hg

end MZV.FiniteFieldAverage

