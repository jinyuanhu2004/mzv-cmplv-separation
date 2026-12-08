import StuffleCoproduct
import FiniteFieldAverage

namespace MZV.WordConvolution
open WordCuts CutoffRing Carlitz.Stuffle
variable {X : Type u} {R : Type v}

/-- All nonterminal cuts together with the proof that the right part is nonempty. -/
def before [Zero X] [Add X] : (w : Word) → ((l r : Word)→w=l++r→r≠[]→X) → X
  | [], _ => 0
  | a::t, k => k [] (a::t) rfl (by simp)+before t (fun l r e => k (a::l) r (congrArg (List.cons a) e))

theorem before_agree [Zero X] [Add X] (w : Word) (k j : (l r : Word)→w=l++r→r≠[]→X)
    (eq : ∀ l r e ne, k l r e ne=j l r e ne) : before w k=before w j := by
  congr 1; funext l r e ne; exact eq l r e ne

def convolution [CutoffRing R] (f g : Word → R) (w : Word) : R :=
  cutSum (fun l r => f l*g r) w

def inverse [CutoffRing R] (f : Word→R) (w : Word) : R :=
  if w=[] then 1 else -(before w (fun l r _eq _ne => inverse f l*f r))
termination_by w.length
decreasing_by
  have h := congrArg List.length _eq
  rw [List.length_append] at h
  have := List.length_pos_iff.mpr _ne
  omega

theorem inv_nil [CutoffRing R] (f : Word→R) : inverse f []=1 := by rw [inverse,if_pos rfl]

theorem sum_terminal [Zero X] [Add X] (z : ∀ x : X, 0+x=x)
    (assoc : ∀ a b c : X, (a+b)+c=a+(b+c)) (k : Kernel X) (w : Word) :
    cutSum k w=before w (fun l r _ _ => k l r)+k w [] := by
  induction w generalizing k with
  | nil => exact (z _).symm
  | cons a w ih =>
    rw [cutSum,before,ih (fun l r => k (a::l) r),assoc]

theorem inv_convolution [CutoffRing R] (f : Word→R) (uf : f []=1) (w : Word) :
    convolution (inverse f) f w=if w=[] then 1 else 0 := by
  by_cases e : w=[]
  · subst w; change inverse f []*f []=_; rw [inv_nil,uf,mul_one,if_pos rfl]
  · rw [convolution,sum_terminal zero_add add_assoc]
    change before w _+inverse f w*f []=_
    conv => lhs; rhs; lhs; rw [inverse,if_neg e]
    rw [uf,mul_one,add_neg,if_neg e]

section Cut
variable [Add X] [Std.Associative (fun x y : X => x+y)] [Std.Commutative (fun x y : X => x+y)]

/-- Cutting twice enumerates the same three consecutive factors in either order. -/
theorem three_cuts (w : Word) (k : Word→Word→Word→X) :
    cutSum (fun l x => cutSum (k l) x) w =
    cutSum (fun p r => cutSum (fun l m => k l m r) p) w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [cutSum]
    rw [ih (fun l m r => k (a::l) m r),
      cut_add (fun l r => k [] (a::l) r) (fun p r => cutSum (fun l m => k (a::l) m r) p)]
    ac_rfl

theorem cut_append (v : Word) (a : Nat) (t : Word) (k : Kernel X) :
    cutSum k (v++a::t)=cutSum (fun l r => k l (r++a::t)) v+
      cutSum (fun l r => k (v++a::l) r) t := by
  induction v generalizing k with
  | nil => simp [cutSum]
  | cons x v ih =>
    simp only [List.cons_append,cutSum]
    rw [ih (fun l r => k (x::l) r)]
    ac_rfl

theorem interchange (w t : Word) (k : Word→Word→Word→Word→X) :
    cutSum (fun l r => cutSum (k l r) t) w=cutSum (fun m s => cutSum (fun l r => k l r m s) w) t := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [cutSum]
    rw [ih (fun l r m s => k (a::l) r m s),cut_add (k [] (a::w)) (fun m s => cutSum (fun l r => k (a::l) r m s) w)]

end Cut

theorem cut_property [Add X] (w : Word) (k : Kernel X) (P : X→Prop)
    (plus : ∀ {a b}, P a→P b→P (a+b)) (each : ∀ l r, w=l++r → P (k l r)) : P (cutSum k w) := by
  induction w generalizing k with
  | nil => exact each [] [] rfl
  | cons a w ih =>
    exact plus (each [] (a::w) rfl) (ih (fun l r => k (a::l) r) (fun l r eq => each (a::l) r (congrArg (List.cons a) eq)))

theorem before_property [Zero X] [Add X] (w : Word) (k : (l r : Word)→w=l++r→r≠[]→X) (P : X→Prop)
    (zero : P 0) (plus : ∀ {a b}, P a→P b→P (a+b)) (each : ∀ l r e ne, P (k l r e ne)) :
    P (before w k) := by
  induction w with
  | nil => exact zero
  | cons a w ih =>
    exact plus (each [] (a::w) rfl (by simp)) (ih _ (fun l r e ne => each (a::l) r (congrArg (List.cons a) e) ne))

theorem sum_append (a b : Word) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

theorem cut_initial [Zero X] [Add X] (right : ∀ x : X, x+0=x) (w : Word)
    (g : Word→X) : cutSum (fun l r => if l=[] then g r else 0) w=g w := by
  have allZero (v : Word) : cutSum (fun _ _ => (0:X)) v=0 := by
    induction v with
    | nil => rfl
    | cons a t ih => rw [cutSum,ih,right]
  cases w with
  | nil => rfl
  | cons a t => simp only [cutSum,if_true,if_pos rfl,List.cons_ne_nil,if_false,allZero,right]

theorem cut_terminal [Zero X] [Add X] (left : ∀ x : X, 0+x=x) (w : Word)
    (g : Word→X) : cutSum (fun l r => if r=[] then g l else 0) w=g w := by
  induction w generalizing g with
  | nil => rfl
  | cons a t ih =>
    rw [cutSum,if_neg (by simp),left,ih (fun l => g (a::l))]

section Rel
variable {S : Type w} [CutoffRing R] [CutoffRing S] (H : R→S→Prop)

theorem before_related (hz : H 0 0) (ha : ∀ {a b c d}, H a b→H c d→H (a+c) (b+d))
    (w : Word) (F : (l r : Word)→w=l++r→r≠[]→R) (G : (l r : Word)→w=l++r→r≠[]→S)
    (each : ∀ l r e ne, H (F l r e ne) (G l r e ne)) : H (before w F) (before w G) := by
  induction w with
  | nil => exact hz
  | cons a w ih => exact ha (each [] (a::w) rfl (by simp)) (ih _ _ (fun l r e ne =>
      each (a::l) r (congrArg (List.cons a) e) ne))

theorem cut_related (add : ∀ {a b c d}, H a b→H c d→H (a+c) (b+d))
    (w : Word) (F : Kernel R) (G : Kernel S) (each : ∀ l r, w=l++r → H (F l r) (G l r)) :
    H (cutSum F w) (cutSum G w) := by
  induction w generalizing F G with
  | nil => exact each [] [] rfl
  | cons a w ih => exact add (each [] (a::w) rfl) (ih _ _ (fun l r eq =>
      each (a::l) r (congrArg (List.cons a) eq)))

structure RingRelation : Prop where
  zero : H 0 0
  one : H 1 1
  neg : ∀ {a b}, H a b → H (-a) (-b)
  add : ∀ {a b c d}, H a b→H c d→H (a+c) (b+d)
  mul : ∀ {a b c d}, H a b→H c d→H (a*c) (b*d)

theorem inv_related (laws : RingRelation H) (F : Word→R) (G : Word→S)
    (same : ∀ w, Positive w → H (F w) (G w)) (w : Word) (pos : Positive w) :
    H (inverse F w) (inverse G w) := by
  by_cases nil : w=[]
  · subst w;rw [inv_nil,inv_nil]; exact laws.one
  rw [inverse.eq_def F w,inverse.eq_def G w,if_neg nil,if_neg nil]
  apply laws.neg
  apply before_related H laws.zero laws.add
  intro l r eq ne
  have shorter : l.length<w.length := by rw [eq,List.length_append]; have := List.length_pos_iff.mpr ne;omega
  exact laws.mul (inv_related laws F G same l (fun a ha => pos a (eq ▸ List.mem_append_left _ ha)))
    (same r (fun a ha => pos a (eq ▸ List.mem_append_right _ ha)))
termination_by w.length
end Rel

theorem inverse_unique [CutoffRing R] (f g : Word→R) (unit : f []=1)
    (inv : ∀ w, convolution g f w=if w=[] then 1 else 0) (w : Word) : g w=inverse f w := by
  by_cases e : w=[]
  · subst w; have eq := inv [];change g []*f []=1 at eq; rw [unit,mul_one] at eq; rw [inv_nil,eq]
  · have eq := inv w
    rw [convolution,sum_terminal zero_add add_assoc,if_neg e] at eq
    change before w _+g w*f []=0 at eq
    rw [unit,mul_one] at eq
    rw [inverse.eq_def f w,if_neg e]
    have b := FiniteFieldAverage.neg_unique ((add_comm ..).trans eq)
    apply b.trans; apply congrArg Neg.neg; apply before_agree
    intro l r split ne
    have shorter : l.length<w.length := by rw [split,List.length_append]; have := List.length_pos_iff.mpr ne;omega
    rw [inverse_unique f g unit inv l]
termination_by w.length

end MZV.WordConvolution
