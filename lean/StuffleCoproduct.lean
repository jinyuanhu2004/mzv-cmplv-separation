import CarlitzStuffle
import CoactionSupport

namespace MZV.Carlitz.Stuffle
open WordCuts

variable {R : Type u} [Zero R] [Add R]
abbrev Kernel (R : Type u) := Word → Word → R

/-- A cut is read by its prefix and suffix, including both endpoints. -/
def cutSum (k : Kernel R) : Word → R
  | [] => k [] []
  | a::t => k [] (a::t)+cutSum (fun l r => k (a::l) r) t

omit [Zero R] in
theorem as_deconcat (k : Kernel R) (l w : Word) :
    cutSum (fun v r => k (l++v) r) w=CoactionSupport.deconcat k l w := by
  induction w generalizing l with
  | nil => simp [cutSum,CoactionSupport.deconcat]
  | cons a w ih =>
    simp only [cutSum,CoactionSupport.deconcat,List.append_nil]
    rw [←ih]
    congr 1
    simp [List.append_assoc]

theorem sum_preserve {S : Type v} [Zero S] [Add S] {X : Type w}
    (F : R→S) (fz : F 0=0) (fa : ∀ x y, F (x+y)=F x+F y) (g : X→R) (l : List X) :
    F (summap g l)=summap (fun x => F (g x)) l := by
  induction l with
  | nil => exact fz
  | cons a l ih => simp only [summap,fa,ih]

theorem sum_agree {X : Type v} {f g : X→R} (l : List X) (h : ∀ x∈l, f x=g x) :
    summap f l=summap g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [summap,summap,h _ (List.mem_cons_self ..),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

omit [Zero R] in
theorem cut_agree (w : Word) (f g : Kernel R) (h : ∀ u v, w=u++v → f u v=g u v) :
    cutSum f w=cutSum g w := by
  induction w generalizing f g with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    rw [cutSum,cutSum,h [] (a::w) rfl,ih (fun l r => f (a::l) r) (fun l r => g (a::l) r)
      (fun l r eq => h (a::l) r (congrArg (List.cons a) eq))]

omit [Zero R] in
theorem cut_preserve {S : Type v} [Add S] (F : R→S) (fa : ∀ x y, F (x+y)=F x+F y)
    (g : Kernel R) (w : Word) : F (cutSum g w)=cutSum (fun l r => F (g l r)) w := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih => rw [cutSum,fa,ih (fun l r => g (a::l) r),cutSum]

variable [Std.Associative (fun x y : R => x+y)] [Std.Commutative (fun x y : R => x+y)]

omit [Zero R] in
theorem cut_add (g h : Kernel R) (w : Word) :
    cutSum (fun l r => g l r+h l r) w=cutSum g w+cutSum h w := by
  induction w generalizing g h with
  | nil => rfl
  | cons a w ih =>
    simp only [cutSum]
    rw [ih (fun l r => g (a::l) r) (fun l r => h (a::l) r)]
    ac_rfl

theorem sum_add (z : ∀ x : R, x+0=x) {X : Type v} (g h : X→R) (v : List X) :
    summap (fun x => g x+h x) v=summap g v+summap h v := by
  induction v with
  | nil => exact (z 0).symm
  | cons t v ih => simp only [summap,ih]; ac_rfl

/-- Deconcatenating a product with a singleton puts that singleton either in
the prefix product or the suffix product. This identity retains multiplicities. -/
theorem insert_cuts (z : ∀ x : R, x+0=x) (c : Nat) (k : Kernel R) (w : Word) :
    summap (cutSum k) (insert c w)=cutSum (fun l r =>
      summap (fun v => k v r) (insert c l)+summap (k l) (insert c r)) w := by
  induction w generalizing k with
  | nil => simp only [insert,summap,cutSum,z]; ac_rfl
  | cons a w ih =>
    let A : Kernel R := fun l r => k (a::l) r
    let B : Kernel R := fun l r => k (c::a::l) r
    let D : Kernel R := fun l r => k ((c+a)::l) r
    let P : Kernel R := fun l r => summap (fun v => A v r) (insert c l)
    let Q : Kernel R := fun l r => summap (A l) (insert c r)
    have main : summap (fun v => cutSum k (a::v)) (insert c w)=
      summap (fun v => k [] (a::v)) (insert c w)+cutSum (fun l r => P l r+Q l r) w := by
      change summap (fun v => k [] (a::v)+cutSum A v) (insert c w)=_
      rw [sum_add z,ih A]
    have expand : cutSum (fun l r => B l r+(D l r+P l r)+Q l r) w =
        cutSum B w+(cutSum D w+cutSum (fun l r => P l r+Q l r) w) := by
      rw [←cut_add D (fun l r => P l r+Q l r),←cut_add B (fun l r => D l r+(P l r+Q l r))]
      apply congrArg (fun k => cutSum k w); funext l r; ac_rfl
    simp only [insert,summap,sum_map,cutSum,z]
    change _+(_+summap (fun v => cutSum k (a::v)) (insert c w)) =
      _+cutSum (fun l r => B l r+(D l r+P l r)+Q l r) w
    rw [main,expand]; dsimp only [B,D]; ac_rfl

end MZV.Carlitz.Stuffle
