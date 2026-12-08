import WordConvolution

/-! Finite strict cutoffs and their inverse for convolution on words. -/
namespace MZV.WeakFinite
open CutoffRing WordCuts WordConvolution Carlitz.Stuffle FiniteFieldAverage
variable {R : Type u} [CutoffRing R]
private local instance : Std.Associative (fun a b : R => a+b) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun a b : R => a+b) := ⟨add_comm⟩
private local instance : Std.Associative (fun a b : R => a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : R => a*b) := ⟨mul_comm⟩

/-- Negating one factor for each letter builds the convolution inverse.
The weak degrees lie below N, with the largest degree first in revWeak. -/
def revWeak (S : Nat→Nat→R) (N : Nat) : Word → R
  | [] => 1
  | a::t => degreeSum (fun n => -(S n a)*revWeak S (n+1) t) N

def weak (S : Nat→Nat→R) (N : Nat) (w : Word) := revWeak S N w.reverse

theorem weak_snoc (S : Nat→Nat→R) (N a : Nat) (P : Word) :
    weak S (N+1) (P++[a])=weak S N (P++[a])+ -(weak S (N+1) P*S N a) := by
  simp only [weak,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,revWeak,degreeSum]
  rw [neg_mul,mul_comm (S N a)]

private theorem add_sub (x y : R) : x+y-x=y := by rw [sub_eq_add_neg,add_comm x y,add_assoc,add_neg,add_zero]
private theorem negsum (x y : R) : -(x+y)= -x + -y := by
  apply Eq.symm; apply neg_unique
  calc -x + -y + (x+y) = (-x+x)+(-y+y) := by ac_rfl
       _ = 0 := by rw [left_neg,left_neg,add_zero]

private theorem difference (a b x y : R) : a*x=b*y+((a-b)*y+a*(x-y)) := by
  rw [sub_mul,mul_sub,sub_eq_add_neg,sub_eq_add_neg]
  calc a*x=(b*y + -(b*y))+(a*y + -(a*y))+a*x := by rw [add_neg,add_neg,zero_add,zero_add]
       _ = _ := by ac_rfl

private theorem cancel_pair (A B C D : R) : (A+B)+(C+(-B+D))=A+C+D := by
  calc (A+B)+(C+(-B+D))=(A+C+D)+(B+ -B) := by ac_rfl
       _=_ := by rw [add_neg,add_zero]

def mixed (S : Nat→Nat→R) (N : Nat) (P T : Word) :=
  cutSum (fun l r => weak S N l*cutoff S N (r++T)) P

private theorem step_from (S : Nat→Nat→R) (N : Nat) (v w T : Word) :
    CoactionSupport.deconcat (fun l r => weak S (N+1) l*cutoff S (N+1) (r++T)) v w=
    CoactionSupport.deconcat (fun l r => weak S N l*cutoff S N (r++T)) v w+
      ((weak S (N+1) v-weak S N v)*cutoff S N (w++T)+
      weak S (N+1) (v++w)*(cutoff S (N+1) T-cutoff S N T)) := by
  induction w generalizing v with
  | nil => simpa only [CoactionSupport.deconcat,List.nil_append,List.append_nil] using
        difference (weak S (N+1) v) (weak S N v) (cutoff S (N+1) T) (cutoff S N T)
  | cons a w ih =>
    let v' := v++[a]
    let X := cutoff S N ((a::w)++T)
    let Y := cutoff S N (w++T)
    let b := weak S (N+1) v*(S N a*Y)
    let E := weak S (N+1) (v++a::w)*(cutoff S (N+1) T-cutoff S N T)
    let rest := CoactionSupport.deconcat (fun l r => weak S N l*cutoff S N (r++T)) v' w
    have join : v'++w=v++a::w := by simp [v',List.append_assoc]
    have flip : (weak S (N+1) v'-weak S N v')*Y= -b := by
      rw [show weak S (N+1) v'=weak S N v' + -(weak S (N+1) v*S N a) from weak_snoc ..,add_sub,neg_mul,mul_assoc]
    have old : weak S N v*X+(weak S (N+1) v-weak S N v)*X=weak S (N+1) v*X := by
      rw [←add_mul,add_comm (weak S N v),sub_plus]
    simp only [CoactionSupport.deconcat]
    rw [ih v']
    change weak S (N+1) v*(X+S N a*Y)+(rest+((weak S (N+1) v'-weak S N v')*Y+
      weak S (N+1) (v'++w)*(cutoff S (N+1) T-cutoff S N T)))=_
    rw [mul_add,flip,join]
    change (weak S (N+1) v*X+b)+(rest+(-b+E))=
      (weak S N v*X+rest)+((weak S (N+1) v-weak S N v)*X+E)
    rw [cancel_pair,←old]
    ac_rfl

theorem mixed_step (S : Nat→Nat→R) (N : Nat) (P T : Word) :
    mixed S (N+1) P T=mixed S N P T+weak S (N+1) P*(cutoff S (N+1) T-cutoff S N T) := by
  have e := step_from S N [] P T
  have equiv (n : Nat) : CoactionSupport.deconcat (fun l r => weak S n l*cutoff S n (r++T)) [] P=mixed S n P T := by
    simpa only [List.nil_append,mixed] using
      (as_deconcat (fun l r => weak S n l*cutoff S n (r++T)) [] P).symm
  rw [equiv,equiv] at e
  change _= _+(((1:R)-1)*_+_) at e
  simpa only [sub_eq_add_neg,add_neg,zero_mul,zero_add,List.nil_append] using e

private theorem weak_zero (S : Nat→Nat→R) (w : Word) : weak S 0 w=if w=[] then 1 else 0 := by
  cases eq : w.reverse with
  | nil => have e : w=[] := by simpa using congrArg List.reverse eq
           subst w; rfl
  | cons a t => have nw : w≠[] := fun z => by simp [z] at eq
                rw [weak,eq,if_neg nw]; rfl

theorem mixed_zero (S : Nat→Nat→R) (P T : Word) : mixed S 0 P T=if P++T=[] then 1 else 0 := by
  unfold mixed
  have form (l r : Word) : weak S 0 l*cutoff S 0 (r++T) =
      if l=[] then cutoff S 0 (r++T) else 0 := by
    rw [weak_zero]; split <;> first | exact one_mul _ | exact zero_mul _
  simp only [form,cut_initial add_zero]
  cases eq : P++T with
  | nil => rfl
  | cons => rfl

theorem inverse_identity (S : Nat→Nat→R) (N : Nat) (w : Word) :
    convolution (weak S N) (cutoff S N) w=if w=[] then 1 else 0 := by
  have eq (n : Nat) : mixed S n w []=if w=[] then 1 else 0 := by
    induction n with
    | zero => simpa using mixed_zero S w []
    | succ n ih =>
      rw [mixed_step,ih]
      change _+(weak S (n+1) w)*((1:R)-1)=_
      rw [sub_eq_add_neg,add_neg,mul_zero,add_zero]
  simpa only [mixed,List.append_nil,convolution] using eq N

theorem mixed_sum (S : Nat→Nat→R) (N a : Nat) (P E : Word) :
    mixed S N P (a::E)=degreeSum (fun n => weak S (n+1) P*(S n a*cutoff S n E)) N := by
  induction N with
  | zero => rw [mixed_zero,if_neg (by simp)];rfl
  | succ N ih => rw [mixed_step,cutoff_succ_cons,add_sub,ih,degreeSum]

end MZV.WeakFinite
