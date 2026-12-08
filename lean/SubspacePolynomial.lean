import BinaryFrobenius

namespace MZV.BinarySubspace

open Thakur CutoffRing Carlitz
abbrev S := Series (Fin 2)

local instance : Std.Associative (fun a b : S => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : S => a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : S => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : S => a*b) := ⟨mul_comm⟩

theorem twice (x : S) : x+x=0 :=
  Series.ext (funext (fun n => (show ∀ a : Fin 2, a+a=0 by decide) (x.coeff n)))
theorem one_mul (x : S) : 1*x=x := (mul_comm _ _).trans (mul_one x)

def sq (a : S) := a*a
theorem sq_add (x y : S) : sq (x+y)=sq x+sq y := by
  rw [sq,add_mul,mul_add,mul_add,mul_comm y x,add_assoc,←add_assoc (x*y),twice,zero_add]
  rfl
theorem sq_mul (x y : S) : sq (x*y)=sq x*sq y := by unfold sq; ac_rfl

def frob (x : S) : Nat → S | 0 => x | d+1 => sq (frob x d)
def bracket (t : S) (d : Nat) := frob t d+t
def P (t : S) : Nat → S → S → S
  | 0,b,_ => b
  | d+1,b,c => sq (P t d b c)+(frob c d*P t d (seriesPow t d) 1)*P t d b c

def D (t : S) (d : Nat) := P t d (seriesPow t d) 1

theorem frob_one (d : Nat) : frob 1 d=1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [frob,ih,sq,mul_one]

private theorem br_next (t : S) (d : Nat) :
    bracket t (d+1)=(sq t+t)+sq (bracket t d) := by
  simp only [bracket,frob,sq_add]
  calc
    sq (frob t d)+t = (sq (frob t d)+t)+(sq t+sq t) := by rw [twice,add_zero]
    _ = _ := by ac_rfl

theorem P_add (t : S) (d : Nat) (x y c : S) :
    P t d (x+y) c = P t d x c + P t d y c := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [P,ih,sq_add,mul_add]; ac_rfl

theorem P_zero (t : S) (d : Nat) (c : S) : P t d 0 c=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [P,ih,sq,mul_zero,add_zero]

/-- One division-free step of the Carlitz shift recurrence. -/
private theorem shift_step (t A B C u : S) (hA : A=sq B+C*B) :
    sq (t*A+u*sq B)+(u*sq C)*(t*A+u*sq B)=
      t*(sq A+(u*sq C)*A)+((sq t+t)+sq u)*sq A := by
  have ha : sq A=sq (sq B)+sq C*sq B := by rw [hA,sq_add,sq_mul]
  calc
    _ = (sq t*sq A+t*((u*sq C)*A))+
        sq u*(sq (sq B)+sq C*sq B) := by
      have h1 : (u*sq C)*(t*A)=t*((u*sq C)*A) := by ac_rfl
      have h2 : (u*sq C)*(u*sq B)=sq u*(sq C*sq B) := by unfold sq; ac_rfl
      simp only [sq_add,sq_mul,mul_add,h1,h2]
      exact (show ∀ x y z w : S, (x+y)+(z+w)=(x+z)+(y+w) by intros; ac_rfl) _ _ _ _
    _ = (sq t*sq A+t*((u*sq C)*A))+sq u*sq A := by rw [←ha]
    _ = ((sq t*sq A+t*((u*sq C)*A))+sq u*sq A)+(t*sq A+t*sq A) := by rw [twice,add_zero]
    _ = _ := by simp only [mul_add,add_mul]; ac_rfl

/-- Simultaneously shift the subspace variable by t and evaluate at the
new basis element. Both identities are polynomial identities in F₂[[x]]. -/
theorem shift_and_norm (t : S) (d : Nat) :
    (∀ b c, P t (d+1) (t*b) c=t*P t (d+1) b c+bracket t (d+1)*sq (P t d b c)) ∧
    D t (d+1)=bracket t (d+1)*sq (D t d) := by
  have deduce (n : Nat)
      (shift : ∀ b c, P t (n+1) (t*b) c=t*P t (n+1) b c+bracket t (n+1)*sq (P t n b c)) :
      D t (n+1)=bracket t (n+1)*sq (D t n) := by
    have van : P t (n+1) (seriesPow t n) 1=0 := by
      change sq (D t n)+(frob 1 n*D t n)*D t n=0
      rw [frob_one,one_mul,sq,twice]
    change P t (n+1) (t*seriesPow t n) 1=_
    rw [shift,van,mul_zero,zero_add]
    rfl
  induction d with
  | zero =>
    suffices h : ∀ b c, P t 1 (t*b) c=t*P t 1 b c+bracket t 1*sq (P t 0 b c) from ⟨h,deduce 0 h⟩
    intro b c
    simp only [P,frob,seriesPow,mul_one,bracket,sq_mul]
    calc
      _ = (sq t*sq b+c*(t*b))+(t*sq b+t*sq b) := by rw [twice,add_zero]
      _ = _ := by simp only [add_mul,mul_add]; ac_rfl
  | succ d ih =>
    suffices h : ∀ b c, P t (d+1+1) (t*b) c=t*P t (d+1+1) b c+
        bracket t (d+1+1)*sq (P t (d+1) b c) from ⟨h,deduce (d+1) h⟩
    intro b c
    change sq (P t (d+1) (t*b) c)+(frob c (d+1)*D t (d+1))*P t (d+1) (t*b) c=
      t*(sq (P t (d+1) b c)+(frob c (d+1)*D t (d+1))*P t (d+1) b c)+_
    have coeff : frob c (d+1)*D t (d+1)=bracket t (d+1)*sq (frob c d*D t d) := by
      rw [frob,ih.2,sq_mul]; ac_rfl
    rw [ih.1,coeff,br_next t (d+1)]
    exact shift_step _ _ _ _ _ rfl

theorem P_scale (t : S) (d : Nat) (v c : S) :
    P t d (c*v) c=frob c d*P t d v 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change sq (P t d (c*v) c)+(frob c d*D t d)*P t d (c*v) c=
      frob c (d+1)*(sq (P t d v 1)+(frob 1 d*D t d)*P t d v 1)
    rw [ih,sq_mul,frob_one,one_mul,frob,mul_add]
    apply congrArg (fun z : S => sq (frob c d)*sq (P t d v 1)+z)
    unfold sq
    ac_rfl

abbrev X (k : Nat) : S := monomial k 1
def den (d : Nat) := P (X 1) d 1 (X 1)
def node (d : Nat) : S := 1+X (2^d-1)

theorem Xadd (a b : Nat) : X a*X b=X (a+b) := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change (if a≤n then (1:Fin 2)*(if n-a=b then 1 else 0) else 0)=(if n=a+b then 1 else 0)
  by_cases en : n=a+b
  · subst n; rw [if_pos (by omega),if_pos (by omega),if_pos rfl]; rfl
  · by_cases le : a≤n <;> simp [le,en,show n-a≠b ∨ ¬a≤n by omega] <;> split <;> simp_all <;> omega

theorem Xcancel (a : Nat) {f g : S} (h : X a*f=X a*g) : f=g := by
  apply Series.ext
  funext n
  have e := congrArg (fun v : S => v.coeff (a+n)) h
  simp only [X,monomial_mul_coeff, Nat.le_add_right, if_true, Nat.add_sub_cancel_left] at e
  simpa only [(by decide : ∀ b : Fin 2, 1*b=b)] using e

theorem Xfrob (a d : Nat) : frob (X a) d=X (2^d*a) := by
  induction d with
  | zero => simp [frob]
  | succ d ih => rw [frob,sq,ih,Xadd,Nat.pow_succ',Nat.mul_assoc,Nat.two_mul]

private theorem sqX (k : Nat) : sq (X k)=X (k+k) := Xadd _ _

theorem node_bracket (d : Nat) : bracket (X 1) d=X 1*node d := by
  have nz := Nat.pow_pos (by decide : 0<2) (n:=d)
  rw [bracket,Xfrob,Nat.mul_one,node,mul_add,mul_one,Xadd,show 1+(2^d-1)=2^d by omega,add_comm]

private theorem add_zero_eq {a b : S} (h : a+b=0) : a=b := by
  have e := congrArg (fun t : S => t+b) h
  simpa only [add_assoc,twice,add_zero,zero_add] using e

private theorem diag_zero (t : S) (d : Nat) : P t (d+1) t t=0 := by
  induction d with
  | zero => simp only [P,seriesPow,frob,mul_one,sq,twice]
  | succ d ih => simp only [P] at ih ⊢; rw [ih,sq,mul_zero,mul_zero,add_zero]

theorem den_step (d : Nat) : den (d+1)=node (d+1)*sq (den d) := by
  apply Xcancel 1
  have hh := (shift_and_norm (X 1) d).1 1 (X 1)
  rw [mul_one,diag_zero,node_bracket, mul_assoc] at hh
  exact add_zero_eq hh.symm

theorem norm_den (d : Nat) : D (X 1) d=X (2^d-1)*den d := by
  induction d with
  | zero => change (1:S)=1*1; simp [mul_one]
  | succ d ih =>
    rw [(shift_and_norm (X 1) d).2,ih,sq_mul,sqX,node_bracket,den_step]
    have nz := Nat.pow_pos (by decide : 0<2) (n:=d)
    have eqn : 2^(d+1)-1=1+((2^d-1)+(2^d-1)) := by rw [Nat.pow_succ]; omega
    rw [eqn,←Xadd 1 ((2^d-1)+(2^d-1))]; ac_rfl

def deriv (t c : S) : Nat → S
  | 0 => 1
  | d+1 => (frob c d*D t d)*deriv t c d

theorem factor_split (t : S) (d : Nat) (b c : S) :
    P t (d+1) b c=P t d b c*P t d (b+c*seriesPow t d) c := by
  rw [P_add,P_scale,mul_add]
  change sq _+_ = _+_
  rw [sq, mul_comm (P t d b c) (frob c d*P t d (seriesPow t d) 1)]

end MZV.BinarySubspace

