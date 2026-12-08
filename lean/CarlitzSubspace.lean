import FiniteFieldAverage

namespace MZV.CarlitzSubspace

open CutoffRing FieldMoments FiniteFieldAverage

variable {R : Type u} [CutoffRing R]

/-- The q-th power map with its additive Frobenius identity. -/
structure Frobenius (R : Type u) [CutoffRing R] (q : Nat) : Prop where
  size : 1<q
  add : ∀ a b : R, powK (a+b) q=powK a q+powK b q

theorem pow_zero_base {q : Nat} (p : 0<q) : powK (0:R) q=0 := by
  cases q with
  | zero => omega
  | succ q => exact zero_mul _

theorem pow_one_base (q : Nat) : powK (1:R) q=1 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [powK,ih,mul_one]

theorem pow_iters (x : R) (a b : Nat) : powK (powK x a) b=powK x (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [powK,ih,Nat.mul_succ, FieldMoments.pow_add,mul_comm]

theorem pow_swap (x : R) (a b : Nat) : powK (powK x a) b=powK (powK x b) a := by
  rw [pow_iters,pow_iters,Nat.mul_comm]

theorem pow_neg {q : Nat} (F : Frobenius R q) (a : R) : powK (-a) q= -powK a q := by
  apply neg_unique
  rw [←F.add,left_neg,pow_zero_base (by have := F.size; omega)]

theorem pow_sub {q : Nat} (F : Frobenius R q) (a b : R) : powK (a-b) q=powK a q-powK b q := by
  rw [sub_eq_add_neg,F.add,pow_neg F,sub_eq_add_neg]

def iterate (q : Nat) (a : R) : Nat → R
  | 0 => a
  | d+1 => powK (iterate q a d) q

def bracket (q : Nat) (t : R) (d : Nat) := iterate q t d-t

def P (q : Nat) (t : R) : Nat → R → R → R
  | 0,b,_ => b
  | d+1,b,c => powK (P q t d b c) q -
    powK (iterate q c d*P q t d (powK t d) 1) (q-1)*P q t d b c

def D (q : Nat) (t : R) (d : Nat) := P q t d (powK t d) 1

theorem iterate_one (q d : Nat) : iterate q (1:R) d=1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate,ih,pow_one_base]

theorem br_step {q : Nat} (F : Frobenius R q) (t : R) (d : Nat) :
    bracket q t (d+1)=powK (bracket q t d) q+(powK t q-t) := by
  rw [bracket,bracket,pow_sub F,iterate,sub_chain]

private theorem neg_add (a b : R) : -(a+b)= -a + -b := by
  symm
  apply neg_unique
  calc
    (-a + -b)+(a+b)=(-a+a)+(-b+b) := by
      letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
      letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
      ac_rfl
    _ = 0 := by rw [left_neg,left_neg,add_zero]

private theorem sub_pair (a b c d : R) : (a+b)-(c+d)=(a-c)+(b-d) := by
  simp only [sub_eq_add_neg,neg_add]
  letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
  ac_rfl

private theorem shift_algebra (a b c d : R) : (a-c)+(b-d)=(a+b-d)-c := by
  simp only [sub_eq_add_neg]
  letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
  ac_rfl

theorem P_add {q : Nat} (F : Frobenius R q) (t : R) (d : Nat) (x y c : R) :
    P q t d (x+y) c=P q t d x c+P q t d y c := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [P,ih,F.add,mul_add,sub_pair]

theorem P_scale (q : Nat) (hq : 1<q) (t : R) (d : Nat) (a c : R) :
    P q t d (c*a) c=iterate q c d*P q t d a 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change powK (P q t d (c*a) c) q-powK (iterate q c d*D q t d) (q-1)*P q t d (c*a) c=_
    rw [ih,pow_mul]
    change _=powK (iterate q c d) q*(powK (P q t d a 1) q-powK (iterate q 1 d*D q t d) (q-1)*P q t d a 1)
    rw [iterate_one,one_mul,mul_sub,pow_mul]
    apply congrArg (fun z : R => powK (iterate q c d) q*powK (P q t d a 1) q-z)
    have e : powK (iterate q c d) q=iterate q c d*powK (iterate q c d) (q-1) :=
      congrArg (powK _) (show q=q-1+1 by omega)
    rw [e]
    letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
    ac_rfl

private theorem shift_step {q : Nat} (F : Frobenius R q) (t A B C u : R)
    (hA : A=powK B q-C*B) :
    powK (t*A+u*powK B q) q-(powK u (q-1)*powK C q)*(t*A+u*powK B q)=
      t*(powK A q-(powK u (q-1)*powK C q)*A)+
      (powK u q+(powK t q-t))*powK A q := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  let H := powK u (q-1)*powK C q
  have eu : powK u q=u*powK u (q-1) := congrArg (powK u) (show q=q-1+1 by have := F.size; omega)
  have ha : powK A q=powK (powK B q) q-powK C q*powK B q := by rw [hA,pow_sub F,pow_mul]
  have s1 : H*(t*A)=t*(H*A) := by ac_rfl
  have s2 : H*(u*powK B q)=powK u q*(powK C q*powK B q) := by rw [eu]; unfold H; ac_rfl
  change powK (t*A+u*powK B q) q-H*(t*A+u*powK B q)=_
  rw [F.add,pow_mul,pow_mul,mul_add,s1,s2,sub_pair,←mul_sub (powK u q),←ha]
  change (_-t*(H*A))+powK u q*powK A q=t*(_-H*A)+(_+(_-t))*_
  rw [mul_sub t,add_mul,sub_mul]
  let l := powK t q*powK A q
  let r := powK u q*powK A q
  let m := t*powK A q
  let z := t*(H*A)
  change (l-z)+r=(m-z)+(r+(l-m))
  simp only [sub_eq_add_neg]
  letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
  calc
    _ = ((l+ -z)+r)+(m+ -m) := by rw [add_neg,add_zero]
    _ = _ := by ac_rfl

theorem shift_and_norm {q : Nat} (F : Frobenius R q) (t : R) (d : Nat) :
    (∀ b c, P q t (d+1) (t*b) c=t*P q t (d+1) b c+bracket q t (d+1)*powK (P q t d b c) q) ∧
    D q t (d+1)=bracket q t (d+1)*powK (D q t d) q := by
  have qeq : q=(q-1)+1 := by have := F.size; omega
  have deduce (n : Nat) (shift : ∀ b c, P q t (n+1) (t*b) c=t*P q t (n+1) b c+
      bracket q t (n+1)*powK (P q t n b c) q) :
      D q t (n+1)=bracket q t (n+1)*powK (D q t n) q := by
    have vanish : P q t (n+1) (powK t n) 1=0 := by
      change powK (D q t n) q-powK (iterate q 1 n*D q t n) (q-1)*D q t n=0
      rw [iterate_one,one_mul,mul_comm,show powK (D q t n) q=D q t n*powK (D q t n) (q-1) from congrArg _ qeq,
        sub_eq_add_neg,add_neg]
    change P q t (n+1) (t*powK t n) 1=_
    rw [shift,vanish,mul_zero,zero_add]
    rfl
  induction d with
  | zero =>
    suffices h : ∀ b c, P q t 1 (t*b) c=t*P q t 1 b c+bracket q t 1*powK (P q t 0 b c) q from
      ⟨h,deduce 0 h⟩
    intro b c
    change powK (t*b) q-powK (c*1) (q-1)*(t*b)=t*(powK b q-powK (c*1) (q-1)*b)+(powK t q-t)*powK b q
    rw [pow_mul,mul_one,mul_sub,sub_mul]
    have eqm : powK c (q-1)*(t*b)=t*(powK c (q-1)*b) :=
      (mul_assoc _ _ _).symm.trans ((congrArg (·*b) (mul_comm _ _)).trans (mul_assoc _ _ _))
    rw [eqm,add_comm (t*powK b q-_),sub_chain]
  | succ d ih =>
    suffices h : ∀ b c, P q t (d+1+1) (t*b) c=t*P q t (d+1+1) b c+
        bracket q t (d+1+1)*powK (P q t (d+1) b c) q from ⟨h,deduce (d+1) h⟩
    intro b c
    let C := iterate q c d*D q t d
    have coeff : powK (iterate q c (d+1)*D q t (d+1)) (q-1)=
        powK (bracket q t (d+1)) (q-1)*powK (powK C (q-1)) q := by
      rw [iterate,ih.2,pow_mul,pow_mul,pow_swap C,show C=iterate q c d*D q t d from rfl,pow_mul,pow_mul]
      letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
      letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
      ac_rfl
    change powK (P q t (d+1) (t*b) c) q-powK (iterate q c (d+1)*D q t (d+1)) (q-1)*_=t*(powK _ q-powK (iterate q c (d+1)*D q t (d+1)) (q-1)*_)+_
    rw [ih.1,coeff,br_step F t (d+1)]
    exact shift_step F _ _ _ _ _ rfl

theorem P_scalar {q : Nat} (t : R) (d : Nat) (z b c : R) (fixed : powK z q=z) :
    P q t d (z*b) c=z*P q t d b c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change powK (P q t d (z*b) c) q-powK (iterate q c d*D q t d) (q-1)*P q t d (z*b) c=
      z*(powK (P q t d b c) q-powK (iterate q c d*D q t d) (q-1)*P q t d b c)
    rw [ih,pow_mul,fixed,mul_sub]
    apply congrArg (fun u : R => z*powK (P q t d b c) q-u)
    rw [←mul_assoc,mul_comm _ z, mul_assoc]

theorem iterate_power (q : Nat) (a : R) (d : Nat) : iterate q a d=powK a (q^d) := by
  induction d with
  | zero => change a=a*1; rw [mul_one]
  | succ d ih => rw [iterate,ih,pow_iters,Nat.pow_succ]

def deriv (q : Nat) (t c : R) : Nat → R
  | 0 => 1
  | d+1 => (-powK (iterate q c d*D q t d) (q-1))*deriv q t c d

end MZV.CarlitzSubspace

