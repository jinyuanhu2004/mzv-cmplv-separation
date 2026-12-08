import ThakurBinaryQuarticReversal

namespace MZV.ThakurVisibility.BinaryPole.Certificate
open Thakur CutoffRing Carlitz CarlitzCanonical FieldMoments FiniteFieldAverage Joint BinaryPrime
variable {R : Type u} [CutoffRing R]
private local instance : Std.Associative (fun a b:R=>a+b):=⟨add_assoc⟩
private local instance : Std.Commutative (fun a b:R=>a+b):=⟨add_comm⟩
private local instance : Std.Associative (fun a b:R=>a*b):=⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b:R=>a*b):=⟨mul_comm⟩

abbrev Bits:=List Bool
def push (b : Bool) (p : Bits) : Bits:=if b || !p.isEmpty then b::p else []
def bit (b : Bool) : R:=if b then 1 else 0
def value (a : R) : Bits→R
  | []=>0
  | b::p=>bit b+a*value a p

theorem push_value (a : R) (b : Bool) (p : Bits) : value a (push b p)=bit b+a*value a p:=by
  cases b <;> cases p <;> simp [push,value,bit,mul_zero,add_zero]

def plus : Bits→Bits→Bits
  | [],q=>q
  | p,[]=>p
  | b::p,c::q=>push (xor b c) (plus p q)

theorem plus_value (ch : (1:R)+1=0) (a : R) (p q : Bits) : value a (plus p q)=value a p+value a q:=by
  induction p generalizing q with
  | nil=>rw [plus,value,zero_add]
  | cons b p ih=>
    cases q with
    | nil=>change value a (b::p)=value a (b::p)+0;rw [add_zero]
    | cons c q=>
      have addbit:bit (xor b c)=(bit b+bit c:R):=by cases b <;> cases c <;> simp [bit,zero_add,add_zero,ch]
      rw [plus,push_value,addbit,ih,mul_add,value,value];ac_rfl

def times : Bits→Bits→Bits
  | [],_=>[]
  | b::p,q=>plus (if b then q else []) (push false (times p q))

theorem times_value (ch : (1:R)+1=0) (a : R) (p q : Bits) : value a (times p q)=value a p*value a q:=by
  induction p with
  | nil=>rw [times,value,zero_mul]
  | cons b p ih=>
    rw [times,plus_value ch,push_value,ih,value,add_mul,mul_assoc]
    cases b <;> simp [value,bit,zero_mul,one_mul,zero_add]

def uno : Bits:=[true]
def varX : Bits:=[false,true]
theorem value_uno (a : R) : value a uno=1:=by simp [value,uno,bit,mul_zero,add_zero]
theorem value_X (a : R) : value a varX=a:=by change (0:R)+a*value a uno=a;rw [value_uno,mul_one,zero_add]

def power (p : Bits) : Nat→Bits
  | 0=>uno
  | n+1=>times p (power p n)
theorem power_value (ch : (1:R)+1=0) (a : R) (p : Bits) (n : Nat) : value a (power p n)=powK (value a p) n:=by
  induction n with
  | zero=>exact value_uno _
  | succ n ih=>rw [power,times_value ch,ih];rfl

private def coefFuel (a b c : Bits) : Nat→Nat→Bits
  | 0,_=>[]
  | _+1,0=>uno
  | fuel+1,n+1=>
    plus (plus (plus (if (n+1)%2=0 then coefFuel a b c fuel ((n+1)/2) else [])
                     (times b (if n%2=0 then coefFuel a b c fuel (n/2) else [])))
          (times a (plus (if n%2=0 then coefFuel a b c fuel (n/2) else [])
             (if 0<n then times b (if (n-1)%2=0 then coefFuel a b c fuel ((n-1)/2) else []) else []))))
       (times c (coefFuel a b c fuel n))

def coef (a b c : Bits) (i:Nat):Bits:=coefFuel a b c (i+1) i

theorem coef_value (ch : (1:R)+1=0) (x : R) (a b c : Bits) (i : Nat) :
    value x (coef a b c i)=quarticCoefficient (value x a) (value x b) (value x c) i:=by
  have rec (fuel i:Nat) (h:i<fuel) : value x (coefFuel a b c fuel i)=quarticCoefficient (value x a) (value x b) (value x c) i:=by
    induction fuel generalizing i with
    | zero=>omega
    | succ fuel ih=>
      cases i with
      | zero=>rw [coefFuel,quarticCoefficient,value_uno]
      | succ n=>
        rw [coefFuel,quarticCoefficient]
        simp only [plus_value ch,times_value ch,apply_ite (value x),value]
        simp only [ih _ (by omega : n<fuel),ih _ (by omega : (n+1)/2<fuel),ih _ (by omega : n/2<fuel),ih _ (by omega : (n-1)/2<fuel)]
  exact rec (i+1) i (by omega)

def sum (g:Nat→Bits) : Nat→Bits
  | 0=>[]
  | n+1=>plus (sum g n) (g n)
theorem sum_value (ch:(1:R)+1=0) (x:R) (g:Nat→Bits) (n:Nat) :
    value x (sum g n)=degreeSum (fun i=>value x (g i)) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sum,plus_value ch,ih];rfl

def test (m:Nat) : Bits:=
  sum (fun i=>times (coef varX (power varX 2) (power (power varX 2) 2) (m-1-i))
    (power (power varX 8) i)) m

theorem test_value (ch:(1:R)+1=0) (a:R) (m:Nat):value a (test m)=quarticTest a m:=by
  rw [test,sum_value ch,quarticTest];apply congrArg (fun f:Nat→R=>degreeSum f m)
  funext i;simp only [times_value ch,coef_value ch,power_value ch,value_X]

/-- A finite polynomial identity proves that a quartic test cannot
vanish at any exact-degree point when its right side is a lower bracket. -/
theorem certify {K : Type u} [CutoffRing K] {n j : Nat} (P : Place K n) (lo : 0<j) (hi:j<n)
    (A B : Bits)
    (id : plus (times A (test (2^(n-2)))) (times B (plus (power varX (2^n)) varX))=plus (power varX (2^j)) varX) :
    quarticTest P.α (2^(n-2))≠0:=by
  intro van
  have eq:=congrArg (value P.α) id
  simp only [plus_value P.characteristic,times_value P.characteristic,test_value P.characteristic,
    power_value P.characteristic,value_X,P.fixed,twice P.characteristic,van,mul_zero,add_zero] at eq
  obtain ⟨c,ic⟩:=P.lower j lo hi
  change (powK P.α (2^j)+P.α)*c=1 at ic
  rw [←eq,zero_mul] at ic;exact P.nontrivial ic.symm

end MZV.ThakurVisibility.BinaryPole.Certificate
