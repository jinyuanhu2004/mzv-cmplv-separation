import FieldCharacteristic
import OrderCancel

namespace MZV.FieldFrobenius

open FieldMoments PacketCoefficients Thakur CutoffRing
variable {K : Type u} [CutoffRing K]

private local instance : Std.Associative (fun x y : K => x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : K => x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : K => x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : K => x+y) := ⟨add_comm⟩

/-- Homogeneous sum over k+l=n. -/
private def row (t : Nat → Nat → K) : Nat → K
  | 0 => t 0 0
  | n+1 => t (n+1) 0+row (fun k l => t k (l+1)) n

private theorem row_congr (n : Nat) {s t : Nat → Nat → K}
    (h : ∀ k l, k+l=n → s k l=t k l) : row s n=row t n := by
  induction n generalizing s t with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [row,row,h _ 0 (by omega)]
    exact congrArg (_+·) (ih (fun k l e => h k (l+1) (by omega)))

private theorem row_add (s t : Nat → Nat → K) (n : Nat) :
    row (fun k l => s k l+t k l) n=row s n+row t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [row,ih]; ac_rfl

private theorem row_mul (a : K) (t : Nat → Nat → K) (n : Nat) :
    row (fun k l => a*t k l) n=a*row t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [row,ih,mul_add]

private theorem row_shiftK (t : Nat → Nat → K) (n : Nat) : row (shiftK t) (n+1)=row t n := by
  induction n generalizing t with
  | zero => exact add_zero _
  | succ n ih =>
    change t (n+1) 0+row (fun k l => shiftK t k (l+1)) (n+1)=_
    have e : (fun k l => shiftK t k (l+1))=shiftK (fun k l => t k (l+1)) := by
      funext k l; cases k <;> rfl
    rw [e,ih]; rfl

private theorem row_shiftL (t : Nat → Nat → K) (n : Nat) : row (shiftL t) (n+1)=row t n :=
  zero_add _

private def term (a b : K) (k l : Nat) : K :=
  positiveBinom (k+l) k * (powK a k * powK b l)

private theorem term_step (a b : K) (k l : Nat) (hn : 0<k+l) :
    term a b k l = a*shiftK (term a b) k l + b*shiftL (term a b) k l := by
  cases k with
  | zero =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [term,shiftK,shiftL,Nat.zero_add,pos_zero,powK,mul_zero,zero_add]
      simp only [mul_comm (1:K),mul_one]
  | succ k =>
    cases l with
    | zero =>
      simp only [term,shiftK,shiftL,Nat.add_zero,(pos_top _).1,powK,mul_zero,add_zero,mul_one]
      simp only [mul_comm (1:K),mul_one]
    | succ l =>
      change positiveBinom ((k+1)+(l+1)) (k+1)*(powK a (k+1)*powK b (l+1)) = _
      rw [show (k+1)+(l+1)=(k+(l+1))+1 by omega,pos_pascal,add_mul]
      simp only [shiftK,shiftL,term,powK,show k+1+l=k+(l+1) by omega]
      ac_rfl

private theorem binomial_expansion (a b : K) (n : Nat) :
    powK (a+b) n=row (term a b) n := by
  induction n with
  | zero => simp [powK,row,term,pos_zero,mul_one]
  | succ n ih =>
    rw [powK,ih,add_mul]
    have h := row_congr (K:=K) (n+1) (fun k l e => term_step a b k l (by omega))
    rw [h,row_add,row_mul,row_mul,row_shiftK,row_shiftL]

private theorem row_zero (n : Nat) : row (fun _ _ => (0:K)) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row,ih,add_zero]

private theorem axes (u v : Nat → K) (n : Nat) :
    row (fun k l => if l=0 then u k else 0) n = u n ∧
    row (fun k l => if k=0 then v l else 0) n = v n := by
  induction n generalizing u v with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · simp only [row,if_true,Nat.succ_ne_zero,if_false,row_zero,add_zero]
    · change 0+row (fun k l => if k=0 then v (l+1) else 0) n = _
      rw [zero_add,(ih u (fun l => v (l+1))).2]

theorem pow_add_prime {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (a b : K) :
    powK (a+b) p=powK a p + powK b p := by
  rw [binomial_expansion]
  let s (k l : Nat) : K := if l=0 then powK a k else 0
  let t (k l : Nat) : K := if k=0 then powK b l else 0
  have h : row (term a b) p=row (fun k l => s k l+t k l) p := by
    apply row_congr
    intro k l e
    by_cases kl : k=0
    · subst k
      have hl : l≠0 := by omega
      simp only [term,Nat.zero_add,pos_zero,powK,s,t,if_neg hl,if_pos rfl,zero_add]
      simp only [mul_comm (1:K),mul_one]
    by_cases ll : l=0
    · subst l
      simp only [term,Nat.add_zero,(pos_top _).1,powK,mul_one,s,t,if_pos rfl,if_neg kl,add_zero]
      rw [mul_comm,mul_one]
    simp only [term,e,pos_at_prime hp ch hd (by omega : 0<k) (by omega : k<p),
      zero_mul,s,t,if_neg ll,if_neg kl,add_zero]
  rw [h,row_add,(axes (powK a) (powK b) p).1,(axes (powK a) (powK b) p).2]

private theorem pow_iter (a : K) (n m : Nat) : powK a (n*m)=powK (powK a n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,FieldMoments.pow_add,ih,powK,mul_comm]

theorem pow_add_prime_power {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (f : Nat) (a b : K) :
    powK (a+b) (p^f)=powK a (p^f)+powK b (p^f) := by
  induction f with
  | zero => simp only [Nat.pow_zero,powK,mul_one]
  | succ f ih => rw [Nat.pow_succ,pow_iter,ih,pow_add_prime hp ch hd,←pow_iter,←pow_iter]

private theorem scalar_coeff (n i : Nat) : (natScalar n : Series K).coeff i =
    if i=0 then natScalar (K:=K) n else 0 := by
  induction n with
  | zero => simp [natScalar]; rfl
  | succ n ih =>
    change (natScalar n : Series K).coeff i+(if i=0 then (1:K) else 0)=_
    rw [ih]
    by_cases h : i=0 <;> simp [h,natScalar,add_zero]

theorem series_characteristic {p : Nat} (ch : HasCharacteristic p K) : HasCharacteristic p (Series K) := by
  constructor
  · apply Series.ext; funext n
    rw [scalar_coeff,ch.vanishes]; simp; rfl
  · intro n hn hl eq
    have e := congrArg (fun t : Series K => t.coeff 0) eq
    change (natScalar n : Series K).coeff 0=0 at e
    rw [scalar_coeff,if_pos rfl] at e
    exact ch.lower n hn hl e

theorem series_domain (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (a b : Series K) (ha : a≠0) (hb : b≠0) : a*b≠0 := by
  obtain ⟨i,hi⟩ := exists_hasXOrder ha
  obtain ⟨j,hj⟩ := exists_hasXOrder hb
  intro e
  exact (hasXOrder_mul hd hi hj).2 (congrArg (fun t : Series K => t.coeff (i+j)) e)

private theorem sp_eq (a : Series K) (n : Nat) : seriesPow a n=powK a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seriesPow,powK,ih]

theorem series_pow_add_prime_power {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (f : Nat) (a b : Series K) :
    seriesPow (a+b) (p^f)=seriesPow a (p^f)+seriesPow b (p^f) := by
  simp only [sp_eq]
  exact pow_add_prime_power hp (series_characteristic ch) (series_domain hd) f a b

end MZV.FieldFrobenius
