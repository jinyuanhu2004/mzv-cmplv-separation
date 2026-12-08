import CarlitzFiniteLine
import FieldFrobenius

namespace MZV.CarlitzSubspace

open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage
variable {K : Type u} [CutoffRing K]

abbrev X (k : Nat) : Series K := monomial k 1

def constants : ScalarMap K (Series K) where
  cast := monomial 0
  zero := by apply Series.ext; funext n; cases n <;> rfl
  one := rfl
  add a b := by
    apply Series.ext; funext n
    cases n with
    | zero => rfl
    | succ n => exact (zero_add (0:K)).symm
  mul a b := by
    apply Series.ext; funext n
    rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
    cases n with
    | zero => rfl
    | succ n => exact (mul_zero a).symm

private theorem mono_neg (k : Nat) : monomial k (-1:K)= -X (K:=K) k := by
  apply Series.ext; funext n
  change (if n=k then -1 else 0)= -(if n=k then 1 else 0)
  by_cases hn : n=k <;> simp [hn,neg_zero]

theorem Xadd (a b : Nat) : X (K:=K) a*X b=X (a+b) := by
  apply Series.ext; funext n
  rw [monomial_mul_coeff]
  change (if a≤n then (1:K)*(if n-a=b then 1 else 0) else 0)=(if n=a+b then 1 else 0)
  by_cases hn : n=a+b
  · subst n; rw [if_pos (by omega),if_pos (by omega),if_pos rfl,mul_one]
  · by_cases le : a≤n
    · rw [if_pos le,if_neg (by omega),if_neg hn,mul_zero]
    · rw [if_neg le,if_neg hn]

theorem Xpow (a n : Nat) : powK (X (K:=K) a) n=X (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powK,ih,Xadd,Nat.mul_succ,Nat.add_comm]

theorem Xcancel (a : Nat) {f g : Series K} (h : X a*f=X a*g) : f=g := by
  apply Series.ext; funext n
  have he := congrArg (fun v : Series K => v.coeff (a+n)) h
  simpa only [X,monomial_mul_coeff,Nat.le_add_right,if_true,Nat.add_sub_cancel_left,one_mul] using he

def den (q d : Nat) : Series K := P q (X 1) d 1 (X 1)
def node (q d : Nat) : Series K := 1-X (q^d-1)

theorem bracket_at {q : Nat} (hq : 1<q) (d : Nat) :
    bracket q (X (K:=K) 1) d= -(X 1*node q d) := by
  have nz := Nat.pow_pos (by omega : 0<q) (n:=d)
  rw [bracket,iterate_power,Xpow,Nat.one_mul,node,mul_sub,mul_one,Xadd,show 1+(q^d-1)=q^d by omega]
  apply neg_unique
  rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem diag_zero {q : Nat} (hq : 1<q) (t : Series K) (d : Nat) : P q t (d+1) t t=0 := by
  induction d with
  | zero =>
    change powK t q-powK (t*1) (q-1)*t=0
    rw [mul_one,mul_comm,show powK t q=t*powK t (q-1) from congrArg _ (show q=q-1+1 by omega),
      sub_eq_add_neg,add_neg]
  | succ d ih =>
    change powK (P q t (d+1) t t) q-_*(P q t (d+1) t t)=0
    rw [ih,pow_zero_base (by omega),mul_zero,sub_eq_add_neg,add_neg]

theorem den_step {q : Nat} (F : Frobenius (Series K) q) (d : Nat) :
    den (K:=K) q (d+1)=node q (d+1)*powK (den q d) q := by
  apply Xcancel 1
  have h := (shift_and_norm F (X 1) d).1 1 (X 1)
  rw [mul_one,diag_zero F.size,bracket_at F.size,neg_mul,mul_assoc] at h
  exact (neg_unique h.symm).trans (negneg _)

theorem series_frobenius (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) : Frobenius (Series K) A.elems.length := by
  refine ⟨hq,?_⟩
  intro a b
  rw [size]
  exact FieldFrobenius.pow_add_prime_power hp.1
    (FieldFrobenius.series_characteristic (characteristic_of_prime_power A hOne hd hp size))
    (FieldFrobenius.series_domain hd) f a b

private theorem pow_neg_e (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (a : Series K) :
    powK (-a) (A.elems.length-1)=powK a (A.elems.length-1) := by
  have nz : (-1:K)≠0 := by
    intro h
    exact hOne (by simpa only [negneg,neg_zero] using congrArg Neg.neg h)
  have prod : -a=constants.cast (-1:K)*a := by rw [constants.neg,constants.one,neg_mul,one_mul]
  rw [prod,pow_mul,←constants.pow,fermat A hOne hd nz,constants.one,one_mul]

/-- Equality of the normalized and ordinary basis products after raising to
q−1, where the finite-field sign disappears. -/
theorem norm_den (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (F : Frobenius (Series K) A.elems.length) (d : Nat) :
    powK (D A.elems.length (X (K:=K) 1) d) (A.elems.length-1)=
      X (A.elems.length^d-1)*powK (den A.elems.length d) (A.elems.length-1) := by
  let q := A.elems.length
  let e := q-1
  letI : Std.Associative (fun x y : Series K => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series K => x*y) := ⟨mul_comm⟩
  have hq : 1<q := F.size
  change powK (D q (X 1) d) e=X (q^d-1)*powK (den q d) e
  induction d with
  | zero => change powK (1:Series K) e=1*powK 1 e; exact (one_mul _).symm
  | succ d ih =>
    rw [(shift_and_norm F (X 1) d).2,bracket_at F.size,pow_mul,pow_neg_e A hOne hd,
      pow_mul, Xpow,Nat.one_mul,pow_swap (D q (X 1) d),ih,pow_mul,Xpow,den_step F,pow_mul,
      pow_swap (den q d)]
    have nz := Nat.pow_pos (by omega : 0<q) (n:=d)
    have ar : q^(d+1)-1=e+(q^d-1)*q := by
      change _=q-1+_
      rw [Nat.pow_succ,Nat.sub_mul,Nat.one_mul]
      have := Nat.mul_le_mul_right q (show 1≤q^d by omega)
      rw [Nat.one_mul] at this
      omega
    rw [ar,←Xadd e ((q^d-1)*q)]
    dsimp only [e,q]
    ac_rfl

end MZV.CarlitzSubspace

