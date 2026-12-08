import FieldMoments
import PacketLucas

namespace MZV.FieldMoments

open CutoffRing Thakur PacketCoefficients
variable {K : Type u} [CutoffRing K]

private theorem scalar_add (a b : Nat) : natScalar (K:=K) (a+b) = natScalar a+natScalar b := by
  induction b with
  | zero => simp [natScalar,add_zero]
  | succ b ih => rw [Nat.add_succ,natScalar,ih,natScalar,add_assoc]

private theorem scalar_mul (a b : Nat) : natScalar (K:=K) (a*b) = natScalar a*natScalar b := by
  induction b with
  | zero => simp [natScalar,mul_zero]
  | succ b ih => rw [Nat.mul_succ,scalar_add,ih,natScalar,mul_add,mul_one]

private theorem scalar_pow (p f : Nat) :
    natScalar (K:=K) (p^f) = powK (natScalar p) f := by
  induction f with
  | zero => change (0:K)+1=1; exact zero_add _
  | succ f ih => rw [Nat.pow_succ',scalar_mul,ih,powK]

private theorem field_size_zero (A : Alphabet K) :
    natScalar (K:=K) A.elems.length=0 := by
  have h (xs : List K) : fieldSum (fun _ => (1:K)) xs=natScalar xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [fieldSum,List.length_cons,natScalar,ih,add_comm]
  exact (h A.elems).symm.trans (moment_zero A)

private theorem least_positive_zero {P : Nat → Prop} {n : Nat} (hn : 0<n) (h : P n) :
    ∃ m, 0<m ∧ P m ∧ ∀ i, 0<i → i<m → ¬P i := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, 0<i ∧ i<n ∧ P i
    · obtain ⟨i,pi,lt,hi⟩ := e
      exact ih i lt pi hi
    · exact ⟨n,hn,h,fun i pi lt hi => e ⟨i,pi,lt,hi⟩⟩

/-- Primality in divisor form, independent of a choice of field presentation. -/
def PrimeBase (p : Nat) : Prop := 1<p ∧ ∀ d, d∣p → d=1 ∨ d=p

/-- For a finite coefficient domain of prime-power cardinality, the scalar
hypotheses of Lucas' theorem follow from that cardinality and the ring laws. -/
theorem characteristic_of_prime_power (A : Alphabet K)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) : HasCharacteristic p K := by
  have sizezero := field_size_zero A
  rw [size,scalar_pow] at sizezero
  have nz (x : K) (hne : x≠0) (e : Nat) : powK x e≠0 := by
    induction e with
    | zero => exact hOne
    | succ e ih => exact hd _ _ hne ih
  have pzero : natScalar (K:=K) p=0 := Classical.byContradiction (fun h => nz _ h f sizezero)
  obtain ⟨m,pos,mzero,minimal⟩ := least_positive_zero (P:=fun n => natScalar (K:=K) n=0)
    (Nat.lt_trans (by decide : 0<1) hp.1) pzero
  have modZero (n : Nat) (hn : natScalar (K:=K) n=0) : n%m=0 := by
    by_cases hz : n%m=0
    · exact hz
    · exfalso
      apply minimal (n%m) (by omega) (Nat.mod_lt _ pos)
      have e := congrArg (natScalar (K:=K)) (Nat.mod_add_div n m)
      rw [scalar_add,scalar_mul,mzero,zero_mul,add_zero] at e
      exact e.trans hn
  have md : m∣p := Nat.dvd_of_mod_eq_zero (modZero p pzero)
  rcases hp.2 m md with e|e
  · have h1 : natScalar (K:=K) 1=1 := zero_add _
    exact False.elim (hOne (h1.symm.trans (e ▸ mzero)))
  · subst m
    exact ⟨pzero,minimal⟩

end MZV.FieldMoments
