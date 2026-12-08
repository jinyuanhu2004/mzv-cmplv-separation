import TerminalReciprocal

namespace MZV.TerminalLucas
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace PacketCoefficients Terminal
open CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues

/-- A coefficientwise specialization may have only a subring as its domain. -/
structure RingRelation {R : Type u} {T : Type v} [CutoffRing R] [CutoffRing T]
    (E : R→T→Prop) : Prop where
  zero : E 0 0
  one : E 1 1
  add : ∀ {a b c d}, E a c → E b d → E (a+b) (c+d)
  neg : ∀ {a b}, E a b → E (-a) (-b)
  mul : ∀ {a b c d}, E a c → E b d → E (a*b) (c*d)

private theorem sums {R : Type u} {T : Type v} [CutoffRing R] [CutoffRing T]
    {E : R→T→Prop} (h : RingRelation E) (a : Nat→R) (b : Nat→T) (m : Nat)
    (e : ∀i,i<m→E (a i) (b i)) : E (degreeSum a m) (degreeSum b m) := by
  induction m with
  | zero => exact h.zero
  | succ m ih => exact h.add (ih (fun i hi=>e i (by omega))) (e m (by omega))

private theorem pad {T : Type v} [CutoffRing T] (a : Nat→T) {m n : Nat} (le : m≤n)
    (z : ∀i,m≤i→a i=0) : degreeSum a n=degreeSum a m := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero le]
  | succ n ih => by_cases eq : m=n+1
                 · rw [eq]
                 · rw [degreeSum,z n (by omega),add_zero,ih (by omega)]

private theorem tail_conv_first {K : Type u} [CutoffRing K] (q n k : Nat) (U : Series (Series K)) :
    (firstTail q n*U).coeff k=degreeSum (fun i=>if q^(i+1)-1≤k then X (q^(i+1))*U.coeff (k-(q^(i+1)-1)) else 0) n := by
  induction n with
  | zero => change ((0:Series (Series K))*U).coeff k=0;rw [zero_mul];rfl
  | succ n ih =>
    change ((firstTail q n+monomial (q^(n+1)-1) (X (q^(n+1))))*U).coeff k=_+_
    rw [add_mul];change (firstTail q n*U).coeff k+_=_
    rw [ih,monomial_mul_coeff]

theorem cutoff_specializes {R : Type u} {K : Type v} [CutoffRing R] [CutoffRing K] {q : Nat} (hq : 1<q)
    {E : R→Series K→Prop} (rel : RingRelation E) (nodes : Nodes R q) (y : R)
    (N : Nat) (gResidue : ∀ i,i<N→ E (g nodes y (i+1)) (X (q^(i+1)))) (k : Nat) (hk : k<N) :
    E (cutoffCoeff nodes y k) ((unitInverse (1+firstTail q N)).coeff k) := by
  let T:=firstTail (K:=K) q N
  let U:=unitInverse (1+T)
  have pk (i : Nat) : 0<q^(i+1)-1:=by have := Nat.lt_pow_self (n:=i+1) hq;omega
  have zT (m : Nat) : (firstTail (K:=K) q m).coeff 0=0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (firstTail q m).coeff 0+(if 0=q^(m+1)-1 then _ else 0)=0
      rw [ih,if_neg (by have :=pk m;omega),add_zero]
  have inv : (1+T)*U=1 := unit_inverse (by change 1+T.coeff 0=1;rw [zT,add_zero])
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : k=0
    · subst k;rw [cutoffCoeff,if_pos rfl];change E 1 (unitInverseCoeff _ 0);rw [unitInverseCoeff];exact rel.one
    let a:=fun i=>if _h : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k then g nodes y (i+1)*cutoffCoeff nodes y (k-(q^(i+1)-1)) else 0
    let b:=fun i=>if q^(i+1)-1≤k then X (q^(i+1))*U.coeff (k-(q^(i+1)-1)) else 0
    have ep:=congrArg (fun F : Series (Series K)=>F.coeff k) inv
    rw [add_mul,one_mul] at ep
    change U.coeff k+(firstTail q N*U).coeff k=(if k=0 then 1 else 0) at ep
    rw [if_neg z,tail_conv_first] at ep
    change U.coeff k+degreeSum b N=0 at ep
    have en : U.coeff k= -degreeSum b (k+1) := by
      rw [pad b (by omega : k+1≤N) (by intro i hi;exact if_neg (by have :=Nat.lt_pow_self (n:=i+1) hq;omega))] at ep
      exact neg_unique ep
    change E (cutoffCoeff nodes y k) (U.coeff k)
    rw [en,cutoffCoeff,if_neg z]
    apply rel.neg
    apply sums rel a b (k+1)
    intro i hi;dsimp only [a,b];by_cases le : q^(i+1)-1≤k
    · rw [dif_pos ⟨pk i,le⟩,if_pos le]
      exact rel.mul (gResidue i (by omega)) (ih _ (by have :=pk i;omega) (by omega))
    · rw [dif_neg (fun h=>le h.2),if_neg le];exact rel.zero

theorem singleton_specializes {R : Type u} {K : Type v} [CutoffRing R] [CutoffRing K] {p f : Nat}
    (hp : 1<p) (hq : 1<p^f) (ch : HasCharacteristic p K) (one : (1:K)≠0) (dom : Joint.DomainLaw K)
    {E : R→Series K→Prop} (rel : RingRelation E) (N : Nodes R (p^f)) (y : R)
    (gc : ∀ i,E (g N y (i+1)) (X ((p^f)^(i+1)))) (C : Nat) :
    E (cutoffCoeff N y ((p^f-1)*C)) (firstPolynomial (p^f) C) := by
  let q:=p^f
  have eq : (q-1)*C+C=q*C := by rw [←Nat.succ_mul,show (q-1).succ=q by dsimp[q];omega]
  have h:=cutoff_specializes hq rel N y (q*C+1) (fun i _=>gc i) ((q-1)*C) (by omega)
  rw [first_inverse_polynomial hp hq ch one dom (q*C) C (by
    apply Nat.lt_trans (Nat.lt_succ_self _)
    exact Nat.lt_pow_self hq)] at h
  exact h

end MZV.TerminalLucas
