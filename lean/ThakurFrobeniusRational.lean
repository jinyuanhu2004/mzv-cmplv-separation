import ThakurWeakPeriods
import CarlitzCanonicalGaugeDescent

/-! Rational Frobenius descent in the finite-field power-series ring.
The Cartier operator extracting the indices divisible by q is linear
over q-th powers after undoing Frobenius. -/
namespace MZV.Thakur.FrobeniusDescent
open CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical CarlitzSubspace
open FieldMoments FiniteFieldAverage CarlitzInterpolation Joint
variable {K : Type u} [CutoffRing K]
local notation "S" => Series K

private def trunc (F : S) : Nat→S
  | 0=>0
  | m+1=>trunc F m+monomial m (F.coeff m)

private theorem trunc_coeff (F : S) (m i : Nat) :
    (trunc F m).coeff i=if i<m then F.coeff i else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (trunc F m).coeff i+(if i=m then _ else 0)=_
    rw [ih];by_cases eq : i=m
    · subst i;simp [zero_add]
    · by_cases lt : i<m <;> simp [lt,eq,show i<m+1 ↔ i<m by omega,add_zero]

theorem close_power {m : Nat} {A B : S} (ab : Analytic.Weak.agrees m A B) (n : Nat) :
    Analytic.Weak.agrees m (powK A n) (powK B n) := by
  induction n with
  | zero => exact (Analytic.Weak.agrees_ring m).one
  | succ n ih=>exact (Analytic.Weak.agrees_ring m).mul ab ih

private theorem decimate_monomial {q : Nat} (pos : 0<q) (k : Nat) (a : K) (F : S) :
    decimate q (monomial (q*k) a*F)=monomial k a*decimate q F := by
  apply Series.ext;funext i
  change (monomial (q*k) a*F).coeff (q*i)=_
  rw [monomial_mul_coeff,monomial_mul_coeff]
  by_cases le : k≤i
  · rw [if_pos le,if_pos (Nat.mul_le_mul_left _ le),←Nat.mul_sub];rfl
  · rw [if_neg le,if_neg (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (by omega : i<k) pos))]

private theorem monomial_power (k n : Nat) (a : K) :
    powK (monomial k a) n=monomial (n*k) (powK a n) := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih=>rw [powK,powK,ih,Analytic.mono_mul,Nat.succ_mul,Nat.add_comm]

theorem cartier (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (F D : S) :
    decimate A.elems.length (powK F A.elems.length*D)=F*decimate A.elems.length D := by
  let q:=A.elems.length
  have pq : 0<q:=by dsimp[q];omega
  have fr:=series_frobenius A one hd hp size hq
  have dc (a b : S) : decimate q (a+b)=decimate q a+decimate q b:=rfl
  have each (m : Nat) : decimate q (powK (trunc F m) q*D)=trunc F m*decimate q D := by
    induction m with
    | zero=>change decimate q (powK 0 q*D)=0*_;rw [pow_zero_base pq,zero_mul,zero_mul];rfl
    | succ m ih=>
      rw [trunc,fr.add,add_mul,dc,ih,monomial_power,fixed A hq one hd,decimate_monomial pq,add_mul]
  apply Series.ext;funext i
  let m:=q*i+1
  have qi:=Nat.le_mul_of_pos_left i pq
  have near : Analytic.Weak.agrees (q*i) (trunc F m) F:=fun k le=>(trunc_coeff F m k).trans (if_pos (by dsimp[m];omega))
  have hD : Analytic.Weak.agrees (q*i) D D:=fun _ _=>rfl
  have hdc : Analytic.Weak.agrees (q*i) (decimate q D) (decimate q D):=fun _ _=>rfl
  have lhs:=((Analytic.Weak.agrees_ring (q*i)).mul (close_power near q) hD) (q*i) (by omega)
  have rhs:=((Analytic.Weak.agrees_ring (q*i)).mul near hdc) i qi
  exact lhs.symm.trans ((congrArg (fun z : S=>z.coeff i) (each m)).trans rhs)

theorem multiple_power {F G : S} (h : Geometric.RationalMultiple F G) (n : Nat) :
    Geometric.RationalMultiple (powK F n) (powK G n) := by
  obtain ⟨D,P,d,b,bd,bp,unit,eq⟩:=h
  refine ⟨powK D n,powK P n,n*d,n*b,?_,?_,?_,?_⟩
  · rw [←series_pow];exact bounded_pow bd n
  · rw [←series_pow];exact bounded_pow bp n
  · induction n with
    | zero=>rfl
    | succ n ih=>change (D*powK D n).coeff 0=1;rw [mul_constant,unit,ih,one_mul]
  · rw [←pow_mul,←pow_mul,eq]

theorem multiple_q (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {F G : S} :
    Geometric.RationalMultiple (powK F A.elems.length) (powK G A.elems.length) ↔ Geometric.RationalMultiple F G := by
  let q:=A.elems.length
  constructor
  · rintro ⟨D,P,d,b,bd,bp,u,eq⟩
    have le (i : Nat) : i≤q*i:=Nat.le_mul_of_pos_left _ (by dsimp[q];omega)
    refine ⟨decimate q D,decimate q P,d,b,fun i hi=>bd _ (Nat.lt_of_lt_of_le hi (le i)),
      fun i hi=>bp _ (Nat.lt_of_lt_of_le hi (le i)),?_,?_⟩
    · change D.coeff (q*0)=1;simpa using u
    · rw [mul_comm D,mul_comm P] at eq
      have e:=congrArg (decimate q) eq
      rw [cartier A one hd hp size hq,cartier A one hd hp size hq,mul_comm F,mul_comm G] at e
      exact e
  · exact fun h=>multiple_power h q

theorem multiple_prime (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {F G : S} :
    Geometric.RationalMultiple (powK F p) (powK G p) ↔ Geometric.RationalMultiple F G := by
  constructor
  · intro h
    cases f with
    | zero=>simp_all
    | succ f=>
      have law:=multiple_power h (p^f)
      rw [pow_iters,pow_iters,←Nat.pow_succ',←size] at law
      exact (multiple_q A one hd hp size hq).mp law
  · exact fun h=>multiple_power h p

theorem multiple_prime_power (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {F G : S} (j : Nat) :
    Geometric.RationalMultiple (powK F (p^j)) (powK G (p^j)) ↔ Geometric.RationalMultiple F G := by
  induction j with
  | zero=>simp only [Nat.pow_zero,powK,mul_one,iff_self]
  | succ j ih=>rw [Nat.pow_succ,←pow_iters,←pow_iters,multiple_prime A one hd hp size hq,ih]

end MZV.Thakur.FrobeniusDescent
