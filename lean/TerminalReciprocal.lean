import TerminalLacunary
import CarlitzCutoffInterpolation
namespace MZV.TerminalLucas
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace PacketCoefficients Terminal
variable {K : Type u} [CutoffRing K]

private theorem mono_add (n : Nat) (a b : K) : monomial n (a+b)=monomial n a+monomial n b := by
  apply Series.ext;funext i
  change (if i=n then a+b else 0)=(if i=n then a else 0)+(if i=n then b else 0)
  split <;> simp_all [add_zero]

private theorem mono_zero (n : Nat) : monomial n (0:K)=0 := by
  apply Series.ext;funext i;change (if i=n then 0 else (0:K))=0;simp

private theorem mono_mul (i j : Nat) (a b : K) : monomial i a*monomial j b=monomial (i+j) (a*b) := by
  apply Series.ext;funext n
  rw [monomial_mul_coeff]
  change (if i≤n then a*(if n-i=j then b else 0) else 0)=if n=i+j then a*b else 0
  by_cases e : n=i+j
  · rw [if_pos e,if_pos (by omega),if_pos (by omega)]
  · rw [if_neg e];split
    · rw [if_neg (by omega),mul_zero]
    · rfl

private theorem mono_sum (n k : Nat) (a : Fin k→K) (b : Fin k→Series K)
    (eq : ∀i,b i=monomial n (a i)) : monomial n (sumBelow k a)=sumBelow k b := by
  induction k with
  | zero => exact mono_zero n
  | succ k ih => rw [sumBelow,sumBelow,mono_add,eq 0,ih _ _ (fun i=>eq i.succ)]

/-- Substitution z ↦ zY over the coefficient field. -/
def diagonal : ScalarMap (Series K) (Series (Series K)) where
  cast f := ⟨fun n=>monomial n (f.coeff n)⟩
  zero := by apply Series.ext;funext n;exact mono_zero n
  one := by apply Series.ext;funext n;cases n with
            | zero => rfl
            | succ n => exact mono_zero _
  add f g := by apply Series.ext;funext n;exact mono_add n _ _
  mul f g := by
    apply Series.ext;funext n
    apply mono_sum n (n+1) (fun i=>f.coeff i.val*g.coeff (n-i.val)) (fun i=>monomial i.val (f.coeff i.val)*monomial (n-i.val) (g.coeff (n-i.val)))
    intro i
    change monomial i.val _*monomial (n-i.val) _=_
    rw [mono_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

/-- Truncation in the summation index of the denominator tail. -/
def firstTail (q N : Nat) : Series (Series K) :=
  degreeSum (fun i=>monomial (q^(i+1)-1) (X (q^(i+1)))) N

theorem shifted_tail {p f : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (dom : Joint.DomainLaw K) (N : Nat) :
    X 1*firstTail (K:=K) (p^f) N=diagonal.cast (powK (lacunary (p^f) N) (p^f)) := by
  let q:=p^f
  have pq : 0<q:=Nat.pow_pos (by omega)
  induction N with
  | zero =>
    change X 1*0=diagonal.cast (powK 0 q)
    rw [mul_zero,pow_zero_base pq,diagonal.zero]
  | succ n ih =>
    change X 1*(firstTail q n+monomial (q^(n+1)-1) (X (q^(n+1))))=
      diagonal.cast (powK (lacunary q n+X (q^n)) (p^f))
    rw [mul_add,FieldFrobenius.pow_add_prime_power hp (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain dom),diagonal.add,←ih,Xpow,←Nat.pow_succ,mono_mul,one_mul]
    congr 1
    have pos : 0<q^(n+1):=Nat.pow_pos pq
    rw [show 1+(q^(n+1)-1)=q^(n+1) by omega]
    apply Series.ext;funext i
    change (if i=q^(n+1) then X (q^(n+1)) else 0)=monomial i (if i=q^(n+1) then 1 else 0)
    split
    · rename_i h;subst i;rfl
    · exact (mono_zero i).symm

theorem tail_power {p f : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (dom : Joint.DomainLaw K)
    (N s c : Nat) :
    (powK (firstTail (K:=K) (p^f) N) s).coeff c=
      monomial (c+s) ((powK (lacunary (K:=K) (p^f) N) (p^f*s)).coeff (c+s)) := by
  let q:=p^f
  let T:=firstTail (K:=K) q N
  let S:=lacunary (K:=K) q N
  have e:=congrArg (fun u : Series (Series K)=>(powK u s).coeff (c+s)) (shifted_tail (f:=f) hp ch dom N)
  change (powK (X 1*T) s).coeff (c+s)=(powK (diagonal.cast (powK S q)) s).coeff (c+s) at e
  rw [pow_mul,Xpow,Nat.one_mul,monomial_mul_coeff,if_pos (by omega : s≤c+s),Nat.add_sub_cancel,one_mul,←diagonal.pow,
    pow_iters] at e
  exact e

theorem tail_coefficient {p f : Nat} (hp : 1<p) (hq : 1<p^f) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (dom : Joint.DomainLaw K) (N C s : Nat) (le : s≤C)
    (bound : (p^f-1)*C+s<(p^f)^(N+1)) :
    (powK (firstTail (K:=K) (p^f) (N+1)) s).coeff ((p^f-1)*C)=
      monomial ((p^f-1)*C+s) (positiveBinom (p^f*C) (C-s)) := by
  rw [tail_power hp ch dom,reciprocal_term hp hq ch one dom N C s le bound]

private theorem tail_factor {q : Nat} (hq : 1<q) (N : Nat) :
    ∃ B : Series (Series K),firstTail q N=X (q-1)*B := by
  induction N with
  | zero => exact ⟨0,(mul_zero _).symm⟩
  | succ n ih =>
    obtain ⟨b,eb⟩:=ih
    let Q:=q^(n+1)
    have ge : q≤Q:=by dsimp[Q];rw [Nat.pow_succ];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    refine ⟨b+monomial (Q-q) (X Q),?_⟩
    change firstTail q n+monomial (Q-1) (X Q)=_
    rw [mul_add,←eb,mono_mul,one_mul,show q-1+(Q-q)=Q-1 by omega]

private theorem constant_action {R : Type v} [CutoffRing R] (a : R) (F : Series R) (i : Nat) :
    (constants.cast a*F).coeff i=a*F.coeff i := by
  rw [show constants.cast a=monomial 0 a from rfl,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]

private theorem negative_power {R : Type v} [CutoffRing R] (T : Series R) (s c : Nat) :
    (powK (-T) s).coeff c=powK (-1:R) s*(powK T s).coeff c := by
  have eq : -T=constants.cast (-1:R)*T := by rw [constants.neg,constants.one,neg_mul,one_mul]
  rw [eq,pow_mul,←constants.pow,constant_action]

theorem inverse_geometric {q : Nat} (hq : 1<q) (N C : Nat) :
    let T:=firstTail (K:=K) q N
    (CarlitzResidues.unitInverse (1+T)).coeff ((q-1)*C)=
      (CarlitzResidues.geometric (-T) (C+1)).coeff ((q-1)*C) := by
  let T:=firstTail (K:=K) q N
  let U:=CarlitzResidues.unitInverse (1+T)
  let c:=(q-1)*C
  obtain ⟨B,hB⟩:=tail_factor (K:=K) hq N
  have t0 : T.coeff 0=0 := by change (firstTail q N).coeff 0=0;rw [hB,monomial_mul_coeff,if_neg (by omega)]
  have inv : (1+T)*U=1:=CarlitzResidues.unit_inverse (by change 1+T.coeff 0=1;rw [t0,add_zero])
  have e := CarlitzResidues.geometric_identity (-T) (C+1)
  rw [sub_eq_add_neg,negneg] at e
  have et:=congrArg (fun z : Series (Series K)=>z*U) e
  change ((1+T)*CarlitzResidues.geometric (-T) (C+1))*U=(1-powK (-T) (C+1))*U at et
  rw [mul_comm (1+T),mul_assoc,inv,mul_one,sub_eq_add_neg,add_mul,one_mul,neg_mul] at et
  have negT : -T=X (q-1)*(-B) := by change -firstTail q N=_;rw [hB,mul_comm _ (-B),neg_mul,mul_comm B]
  have high : (powK (-T) (C+1)*U).coeff c=0 := by
    rw [negT,pow_mul,Xpow,mul_assoc,monomial_mul_coeff,if_neg (by dsimp[c];rw [Nat.mul_succ];omega)]
  have eq:=congrArg (fun z : Series (Series K)=>z.coeff c) et
  change _=U.coeff c+ -((powK (-T) (C+1)*U).coeff c) at eq
  rw [high,neg_zero,add_zero] at eq;exact eq.symm

private theorem sum_coeff {R : Type v} [CutoffRing R] (f : Nat→Series R) (n i : Nat) :
    (degreeSum f n).coeff i=degreeSum (fun k=>(f k).coeff i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (·+(f n).coeff i) ih

private theorem sum_pick (a : Nat→K) (n s : Nat) :
    degreeSum (fun i=>if i=s then a i else 0) n=if s<n then a s else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degreeSum,ih];by_cases h : n=s
    · subst s;rw [if_pos rfl,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _),zero_add]
    · rw [if_neg h,add_zero];by_cases h' : s<n <;> simp_all [show s<n+1 ↔ s<n by omega]

private theorem sum_agree {R : Type v} [CutoffRing R] (a b : Nat→R) (n : Nat)
    (eq : ∀i,i<n→a i=b i) : degreeSum a n=degreeSum b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degreeSum,degreeSum,ih (fun i h=>eq i (by omega)),eq n (by omega)]

theorem first_inverse_polynomial {p f : Nat} (hp : 1<p) (hq : 1<p^f) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (dom : Joint.DomainLaw K) (N C : Nat) (bound : p^f*C<(p^f)^(N+1)) :
    (CarlitzResidues.unitInverse (1+firstTail (K:=K) (p^f) (N+1))).coeff ((p^f-1)*C)=firstPolynomial (p^f) C := by
  let q:=p^f
  let c:=(q-1)*C
  let T:=firstTail (K:=K) q (N+1)
  let u:=fun s=>powK (-1:K) s*positiveBinom (q*C) (C-s)
  have co : c+C=q*C := by dsimp[c];rw [←Nat.succ_mul,show (q-1).succ=q by dsimp[q];omega]
  have term (s : Nat) (le : s≤C) : (powK (-T) s).coeff c=monomial (c+s) (u s) := by
    rw [negative_power]
    have tc:=tail_coefficient hp hq ch one dom N C s le (by change c+s<(p^f)^(N+1);change q*C<_ at bound;omega)
    change (powK T s).coeff c=_ at tc
    rw [tc]
    have cp : powK (-1:Series K) s=constants.cast (powK (-1:K) s) := by
      rw [constants.pow,constants.neg,constants.one]
    rw [cp,show constants.cast (powK (-1:K) s)=monomial 0 (powK (-1:K) s) from rfl,mono_mul,Nat.zero_add]
  rw [inverse_geometric hq]
  change (degreeSum (powK (-T)) (C+1)).coeff c=_
  rw [sum_coeff,sum_agree _ (fun s=>monomial (c+s) (u s)) (C+1) (fun s h=>term s (by omega))]
  apply Series.ext;funext i;rw [sum_coeff]
  by_cases lo : c≤i
  · let s:=i-c
    have idx : i=c+s := by dsimp[s];omega
    have agree (k : Nat) : (monomial (c+k) (u k)).coeff i=(if k=s then u k else 0) := by
      change (if i=c+k then u k else 0)=_;simp only [show i=c+k ↔ k=s by omega]
    rw [sum_agree _ _ (C+1) (fun k _=>agree k),sum_pick]
    change (if s<C+1 then u s else 0)=(if c≤i ∧ i≤q*C then _ else 0)
    by_cases hi : s≤C
    · rw [if_pos (by omega),if_pos ⟨lo,by omega⟩]
      change powK (-1:K) s*positiveBinom (q*C) (C-s)=_
      rw [show q*C-i=C-s by omega]
    · rw [if_neg (by omega),if_neg (by omega)]
  · have agree (k : Nat) : (monomial (c+k) (u k)).coeff i=(if k=C+1 then u k else 0) ∨ C+1≤k := by
      by_cases h : C+1≤k
      · exact Or.inr h
      · left;change (if i=c+k then _ else 0)=_;rw [if_neg (by omega),if_neg (by omega)]
    rw [sum_agree _ _ (C+1) (fun k h=>(agree k).resolve_right (by omega)),sum_pick,if_neg (Nat.lt_irrefl _)]
    change (0:K)=(if c≤i ∧ i≤q*C then _ else 0);rw [if_neg (by omega)]

end MZV.TerminalLucas
