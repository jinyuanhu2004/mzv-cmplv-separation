import TerminalLucas
import ThakurGaussSlopes

/-! Coefficients of powers of the truncated additive series, through its first omitted exponent. -/
namespace MZV.TerminalLucas
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace PacketCoefficients Terminal
variable {K : Type u} [CutoffRing K]

def lacunary (q N : Nat) : Series K := degreeSum (fun i=>X (q^i)) N

theorem lacunary_rec {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (dom : Joint.DomainLaw K)
    (f N : Nat) :
    lacunary (p^f) N+X ((p^f)^N)=X 1+powK (lacunary (K:=K) (p^f) N) (p^f) := by
  let q:=p^f
  have pq : 0<p^f:=Nat.pow_pos (by omega) 
  induction N with
  | zero =>
    change (0:Series K)+X 1=X 1+powK 0 (p^f)
    rw [zero_add,pow_zero_base pq,add_zero]
  | succ n ih =>
    change (lacunary q n+X (q^n))+X (q^(n+1))=X 1+powK (lacunary q n+X (q^n)) (p^f)
    rw [FieldFrobenius.pow_add_prime_power hp (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain dom),
      Xpow,←add_assoc,←ih,Nat.pow_succ]

theorem lacunary_initial (one : (1:K)≠0) {q : Nat} (hq : 1<q) (n : Nat) :
    ThakurGauss.Initial (lacunary (K:=K) q (n+1)) 1 1 := by
  induction n with
  | zero =>
    change ThakurGauss.Initial (0+X (K:=K) 1) 1 1
    rw [zero_add];exact ⟨⟨fun i h=>if_neg (by omega),one⟩,rfl⟩
  | succ n ih =>
    have large : 1<q^(n+1) := by
      rw [Nat.pow_succ];exact Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    have van (i : Nat) (hi : i≤1) : (X (K:=K) (q^(n+1))).coeff i=0:=if_neg (by omega)
    exact ⟨hasXOrder_add_of_zero_through ih.ord van,
      (show (lacunary q (n+1)).coeff 1+(X (q^(n+1))).coeff 1=(1:K) by rw [van _ (by decide),add_zero,ih.lead])⟩

private theorem lacunary_pascal {p f N : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (dom : Joint.DomainLaw K) (r n : Nat) (lo : 0<n) (hi : n<(p^f)^N) :
    let q:=p^f; let S:=lacunary (K:=K) q N
    (powK S (r+1)).coeff n=(powK S r).coeff (n-1)+(powK S (r+q)).coeff n := by
  let q:=p^f
  let S:=lacunary (K:=K) q N
  have eq:=congrArg (fun z : Series K=>(z*powK S r).coeff n) (lacunary_rec hp ch dom f N)
  change ((S+X (q^N))*powK S r).coeff n=((X 1+powK S q)*powK S r).coeff n at eq
  rw [add_mul,add_mul] at eq
  change (powK S (r+1)).coeff n+(X (q^N)*powK S r).coeff n=(X 1*powK S r).coeff n+(powK S q*powK S r).coeff n at eq
  rw [monomial_mul_coeff,if_neg (Nat.not_le.mpr hi : ¬q^N≤n),add_zero,monomial_mul_coeff,if_pos (by omega : 1≤n),one_mul,
    ←FieldMoments.pow_add,Nat.add_comm q r] at eq
  exact eq

theorem lacunary_coefficient {p f : Nat} (hp : 1<p) (hq : 1<p^f) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (dom : Joint.DomainLaw K) (N r k : Nat)
    (hi : r+(p^f-1)*k<(p^f)^(N+1)) :
    (powK (lacunary (K:=K) (p^f) (N+1)) r).coeff (r+(p^f-1)*k)=positiveBinom (r+p^f*k) k := by
  let q:=p^f
  let S:=lacunary (K:=K) q (N+1)
  have qp : p∣q := by cases f with
                       | zero => simp at hq
                       | succ f => exact ⟨p^f, Nat.pow_succ' ..⟩
  induction k generalizing r with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,pos_zero]
    simpa only [Nat.one_mul,pow_one_base] using ((lacunary_initial one hq N).power one dom r).lead
  | succ k prev =>
    induction r with
    | zero =>
      have nz : 0<(q-1)*(k+1) := Nat.mul_pos (by dsimp[q];omega) (by omega)
      have vanish : positiveBinom (K:=K) (q*(k+1)) (k+1)=0 := by
        apply Classical.byContradiction;intro non
        have := shifted hp qp (k+1) ((lucas hp ch one dom _ _).mp non);omega
      simp only [Nat.zero_add]
      change (if (q-1)*(k+1)=0 then (1:K) else 0)=_
      rw [if_neg (by omega),vanish]
    | succ r next =>
      let n:=r+1+(q-1)*(k+1)
      have eqn : n=r+q+(q-1)*k := by dsimp[n];rw [Nat.mul_succ];dsimp[q] at *;omega
      have eq1 : n-1=r+(q-1)*(k+1) := by dsimp[n];omega
      change (powK S (r+1)).coeff n=positiveBinom (r+1+q*(k+1)) (k+1)
      rw [lacunary_pascal hp ch dom r n (by dsimp[n];omega) hi,eq1]
      have el := next (by change r+(q-1)*(k+1)<_;change n<_ at hi;dsimp[n] at hi;omega)
      have er := prev (r+q) (by change r+q+(q-1)*k<_;rw [←eqn];exact hi)
      change (powK S r).coeff (r+(q-1)*(k+1))=_ at el
      change (powK S (r+q)).coeff (r+q+(q-1)*k)=_ at er
      rw [el,eqn,er,show r+1+q*(k+1)=(r+q*(k+1))+1 by omega,pos_pascal]
      rw [Nat.mul_succ];congr 2 <;> omega

theorem reciprocal_term {p f : Nat} (hp : 1<p) (hq : 1<p^f) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (dom : Joint.DomainLaw K) (N C s : Nat) (le : s≤C)
    (bound : (p^f-1)*C+s<(p^f)^(N+1)) :
    (powK (lacunary (K:=K) (p^f) (N+1)) (p^f*s)).coeff ((p^f-1)*C+s)=positiveBinom (p^f*C) (C-s) := by
  let q:=p^f
  have qs : q*s=(q-1)*s+s := by rw [←Nat.succ_mul,show (q-1).succ=q by dsimp[q];omega]
  have e : q*s+(q-1)*(C-s)=(q-1)*C+s := by
    rw [qs,Nat.mul_sub,Nat.add_right_comm,Nat.add_assoc]
    have := Nat.mul_le_mul_left (q-1) le;omega
  have d : q*s+q*(C-s)=q*C := by rw [←Nat.mul_add, Nat.add_sub_of_le le]
  have h:=lacunary_coefficient hp hq ch one dom N (q*s) (C-s) (by change q*s+(q-1)*(C-s)<_;rw [e];exact bound)
  change (powK (lacunary (K:=K) q (N+1)) (q*s)).coeff (q*s+(q-1)*(C-s))=positiveBinom (q*s+q*(C-s)) (C-s) at h
  rwa [e,d] at h

/-- In the variable Y=1-X the exponent of the s-th term is (q−1)C+s. -/
def firstPolynomial (q C : Nat) : Series K := ⟨fun i=>
  if (q-1)*C≤i ∧ i≤q*C then powK (-1) (i-(q-1)*C)*positiveBinom (q*C) (q*C-i) else 0⟩

theorem firstPolynomial_order {p f : Nat} (hp : 1<p) (hq : 1<p^f) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (dom : Joint.DomainLaw K) (C : Nat) :
    HasXOrder (firstPolynomial (K:=K) (p^f) C) (terminalOrder p (p^f) C) := by
  let q:=p^f
  let B:=lucasMaximum p q C
  let m:=terminalOrder p q C
  have qp : 0<q:=by dsimp[q];omega
  have bq : q*B≤C := by
    rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le qp).mp (max_le p q C)
  have bc : B≤C:=Nat.le_trans (Nat.le_mul_of_pos_left _ qp) bq
  have me : m=q*C-q*B:=Nat.mul_sub .. 
  have co : (q-1)*C+C=q*C := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have top : m+q*B=q*C := by rw [me];exact Nat.sub_add_cancel (Nat.mul_le_mul_left _ bc)
  have win : (q-1)*C≤m ∧ m≤q*C := by omega
  constructor
  · intro i lt
    change i<m at lt
    change (if (q-1)*C≤i ∧ i≤q*C then _ else (0:K))=0
    split
    · rename_i hi
      have j := Nat.mod_add_div (q*C-i) q
      rw [bin_prime_power_coeff hp ch dom f];split
      · rename_i dj
        change (q*C-i)%q=0 at dj
        rw [dj,Nat.zero_add] at j
        have div : q*((q*C-i)/q)≤C := by omega
        have van : positiveBinom (K:=K) C ((q*C-i)/q)=0 := by
          apply Classical.byContradiction;intro nz
          have le:=le_max hp qp div ((lucas hp ch one dom _ _).mp nz)
          have prod:=Nat.mul_le_mul_left q le
          change q*((q*C-i)/q)≤q*B at prod;omega
        rw [van,mul_zero]
      · exact mul_zero _
    · rfl
  · change (if (q-1)*C≤m ∧ m≤q*C then _ else (0:K))≠0
    rw [if_pos win,bin_prime_power_coeff hp ch dom f]
    change powK (-1) _*(if (q*C-m)%q=0 then positiveBinom C ((q*C-m)/q) else (0:K))≠0
    rw [show q*C-m=q*B by omega,Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ qp]
    apply dom
    · have neg : -(1:K)≠0 := by intro h;have h':=(add_neg (1:K));rw [h,add_zero] at h';exact one h'
      generalize m-(q-1)*C=n
      induction n with
      | zero => exact one
      | succ n ih => exact dom _ _ neg ih
    · exact (lucas hp ch one dom _ _).mpr (max_fits hp q C)

end MZV.TerminalLucas
