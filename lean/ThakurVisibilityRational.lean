import ThakurVisibilityReversal
import CarlitzCanonicalOrders

namespace MZV.ThakurVisibility.Reversed
open Thakur CutoffRing Carlitz Carlitz.Analytic FiniteFieldAverage FieldMoments PacketCoefficients
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra Joint
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {S : Type u} [CutoffRing S] : Std.Associative (fun a b : S=>a*b) := ⟨mul_assoc⟩
private local instance {S : Type u} [CutoffRing S] : Std.Commutative (fun a b : S=>a*b) := ⟨mul_comm⟩

def atom (θ : R) (z t : Nat) : Series R := monomial z (powK θ t)

def ordinary (θ : R) (q u m : Nat) : Nat → Nat → Series R
  | _,0=>1
  | s,d+1=>powK (1-atom θ (u*q^s) u) m*ordinary θ q u m (s+1) d

section Polynomial
variable (θ : R)
private theorem atom_mul (a b c d : Nat) : atom θ a b*atom θ c d=atom θ (a+c) (b+d) := by
  rw [atom,atom,mono_mul,←pow_add];rfl

private theorem atom_pow (a b n : Nat) : powK (atom θ a b) n=atom θ (a*n) (b*n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [powK,ih,atom_mul,Nat.mul_succ,Nat.mul_succ,Nat.add_comm a,Nat.add_comm b]

theorem ordinary_expand (q u m d s : Nat) :
    ordinary θ q u m s d=fold m d (fun cs=>atom θ (u*q^s*digitValue q cs) (u*cs.sum)) := by
  induction d generalizing s with
  | zero=>rfl
  | succ d ih=>
    let A:=atom θ (u*q^s) u
    let P:=ordinary θ q u m (s+1) d
    change powK (1-A) m*P=choose m _
    rw [←choose_pow,choose_map (·*P) (fun a b=>sub_mul a b P)]
    apply choose_congr;intro c
    dsimp only [P];rw [ih,fold_map (powK A c*·) (mul_sub _)]
    apply fold_congr;intro cs _
    change powK (atom θ (u*q^s) u) c*atom θ (u*q^(s+1)*digitValue q cs) (u*cs.sum)=_
    rw [atom_pow,atom_mul]
    congr 1
    · change u*q^s*c+u*q^(s+1)*digitValue q cs=u*q^s*(c+q*digitValue q cs)
      rw [Nat.mul_add,Nat.pow_succ];ac_rfl
    · exact (Nat.mul_add ..).symm

private theorem spread_atom {q : Nat} (hq : 0<q) (a b : Nat) :
    spread q (atom θ a b)=atom θ (q*a) b := by
  apply Series.ext;funext n
  by_cases eq:n=q*a
  · subst n;simp [spread,atom,monomial,Nat.mul_div_cancel_left _ hq]
  · change (if n%q=0 then (if n/q=a then powK θ b else 0) else 0)=if n=q*a then powK θ b else 0
    rw [if_neg eq];by_cases z:n%q=0
    · rw [if_pos z,if_neg (by intro x;have:=Nat.mod_add_div n q;rw [z,x,Nat.zero_add] at this;exact eq this.symm)]
    · rw [if_neg z]

private theorem spread_ordinary {q : Nat} (hq : 0<q) (u m s d : Nat) :
    spread q (ordinary θ q u m s d)=ordinary θ q u m (s+1) d := by
  rw [ordinary_expand,ordinary_expand,fold_map (spread q) ((spread_sub q))]
  apply fold_congr;intro cs _
  rw [spread_atom θ hq,Nat.pow_succ]
  congr 1;ac_rfl

private theorem ordinary_step (q u m s d : Nat) :
    ordinary θ q u m s (d+1)=ordinary θ q u m s d*powK (1-atom θ (u*q^(s+d)) u) m := by
  induction d generalizing s with
  | zero=>change _*1=1*_;rw [mul_one,one_mul,Nat.add_zero]
  | succ d ih=>
    change _*ordinary θ q u m (s+1) (d+1)=(_*ordinary θ q u m (s+1) d)*_
    rw [ih,show s+1+d=s+(d+1) by omega,mul_assoc]

private theorem atom_low (a b m i : Nat) (hi : i<a) :
    (powK (1-atom θ a b) m).coeff i=(1:Series R).coeff i := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [powK,sub_mul,one_mul]
    change (powK (1-atom θ a b) m).coeff i-(monomial a (powK θ b)*powK (1-atom θ a b) m).coeff i=_
    rw [monomial_mul_coeff,if_neg (by omega : ¬a≤i),sub_eq_add_neg,neg_zero,add_zero,ih]

private theorem ordinary_stable {q : Nat} (u : Nat) (hu : 0<u) (L d i : Nat) (hi : i<q^d) :
    (ordinary θ q u L 0 (d+1)).coeff i=(ordinary θ q u L 0 d).coeff i := by
  rw [ordinary_step]
  have eq:=Jets.coefficient_mul_agree (ordinary θ q u L 0 d) _ 1 i
    (fun j h=>atom_low θ (u*q^(0+d)) u L j (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h hi)
      (by simpa using Nat.le_mul_of_pos_left (q^d) hu)))
  simpa only [mul_one] using eq

private theorem ordinary_constant {q : Nat} (qp : 0<q) (L d : Nat) : (ordinary θ q 1 L 0 d).coeff 0=1 := by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [ordinary_stable θ 1 (by decide) L d _ (Nat.pow_pos qp),ih]

private theorem fixed_ordinary {q : Nat} (hq : 1<q) (L d i : Nat) (hi : i<q^(d+1)) :
    (ordinary θ q 1 L 0 (d+1)).coeff i=
      (powK (1-atom θ 1 1) L*spread q (ordinary θ q 1 L 0 (d+1))).coeff i := by
  let F:=powK (1-atom θ 1 1) L
  have bre := Jets.coefficient_mul_agree F (spread q (ordinary θ q 1 L 0 d))
    (spread q (ordinary θ q 1 L 0 (d+1))) i (by
      intro j hj
      change (if j%q=0 then _ else 0)=(if j%q=0 then _ else 0)
      by_cases z:j%q=0
      · simp only [z,if_true]
        exact (ordinary_stable θ 1 (by decide) L d (j/q) ((Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr
          (by rw [←Nat.pow_succ];exact Nat.lt_of_le_of_lt hj hi))).symm
      · simp only [z,if_false])
  rw [spread_ordinary θ (by omega : 0<q)] at bre
  exact bre

/-- A unit-normalized solution to the forward reversed equation agrees,
through the full node precision, with the actual finite product. -/
theorem ordinary_agreement {q : Nat} (hq : 1<q) (L d : Nat) (U : Series R) (unit : U.coeff 0=1)
    (direct : ∀n,n<q^(d+1)→U.coeff n=(powK (1-atom θ 1 1) L*spread q U).coeff n) :
    ∀n,n<q^(d+1)→U.coeff n=(ordinary θ q 1 L 0 (d+1)).coeff n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro small
    by_cases zz:n=0
    · subst n;rw [unit ,ordinary_constant θ (by omega)]
    rw [direct n small,fixed_ordinary θ hq L d n small]
    apply Jets.coefficient_mul_agree;intro j bound
    change (if j%q=0 then _ else 0)=(if j%q=0 then _ else 0)
    by_cases z:j%q=0
    · simp only [z,if_true]
      have lt : j/q<n := by
        by_cases jz:j=0
        · subst j;simp;omega
        · exact Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) hq) bound
      exact ih _ lt (by omega)
    · simp only [z,if_false]


end Polynomial

/-- Reversal of the theta coefficient polynomial to the integral x-coordinate. -/
def rev (n : Nat) (F : Series K) : Series K := ⟨fun i=>if i≤n then F.coeff (n-i) else 0⟩

private theorem rev_sub (n : Nat) (F G : Series K) : rev n (F-G)=rev n F-rev n G := by
  apply Series.ext;funext i
  change (if i≤n then F.coeff (n-i)-G.coeff (n-i) else 0)=
    (if i≤n then F.coeff (n-i) else 0)-(if i≤n then G.coeff (n-i) else 0)
  by_cases hi:i≤n <;> simp only [hi,if_true,if_false,sub_eq_add_neg,neg_zero,add_zero]

private theorem rev_zero (n : Nat) : rev n (0:Series K)=0 := by
  apply Series.ext;funext i;change (if i≤n then (0:K) else 0)=0;simp

private theorem rev_X {t n : Nat} (le : t≤n) : rev n (X (K:=K) t)=X (n-t) := by
  apply Series.ext;funext i
  change (if i≤n then (if n-i=t then 1 else 0) else 0)=if i=n-t then 1 else 0
  by_cases h:i=n-t
  · rw [if_pos (by omega : i≤n),if_pos (by omega : n-i=t),if_pos h]
  · rw [if_neg h];by_cases lo:i≤n
    · rw [if_pos lo,if_neg (by omega : n-i≠t)]
    · rw [if_neg lo]

section Ambient
variable (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- After multiplying by x^n, the actual coefficient at theta=1/x
is the reversal of its bivariate coefficient polynomial in theta. -/
theorem specialization {q : Nat} (hq : 0<q) (L d n : Nat) :
    (incl one dom).cast (X n)*(ordinary (theta one dom) q 1 L 0 d).coeff n=
      (incl one dom).cast (rev n ((product (K:=K) q 1 L 0 d).coeff n)) := by
  let I:=incl one dom
  let t:=theta one dom
  let fromA (S : Series (Coefficient one dom)) := I.cast (X n)*S.coeff n
  let fromB (S : Bi K) := I.cast (rev n (S.coeff n))
  change fromA (ordinary t q 1 L 0 d)=fromB (product q 1 L 0 d)
  rw [ordinary_expand,expand,fold_map fromA (by intro a b;exact mul_sub ..),
    fold_map fromB (by intro a b;exact (congrArg I.cast (rev_sub n (a.coeff n) (b.coeff n))).trans (CarlitzSubspace.map_sub ..))]
  apply fold_congr;intro cs _
  simp only [Nat.pow_zero,Nat.one_mul]
  by_cases e : n=digitValue q cs
  · have le : cs.sum≤n := e ▸ value_dominates q hq cs
    change I.cast (X n)*(if n=digitValue q cs then powK t cs.sum else 0)=
      I.cast (rev n (if n=digitValue q cs then X cs.sum else 0))
    rw [if_pos e,if_pos e,rev_X le]
    exact shifted_theta one dom le
  · change I.cast (X n)*(if n=digitValue q cs then powK t cs.sum else 0)=
      I.cast (rev n (if n=digitValue q cs then X cs.sum else 0))
    rw [if_neg e,if_neg e,rev_zero,I.zero,mul_zero]

/-- The recurrence obtained over the actual rational-function coefficient
field also forces L to be a q-power; theta is the concrete inverse of x. -/
theorem power_of_ambient_recurrence {p f N L m0 : Nat} (hp : 1<p) (hq : 2<p^(f+1))
    (ch : HasCharacteristic p K) (lp : 0<L) (small : L<(p^(f+1))^(N+1))
    (bal : (p^(f+1)-1)*m0+L=(p^(f+1))^(N+1))
    (rec : let q:=p^(f+1);let Q:=q^(N+1);let D:=q^N
           ∀n,m0<n→n<Q-D→(ordinary (theta one dom) q 1 L 0 (N+1)).coeff (n+D)=
             powK (theta one dom) Q*(ordinary (theta one dom) q 1 L 0 (N+1)).coeff n) :
    ∃b,L=(p^(f+1))^b := by
  let q:=p^(f+1)
  let Q:=q^(N+1)
  let D:=q^N
  let I:=incl one dom
  let t:=theta one dom
  let A:=ordinary t q 1 L 0 (N+1)
  let F:=product (K:=K) q 1 L 0 (N+1)
  have qp : 0<q:=by dsimp [q];omega
  apply power_of_gap hp hq ch dom one lp small bal
  intro n lo hi
  change n<Q-D at hi
  have step : A.coeff (n+D)=powK t Q*A.coeff n := rec n lo hi
  have flip : I.cast (X Q)*A.coeff (n+D)=A.coeff n := by
    have ee : powK t Q*I.cast (X Q)=1 := theta_exponents one dom Q
    rw [step,←mul_assoc,mul_comm (I.cast (X Q)),ee,one_mul]
  have specialize (i : Nat) : I.cast (X i)*A.coeff i=I.cast (rev i (F.coeff i)) :=
    specialization one dom qp L (N+1) i
  have same : rev n (F.coeff n)=X (Q-D)*rev (n+D) (F.coeff (n+D)) := by
    apply embed_injective one dom
    change I.cast _=I.cast _
    rw [I.mul,←specialize,←specialize,mul_comm (I.cast (X (Q-D))),mul_assoc,
      mul_comm (A.coeff (n+D)) (I.cast (X (Q-D))),←mul_assoc,←I.mul,←X_add,
      show n+D+(Q-D)=n+Q by omega,X_add,I.mul,mul_assoc,flip]
  change F.coeff n=0
  apply Series.ext;funext i
  by_cases h:i≤n
  · have hh:=congrArg (fun S : Series K=>S.coeff (n-i)) same
    change (if n-i≤n then (F.coeff n).coeff (n-(n-i)) else 0)=(X (Q-D)*rev (n+D) (F.coeff (n+D))).coeff (n-i) at hh
    rw [if_pos (Nat.sub_le _ _),show n-(n-i)=i by omega,Xcoeff,if_neg (by omega : ¬Q-D≤n-i)] at hh
    exact hh
  · exact coefficient_bound q L (N+1) n qp i (by omega)


private theorem atom_frobenius {T : Type w} [CutoffRing T] {q : Nat}
    (fs : CarlitzSubspace.Frobenius (Series T) q) (t : T) (j a b : Nat) :
    powK (1-atom t a b) (q^j)=1-atom t (a*q^j) (b*q^j) := by
  simpa only [CarlitzSubspace.iterate_power,CarlitzSubspace.pow_one_base,atom_pow] using
    CarlitzInterpolation.iter_sub fs j (1:Series T) (atom t a b)

/-- The q-power step of the two-node obstruction for an actual reversed
gauge over Fq((1/theta)). The hypotheses are its ordinary reversal congruence
and the first-node divisor and degree bound. The formal theta variable has
been fully specialized to the ambient theta=1/x. -/
theorem power_of_actual_quotient (A : Alphabet K) {p f N L w m0 : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length) (lp : 0<L)
    (small : L<A.elems.length^(N+1)) (bal : (A.elems.length-1)*m0+L=A.elems.length^(N+1))
    (weights : L+w=A.elems.length^(N+2))
    (U V : Series (Coefficient one dom)) (unit : U.coeff 0=1)
    (back : ∀n,n<A.elems.length^(N+1)→(spread A.elems.length U).coeff n=
      (powK (1-atom (theta one dom) 1 1) w*U).coeff n)
    (factor : U=powK (1-atom (theta one dom) 1 A.elems.length)
      ((A.elems.length-1)*A.elems.length^N)*V)
    (degree : Bounded V (m0+A.elems.length^N)) : ∃b,L=A.elems.length^b := by
  let q:=A.elems.length
  let Q:=q^(N+1)
  let D:=q^N
  let t:=theta one dom
  let B:=1-atom t 1 1
  let F:=1-atom t 1 q
  have qp : 0<q:=by dsimp [q];omega
  have qD : q*D=Q := (Nat.pow_succ' ..).symm
  have total : D+(q-1)*D=Q := by rw [Nat.add_comm,←Nat.succ_mul,show (q-1).succ=q by omega];exact qD
  obtain ⟨_,fs⟩:=ambient_frobenius one dom A hp size (by omega)
  have direct (n : Nat) (hn : n<Q) : U.coeff n=(powK B L*spread q U).coeff n := by
    have mul := Jets.coefficient_mul_agree (powK B L) (spread q U) (powK B w*U) n
      (fun i hi=>back i (Nat.lt_of_le_of_lt hi hn))
    rw [←mul_assoc,←pow_add,weights] at mul
    have power : powK B (q^(N+2))=1-atom t (q^(N+2)) (q^(N+2)) := by
      simpa only [Nat.one_mul] using atom_frobenius fs t (N+2) 1 1
    rw [power,sub_mul,one_mul] at mul
    have late : n<q^(N+2) := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right qp (by omega))
    change _=U.coeff n-(monomial (q^(N+2)) _*U).coeff n at mul
    rw [monomial_mul_coeff,if_neg (by omega : ¬q^(N+2)≤n),sub_eq_add_neg,neg_zero,add_zero] at mul
    exact mul.symm
  have eq : (1-atom t D Q)*U=(1-atom t Q (q*Q))*V := by
    have pd : powK F D=1-atom t D Q := by
      have e:=atom_frobenius fs t N 1 q
      change powK F D=1-atom t (1*D) (q*D) at e;rwa [Nat.one_mul,qD] at e
    have pq : powK F Q=1-atom t Q (q*Q) := by
      simpa only [Nat.one_mul] using atom_frobenius fs t (N+1) 1 q
    rw [←pd,←pq,factor,←mul_assoc,←pow_add,total]
  have agree:=ordinary_agreement t (by dsimp [q];omega : 1<q) L N U unit direct
  rw [size] at hq small bal ⊢
  apply power_of_ambient_recurrence one dom hp.1 hq (characteristic_of_prime_power A one dom hp size) lp small bal
  intro q' Q' D' n lo hi
  have qeq : q'=q := size.symm
  have hq': Q'=Q := congrArg (·^(N+1)) qeq
  have hd': D'=D := congrArg (·^N) qeq
  change n<Q'-D' at hi
  rw [hq',hd'] at hi
  change (ordinary t q' 1 L 0 (N+1)).coeff (n+D')=powK t Q'*(ordinary t q' 1 L 0 (N+1)).coeff n
  rw [qeq,hd',hq',←agree (n+D) (by omega),←agree n (by omega)]
  have ev:=congrArg (fun S : Series (Coefficient one dom)=>S.coeff (n+D)) eq
  rw [sub_mul,one_mul,sub_mul,one_mul] at ev
  change U.coeff (n+D)-(monomial D (powK t Q)*U).coeff (n+D)=
    V.coeff (n+D)-(monomial Q (powK t (q*Q))*V).coeff (n+D) at ev
  rw [monomial_mul_coeff,if_pos (by omega : D≤n+D),Nat.add_sub_cancel,monomial_mul_coeff,if_neg (by omega : ¬Q≤n+D),
    degree _ (by change m0+D<n+D;omega),show (0:Coefficient one dom)-0=0 by rw [sub_eq_add_neg,neg_zero,add_zero]] at ev
  exact (sub_plus _ _).symm.trans (by rw [ev,zero_add])

end Ambient

end MZV.ThakurVisibility.Reversed
