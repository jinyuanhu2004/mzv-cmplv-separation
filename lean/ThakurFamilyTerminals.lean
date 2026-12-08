import ThakurSingletonCanonical
import ThakurExceptionalValues
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge TerminalLucas PacketCoefficients
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include one hd hp size hq

/-- The terminal form, its actual Lucas order and Eulerian suffixes
needed to identify it from a strict relation. -/
def TerminalProfile (A : Alphabet K) (p : Nat) (W : Word) (L : Nat) := ∃U C,
    W=U++[(A.elems.length-1)*C] ∧ Terminal.terminalOrder p A.elems.length C=L ∧ Positive W ∧
      ∀u T,W=u++T→T≠[]→Thakur.Weak.Eulerian A T

theorem terminal_profiles_equal {I J : Word} {V W : Nat} (PI : TerminalProfile A p I V) (PJ : TerminalProfile A p J W)
    (a b : Nat) (wt : a+1+I.sum=b+1+J.sum) (c : K) (nz : c≠0)
    (line : Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J c)) : V=W := by
  obtain ⟨U,C,rfl,rfl,pI,allI⟩:=PI
  obtain ⟨T,D,rfl,rfl,pJ,allJ⟩:=PJ
  exact strict_terminal_equality one hd A hp size hq a b C D U T pI pJ allI allJ c nz wt line

theorem canonical_terminal_profile {B g : Nat} (hg : ∃i,g=p^i) (k r : Nat) (bg : B=q₀^(k+1)*g) (gb : g<B) :
    TerminalProfile A p (word q₀ B g (r+1)) (q₀*(q₀^r*B)) := by
  obtain ⟨i,ei⟩:=hg
  have pr : q₀^r*B=p^(f*r+(f*(k+1)+i)):=by rw [bg,ei,size,Nat.pow_add p (f*r) _,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul,Nat.pow_mul]
  refine ⟨word q₀ B g r,q₀^r*B,?_,?_,canonical_positive hq gb _,canonical_all_euler one hd A hp size hq ⟨i,ei⟩ k bg gb _⟩
  · simp only [word,List.cons_append,Thakur.FrobeniusDescent.suffix_snoc]
  · rw [pr,Terminal.terminalOrder_power hp.1 hq]

theorem double_terminal_profile {a C : Nat} (pa : 0<a) (pc : 0<C)
    (eu : Thakur.Weak.Eulerian A [a,(q₀-1)*C]) :
    TerminalProfile A p [a,(q₀-1)*C] (Terminal.terminalOrder p q₀ C) := by
  let c:=(q₀-1)*C
  have cp : 0<c:=Nat.mul_pos (by omega) pc
  refine ⟨[a],C,rfl,rfl,?_,?_⟩
  · intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with e|e;exact e ▸ pa;exact e ▸ cp
  · intro u T eq ne;cases u with
    | nil=>change [a,(q₀-1)*C]=T at eq;exact eq ▸ eu
    | cons x u=>exact singleton_all_euler one hd A hp size hq pc u T (congrArg List.tail eq) ne

theorem diagonal_terminal_profile (i : Nat) :
    let J:=p^i;let e:=q₀-1
    TerminalProfile A p [e*J,e*(e*J)] (q₀*(e*J)) := by
  let e:=q₀-1
  let c:=e*p^i
  have pe : 0<e:=by dsimp[e];omega
  have pc : 0<c:=Nat.mul_pos pe (Nat.pow_pos (by have:=hp.1;omega))
  have pos : Positive [c,e*c]:=by intro z hz;simp only [List.mem_cons,List.not_mem_nil,or_false] at hz;rcases hz with r|r;exact r ▸ pc;exact r ▸ Nat.mul_pos pe pc
  have family : Thakur.FrobeniusDescent.LargerFamily p q₀ [c,e*c]:=.diagonal i
  have full:=larger_family_eulerian one hd A hp size hq pos family
  have h:=double_terminal_profile one hd A hp size hq pc pc full
  rw [show Terminal.terminalOrder p q₀ c=q₀*c from Terminal.terminalOrder_small_block hp.1 (by omega) i (by dsimp[e];omega)] at h
  exact h

omit hq in
/-- A leading p-power Q with a sufficiently small low block D has Lucas
maximum D. All allowed binomial coefficients lie in its first block. -/
theorem terminal_low_block {q Q D : Nat} (power : ∃i,Q=p^i) (ql : 1<q)
    (under : q*D≤Q+D) (upper : Q+D<q*Q) : Terminal.terminalOrder p q (Q+D)=q*Q := by
  obtain ⟨i,rfl⟩:=power
  let M:=Terminal.lucasMaximum p q (p^i+D)
  have qq : 0<q:=by omega
  have dQ : D<p^i:=Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt under upper)
  have maxQ : M<p^i:=Nat.lt_of_le_of_lt (Terminal.max_le p q _) ((Nat.div_lt_iff_lt_mul qq).mpr (by simpa only [Nat.mul_comm] using upper))
  have ch:=characteristic_of_prime_power A one hd hp size
  have same (j : Nat) (lo:j<p^i) : positiveBinom (K:=K) (p^i+D) j=positiveBinom D j :=by
    simpa only [Nat.one_mul] using bin_low_block hp.1 ch hd i 1 D j lo
  have dm : D≤M:=by
    apply Terminal.le_max hp.1 qq under
    apply (lucas hp.1 ch one hd _ _).mp;rw [same D dQ,(pos_top _).1];exact one
  have md : M≤D:=by
    apply Nat.le_of_not_lt;intro lt
    have nz:=(lucas hp.1 ch one hd _ _).mpr (Terminal.max_fits hp.1 q (p^i+D))
    change positiveBinom (K:=K) (p^i+D) M≠0 at nz
    exact nz ((same M maxQ).trans ((pos_top _).2 _ lt))
  change q*((p^i+D)-M)=q*p^i
  rw [Nat.le_antisymm md dm,Nat.add_sub_cancel]


/-- The primitive second exceptional double and each p-power multiple
have terminal order qQ, where Q=q^(j+2)p^i. -/
theorem exceptional_terminal_profile (i j : Nat) :
    let q:=q₀;let e:=q-1
    TerminalProfile A p [e*(q^(j+1)*p^i),(q^(j+1+2)-1-e*q^(j+1))*p^i] (q*(q^(j+2)*p^i)) := by
  let q:=q₀
  let e:=q-1
  let J:=p^i
  let L:=q^(j+1)*J
  let Q:=q^(j+2)*J
  let D:=(1+ellDegree q j)*J
  have qp : 0<q:=by dsimp[q];omega
  have ep : 0<e:=by dsimp[e,q];omega
  have jp : 0<J:=Nat.pow_pos (by have:=hp.1;omega)
  have lp : 0<L:=Nat.mul_pos (Nat.pow_pos qp) jp
  have ql : Q=q*L:=by dsimp[Q,L];rw [Nat.pow_succ',Nat.mul_assoc]
  have ls : e*D+J=L:=by
    have oneblock : e*(1+ellDegree q j)+1=q^(j+1):=by
      rw [Nat.mul_add,Nat.mul_one,Nat.pow_succ']
      have b:=CarlitzInterpolation.ell_cost hq j
      change e*ellDegree q j+q=q*q^j at b;have ee : e+1=q:=by dsimp[e];omega
      omega
    simpa only [D,L,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] using congrArg (·*J) oneblock
  have succ (b:Nat): e*b+b=q*b:=by rw [←Nat.succ_mul,show e.succ=q by dsimp[e];omega]
  have ar : (q^(j+1+2)-1-e*q^(j+1))*J=e*(Q+D):=by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_add]
    have vl : q^(j+1+2)*J=q*Q:=by dsimp[Q];rw [Nat.pow_succ' (m:=q) (n:=j+2),Nat.mul_assoc]
    rw [vl,show e*q^(j+1)*J=e*L by dsimp[L];ac_rfl]
    have ed:=succ Q;have el:=succ L;omega
  have qb : 0<Q:=ql ▸ Nat.mul_pos qp lp
  have dl : D<L:=by have:=Nat.le_mul_of_pos_left D ep;omega
  have lq : L<Q:=ql ▸ (by simpa using Nat.mul_lt_mul_of_pos_right hq lp)
  have lower : q*D≤Q+D:=by have:=succ D;omega
  have upper : Q+D<q*Q:=by have:=Nat.mul_le_mul_right Q (show 2≤q by dsimp[q];omega);omega
  have qpwr : ∃k,Q=p^k:=⟨f*(j+2)+i,by dsimp[Q,J,q];rw [size,Nat.pow_add p (f*(j+2)) i,Nat.pow_mul]⟩
  have pc : 0<Q+D:=by omega
  have pa : 0<e*L:=Nat.mul_pos ep lp
  have poss : Positive [e*L,e*(Q+D)]:=by
    intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h;exact h ▸ pa;exact h ▸ Nat.mul_pos ep pc
  have fam0 : Thakur.FrobeniusDescent.LargerFamily p q [e*L,(q^(j+1+2)-1-e*q^(j+1))*J]:=.exceptional i j
  rw [ar] at fam0
  have full:=larger_family_eulerian one hd A hp size hq poss fam0
  have cert:=double_terminal_profile one hd A hp size hq pa pc full
  rw [terminal_low_block one hd A hp size qpwr hq lower upper] at cert
  change TerminalProfile A p [e*L,(q^(j+1+2)-1-e*q^(j+1))*J] (q*Q)
  rw [ar];exact cert


omit [CutoffRing K] one hd in
theorem diagonal_not_power (large : 2<q₀) (i j : Nat) : (q₀-1)*p^i≠p^j := by
  let e:=q₀-1
  have pp : 0<p:=by have:=hp.1;omega
  have ep : 1<e:=by dsimp[e];omega
  have qp : p∣q₀:=by
    have pf : 0<f:=by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
    obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:f≠0)
    exact ⟨p^k,by rw [size,ek,Nat.pow_succ']⟩
  have ndiv : ¬p∣e:=by
    intro bad
    have dp:=Nat.dvd_sub qp bad
    have d : q₀-e=1:=by dsimp[e];omega
    rw [d] at dp;have le:=Nat.le_of_dvd (by decide:0<1) dp;have:=hp.1;omega
  intro eq;change e*p^i=p^j at eq
  have ip : 0<p^i:=Nat.pow_pos pp
  by_cases ij:i≤j
  · obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le ij
    rw [ek,Nat.pow_add,Nat.mul_comm (p^i)] at eq
    have ee:=Nat.eq_of_mul_eq_mul_right ip eq
    cases k with
    | zero=>rw [Nat.pow_zero] at ee;omega
    | succ k=>exact ndiv ⟨p^k,by rw [ee,Nat.pow_succ']⟩
  · have le:=Nat.pow_lt_pow_of_lt hp.1 (show j<i by omega)
    have ge:=Nat.le_mul_of_pos_left (p^i) (by omega:0<e);omega

/-- A diagonal double cannot oppose any nonempty tail of p-power
terminal parameter. The proof uses only the extracted strict period. -/
theorem diagonal_against_profile (large : 2<q₀) (i j a b : Nat) (W : Word) (pj : TerminalProfile A p W (q₀*p^j))
    (c : K) (nz : c≠0) :
    let I:=[(q₀-1)*p^i,(q₀-1)*((q₀-1)*p^i)]
    a+1+I.sum=b+1+W.sum →
    ¬Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I W c) := by
  dsimp only;intro wt per
  have eq:=terminal_profiles_equal one hd A hp size hq (diagonal_terminal_profile one hd A hp size hq i) pj a b wt c nz per
  exact diagonal_not_power A hp size hq large i j (Nat.eq_of_mul_eq_mul_left (by omega : 0<q₀) eq)

/-- Two diagonal tails at equal residual weight are individually
determined by the strict residual. In particular their heads agree. -/
theorem diagonal_pair_identical (i j a b : Nat) (c : K) (nz : c≠0) :
    let E (u:Nat):=[(q₀-1)*p^u,(q₀-1)*((q₀-1)*p^u)]
    a+1+(E i).sum=b+1+(E j).sum →
    Analytic.Jets.PeriodLine q₀ (a+1+(E i).sum) (strictResidual A (a+1) (b+1) (E i) (E j) c) →
    (a+1)::E i=(b+1)::E j := by
  dsimp only;intro wt per
  have eq:=terminal_profiles_equal one hd A hp size hq (diagonal_terminal_profile one hd A hp size hq i)
    (diagonal_terminal_profile one hd A hp size hq j) a b wt c nz per
  have v:=Nat.eq_of_mul_eq_mul_left (by omega:0<q₀) eq
  have ij:=Nat.eq_of_mul_eq_mul_left (by omega:0<q₀-1) v
  rw [ij] at wt ⊢;have ab:a=b:=by omega
  rw [ab]

/-- A diagonal cannot be compared by a strict period with a nonsingleton
canonical tail, in every order of field greater than two. -/
theorem diagonal_canonical_disjoint {B g : Nat} (hg : ∃j,g=p^j) (k r i a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (large : 2<q₀) (c : K) (nz : c≠0) :
    let I:=[(q₀-1)*p^i,(q₀-1)*((q₀-1)*p^i)];let W:=word q₀ B g (r+1)
    a+1+I.sum=b+1+W.sum →
    ¬Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I W c) := by
  obtain ⟨j,ej⟩:=hg
  have pro:=canonical_terminal_profile one hd A hp size hq ⟨j,ej⟩ k r bg gb
  have eq : q₀^r*B=p^(f*r+(f*(k+1)+j)):=by rw [bg,ej,size,Nat.pow_add p (f*r) _,Nat.pow_add p (f*(k+1)) j,Nat.pow_mul,Nat.pow_mul]
  rw [eq] at pro
  exact diagonal_against_profile one hd A hp size hq large i _ a b _ pro c nz

/-- The two exceptional double families cannot be compared by a strict
period over a larger field. Both Frobenius multipliers are arbitrary. -/
theorem exceptional_families_disjoint (i j b a h : Nat) (large : 2<q₀) (c : K) (nz : c≠0) :
    let e:=q₀-1;let I:=[e*p^i,e*(e*p^i)]
    let W:=[e*(q₀^(j+1)*p^b),(q₀^(j+1+2)-1-e*q₀^(j+1))*p^b]
    a+1+I.sum=h+1+W.sum →
    ¬Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (h+1) I W c) := by
  have pr:=exceptional_terminal_profile one hd A hp size hq b j
  dsimp only at pr
  have eq : q₀^(j+2)*p^b=p^(f*(j+2)+b):=by rw [size,Nat.pow_add p (f*(j+2)) b,Nat.pow_mul]
  rw [eq] at pr
  exact diagonal_against_profile one hd A hp size hq large i _ a h _ pr c nz

end MZV.ThakurGauss

