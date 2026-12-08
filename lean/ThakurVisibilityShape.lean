import ThakurVisibilityPackets

namespace MZV.ThakurVisibility
open Thakur Carlitz CarlitzCanonical FieldMoments Joint GeneralGrowth Packets ImpurePackets Terminal

variable {K : Type u} [CutoffRing K]

theorem highest_unit {p N : Nat} (hp : 1<p) (hN : 0<N) :
    ∃b, p^b≤N ∧ N<p^(b+1) := by
  have aux (i : Nat) (hi : N<p^i) : ∃b,p^b≤N ∧ N<p^(b+1) := by
    induction i with
    | zero => simp at hi;omega
    | succ i ih =>
      by_cases lt : N<p^i
      · exact ih lt
      · exact ⟨i,by omega,hi⟩
  exact aux N (Nat.lt_pow_self hp)

private theorem high_digit {p b N : Nat} (hp : 1<p) (le : p^b≤N) (lt : N<p^(b+1)) :
    0<digit p N b := by
  have pp : 0<p^b := Nat.pow_pos (by omega)
  have l : 0<N/p^b := Nat.div_pos le pp
  have u : N/p^b<p := (Nat.div_lt_iff_lt_mul pp).2 (by simpa [Nat.pow_succ,Nat.mul_comm] using lt)
  simpa [digit,Nat.mod_eq_of_lt u] using l

private theorem one_digit {p : Nat} (hp : 1<p) (b i : Nat) :
    digit p (p^b) i=if i=b then 1 else 0 := by
  have e:=digit_block hp b 0 1 i (Nat.pow_pos (by omega))
  simp only [Nat.mul_one,Nat.zero_add] at e
  rw [e]
  by_cases l:i<b
  · rw [if_pos l,if_neg (by omega : i≠b)];simp [digit]
  · rw [if_neg l]
    by_cases eq:i=b
    · rw [if_pos eq,eq,Nat.sub_self];simp [digit,Nat.mod_eq_of_lt hp]
    · rw [if_neg eq]
      have gt : 1<p^(i-b) := by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt hp (show 0<i-b by omega)
      simp [digit,Nat.div_eq_of_lt gt]

/-- At a nonzero low remainder D below a p-power block, the largest digit
unit of D fits under C/q and saves more than D from the first chart. -/
theorem high_remainder {p f t m D C : Nat} (hp : 1<p) (hf : 0<f)
    (lo : p^(f-1)≤m) (rem : D<p^t) (nonzero : 0<D) (eq : C=m*p^t+D) :
    D<p^f*lucasMaximum p (p^f) C := by
  obtain ⟨b,bl,ub⟩:=highest_unit hp nonzero
  have bt : b<t := (Nat.pow_lt_pow_iff_right hp).mp (Nat.lt_of_le_of_lt bl rem)
  have bp : 0<p^b:=Nat.pow_pos (by omega)
  have minPow : p*p^b≤p^t := by
    rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right (by omega) (by omega)
  have pp : p≤p^f := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤f by omega)
  have qsplit : p^f=p^(f-1)*p := by rw [←Nat.pow_succ];congr 1;omega
  have bound : p^f*p^b≤C := by
    rw [qsplit,Nat.mul_assoc,eq]
    exact Nat.le_trans (Nat.mul_le_mul lo minPow) (Nat.le_add_right ..)
  have sub : Subdigits p (p^b) C := by
    intro i
    change digit p (p^b) i≤digit p C i
    rw [one_digit hp]
    by_cases n:i=b
    · rw [if_pos n,n,eq,Nat.add_comm,Nat.mul_comm m,digit_block hp t D m b rem,if_pos bt]
      exact high_digit hp bl ub
    · rw [if_neg n];omega
  have le:=le_max hp (Nat.pow_pos (by omega : 0<p)) bound sub
  have lt : D<p^f*p^b := Nat.lt_of_lt_of_le (by simpa [Nat.pow_succ'] using ub) (Nat.mul_le_mul_right _ pp)
  exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ le)

/-- The sharp leading chart cuts the total prefix-plus-head down to the
top block mT; a positive low remainder excludes equality. -/
theorem first_chart_block {p f t m D C a V : Nat} (hp : 1<p) (hf : 0<f) (lo : p^(f-1)≤m)
    (rem : D<p^t) (eq : C=m*p^t+D) (chart : a+V+(p^f-1)*C≤terminalOrder p (p^f) C) :
    a+V≤m*p^t ∧ (0<D → a+V<m*p^t) := by
  let q:=p^f
  let B:=lucasMaximum p q C
  have bLe : B≤C := Nat.le_trans (max_le p q C) (Nat.div_le_self ..)
  have epos : 0<q:=Nat.pow_pos (by omega)
  have z : (q-1)*C+C=q*C := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  change a+V+(q-1)*C≤q*(C-B) at chart
  rw [Nat.mul_sub] at chart
  have mul : q*B≤q*C := Nat.mul_le_mul_left q bLe
  have co : a+V+q*B≤C := by omega
  by_cases ds : D=0
  · constructor <;> omega
  · have strict:=high_remainder hp hf lo rem (by omega : 0<D) eq
    change D<q*B at strict
    omega


private theorem remove_high {p b N : Nat} (hp : 1<p) (le : p^b≤N) (lt : N<p^(b+1)) (i : Nat) :
    digit p (N-p^b) i≤digit p N i := by
  let u:=p^b
  let m:=N/u
  let r:=N%u
  have up : 0<u:=Nat.pow_pos (by omega)
  have mp : 0<m := Nat.div_pos le up
  have mh : m<p := (Nat.div_lt_iff_lt_mul up).2 (by simpa [Nat.pow_succ,Nat.mul_comm] using lt)
  have rh : r<u:=Nat.mod_lt _ up
  have nr : r+u*m=N:=Nat.mod_add_div ..
  have nr' : N-u=r+u*(m-1) := by rw [Nat.mul_sub,Nat.mul_one];have:=Nat.le_mul_of_pos_right u mp;omega
  rw [nr',←nr, digit_block hp b r (m-1) i rh,digit_block hp b r m i rh]
  by_cases l:i<b
  · rw [if_pos l,if_pos l];exact Nat.le_refl _
  · rw [if_neg l,if_neg l]
    by_cases v:i-b=0
    · simp only [v,digit,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt mh,Nat.mod_eq_of_lt (by omega : m-1<p)];omega
    · have big : p≤p^(i-b) := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1≤i-b)
      simp only [digit,Nat.div_eq_of_lt (by omega : m-1<p^(i-b)),Nat.zero_mod,Nat.zero_le]

private theorem degree_one_le (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) {p f a k : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length) (ha : 0<a)
    (adm : admissible p A.elems.length a [k]) : degreeOrder A one dom a 1≤a+k := by
  obtain ⟨xs,min⟩:=least_from_finite hp.1 ha (field_minimum A hp size hq) ⟨[k],rfl,adm⟩
  have ord:=unique_order (degreeOrder_spec A one dom ha 1)
    (order_from_least A hp.1 hq (characteristic_of_prime_power A one dom hp size) one dom ha min)
  rw [ord,Nat.one_mul]
  exact Nat.add_le_add_left (by simpa [offsetCost] using min.least [k] rfl adm) _

/-- A large top block can occur only for the exceptional diagonal pair.
Here the chart and the critical inequality refer to concrete numerical
invariants, including the actual valuation of S₁(a). -/
theorem large_block_diagonal (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) {p f a V C m D t : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 2<p^f) (hf : 0<f)
    (ha : 0<a) (even : p^f-1∣a) (big : p^(f-1)<m) (top : m<p^f)
    (rem : D<p^t) (cform : C=m*p^t+D)
    (chart : a+V+(p^f-1)*C≤terminalOrder p (p^f) C)
    (critical : (p^f-1)*((p^f-1)*C)<p^f*degreeOrder A one dom a 1) :
    a=(p^f-1)*p^t ∧ C=(p^f-1)*p^t ∧ V=0 := by
  let q:=p^f
  let e:=q-1
  let T:=p^t
  let G:=q*T
  let N:=G-a
  have gp : G=p^(f+t) := (Nat.pow_add ..).symm
  have hp0 : 0<p:=Nat.lt_trans (by decide) hp.1
  have tp : 0<T:=Nat.pow_pos hp0
  have ep : 0<e := by dsimp [e,q];omega
  obtain ⟨cap,strict⟩:=first_chart_block hp.1 hf (Nat.le_of_lt big) rem cform chart
  have mt : m*T+T≤G := by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right T (by omega : m+1≤q)
  have nmin : T≤N := by change a+V≤m*T at cap;dsimp [N];omega
  have ng : N<G := Nat.sub_lt (Nat.mul_pos (by dsimp [q];omega) tp) ha
  obtain ⟨b,bl,bu⟩:=highest_unit hp.1 (Nat.lt_of_lt_of_le tp nmin)
  let u:=p^b
  have up : 0<u:=Nat.pow_pos hp0
  have ub : b<f+t := (Nat.pow_lt_pow_iff_right hp.1).mp (Nat.lt_of_le_of_lt bl (gp ▸ ng))
  have tb : t≤b := by
    apply Nat.le_of_not_gt;intro x
    have z:=Nat.pow_le_pow_right hp0 (by omega : b+1≤t)
    omega
  let k:=p^(b-t)
  have kp : 0<k := Nat.pow_pos hp0
  have uk : u=k*T := by change p^b=p^(b-t)*p^t;rw [←Nat.pow_add,show b-t+t=b by omega]
  have ke : k≤p^(f-1) := Nat.pow_le_pow_right hp0 (by omega)
  let U:=N-u
  have un : U=0 := by
    by_cases z : U=0
    · exact z
    · let y:=U+G*(k-1)
      have greater : 0<y := by dsimp [y];omega
      have ug : U<G := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ng
      have uN : u≤N:=bl
      have sumN : a+N=G := by dsimp [N];omega
      have ay : a+y=e*u := by
        have ue : e*u+u=q*u := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
        have gu : q*u=G*k := by rw [uk];dsimp [G];ac_rfl
        have pG := Nat.le_mul_of_pos_right G kp
        dsimp [y,U];rw [Nat.mul_sub,Nat.mul_one];omega
      have ey : e∣y := by
        have en : e∣a+y := ay ▸ Nat.dvd_mul_right e u
        have sub := Nat.dvd_sub en even
        rwa [show a+y-a=y by omega] at sub
      have good : admissible p q a [y] := by
        refine ⟨⟨greater,ey⟩,?_,trivial⟩
        intro i
        change digit p (a-1) i+digit p (U+G*(k-1)) i<p
        rw [gp,digit_block hp.1 (f+t) U _ i (gp ▸ ug)]
        by_cases lo : i<f+t
        · rw [if_pos lo]
          have cp:=remove_high hp.1 bl bu i
          have nfix : N=p^(f+t)-1-(a-1) := by rw [←gp];dsimp [N];omega
          change digit p U i≤digit p N i at cp
          rw [nfix,complement_digit hp.1 (f+t) (by rw [←gp];omega) i lo] at cp
          have bd : digit p (a-1) i<p := Nat.mod_lt _ hp0
          omega
        · rw [if_neg lo]
          have pw : G≤p^i := gp ▸ Nat.pow_le_pow_right hp0 (by omega)
          rw [show digit p (a-1) i=0 by simp [digit,Nat.div_eq_of_lt (by omega : a-1<p^i)],Nat.zero_add]
          exact Nat.mod_lt _ hp0
      have hv : 1<A.elems.length := by omega
      have valid : admissible p A.elems.length a [y] := by rw [size];exact good
      have low:=degree_one_le A one dom hp size hv ha valid
      rw [ay] at low
      have bound:=Nat.lt_of_lt_of_le critical (Nat.mul_le_mul_left _ low)
      change e*(e*C)<q*(e*u) at bound
      rw [Nat.mul_left_comm q e] at bound
      have bb:=Nat.lt_of_mul_lt_mul_left bound
      have leq : q*k≤e*m := by
        have ksmall : k<q := Nat.lt_of_le_of_lt ke (Nat.lt_trans big top)
        have k1 : q*k=e*k+k := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
        have up1 : e*(k+1)≤e*m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at up1
        dsimp only [e] at k1 up1 ⊢
        omega
      have qU : q*u≤e*(m*T) := by rw [uk,←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ leq
      have em : e*(m*T)≤e*C := Nat.mul_le_mul_left _ (by change m*p^t≤C;omega)
      omega
  have nu : G=a+u := by dsimp [U,N] at un;change p^b≤G-a at bl;dsimp [u];omega
  have same : b%f=(f+t)%f := by
    have eGa : G%e=u%e := by
      rw [nu,Nat.add_mod,Nat.mod_eq_zero_of_dvd even,Nat.zero_add,Nat.mod_mod]
    change _=(p^b)%e at eGa
    rw [gp,power_residue hp.1 hq,power_residue hp.1 hq] at eGa
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right hp.1).mp (Nat.le_of_eq eGa.symm))
      ((Nat.pow_le_pow_iff_right hp.1).mp (Nat.le_of_eq eGa))
  rw [Nat.add_mod_left] at same
  have bt : b=t := by
    have hb:=Nat.mod_add_div b f;have ht:=Nat.mod_add_div t f
    rw [same] at hb
    by_cases dd:b/f=t/f
    · rw [dd] at hb;omega
    · have lu : t/f≤b/f := by
        apply (Nat.le_div_iff_mul_le hf).mpr
        exact Nat.le_trans (Nat.div_mul_le_self t f) tb
      have lt:=Nat.mul_le_mul_left f (by omega : t/f+1≤b/f)
      rw [Nat.mul_succ] at lt;omega
  have ae : a=e*T := by
    have gEq : e*T+T=G := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
    change G=a+p^b at nu;rw [bt] at nu;omega
  have me : m=e := by
    apply Nat.le_antisymm (by dsimp [e,q];omega)
    exact Nat.le_of_mul_le_mul_right (by rw [←ae];exact Nat.le_trans (Nat.le_add_right a V) cap : e*T≤m*T) tp
  have dz : D=0 := by
    by_cases z:D=0
    · exact z
    · have ss:=strict (by omega : 0<D)
      change a+V<m*T at ss
      rw [me,←ae] at ss;omega
  refine ⟨ae,by simpa only [me,dz,Nat.add_zero] using cform,?_⟩
  change a+V≤m*T at cap;rw [me,←ae] at cap;omega


/-- For a double (a,(q−1)C), the terminal and critical inequalities force
either the exceptional diagonal with V=0, or the q-power head with a
small terminal perturbation. All bounds refer to actual power sums. -/
theorem double_shape (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K)
    {p f a C V : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 2<p^f)
    (pa : 0<a) (even : p^f-1∣a)
    (chart : a+V+(p^f-1)*C≤terminalOrder p (p^f) C)
    (crit : (p^f-1)*((p^f-1)*C+1)≤p^f*degreeOrder A one dom a 1) :
    (∃b, a=(p^f-1)*p^b ∧ C=(p^f-1)*p^b ∧ V=0) ∨
    ∃j b k D, 0<k ∧ j=b+f*k ∧ a=p^j-p^b ∧ C=p^j+D ∧
       V+(p^f-1)*D≤p^b ∧ terminalOrder p (p^f) C=p^f*p^j := by
  let q:=p^f
  let e:=q-1
  have pp : 0<p:=Nat.lt_trans (by decide) hp.1
  have hf : 0<f := by by_cases z:f=0 <;> first | (subst f;contradiction) | omega
  have qp : 0<q:=Nat.pow_pos pp
  have ep : 0<e := by dsimp [e,q];omega
  have ea : e≤a:=Nat.le_of_dvd pa even
  have bound : terminalOrder p q C≤q*C := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have ec : e*C+C=q*C := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
  change a+V+e*C≤terminalOrder p q C at chart
  have CC : e≤C := by omega
  obtain ⟨j,lc,uc⟩:=highest_unit hp.1 (by omega : 0<C)
  let Q:=p^j
  have fl : f≤j+1 := by
    by_cases inv : j+1<f
    · have := Nat.pow_lt_pow_of_lt hp.1 inv
      dsimp [e,q] at CC;omega
    · omega
  let t:=j+1-f
  let T:=p^t
  have tp : 0<T := Nat.pow_pos pp
  let m:=C/T
  let D:=C%T
  have rem : D<T:=Nat.mod_lt _ tp
  have cf : C=m*T+D := by rw [Nat.mul_comm m T,Nat.add_comm];exact (Nat.mod_add_div ..).symm
  have qT : q*T=p^(j+1) := by rw [←Nat.pow_add,show f+t=j+1 by dsimp [t];omega]
  have qt : p^(f-1)*T=Q := by rw [←Nat.pow_add,show f-1+t=j by dsimp [t];omega]
  have top : m<q := (Nat.div_lt_iff_lt_mul tp).mpr (qT ▸ uc)
  have low : p^(f-1)≤m := (Nat.le_div_iff_mul_le tp).mpr (qt ▸ lc)
  have crit' : e*(e*C)<q*degreeOrder A one dom a 1 := by
    change e*(e*C+1)≤q*degreeOrder A one dom a 1 at crit
    rw [Nat.mul_succ] at crit;omega
  by_cases large : p^(f-1)<m
  · left
    exact ⟨t,large_block_diagonal A one dom hp size hq hf pa even large top rem cf chart crit'⟩
  right
  have me : m=p^(f-1) := by omega
  have qC : C=Q+D := by rwa [me,qt] at cf
  obtain ⟨first,_⟩:=first_chart_block hp.1 hf low rem cf chart
  rw [me,qt] at first
  have key : e*Q*(q^(0+1)-1)<q^(0+1)*degreeOrder A one dom a (0+1) := by
    simp only [Nat.zero_add,Nat.pow_one]
    change e*Q*e<_
    rw [Nat.mul_comm (e*Q)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lc)) crit'
  obtain ⟨_,b,k,kp,ex,av⟩:=round_packets A one dom hp size hq pa (show a≤p^j by change a≤Q;omega) even
    (by change Q=p^j*q^(0+0);simp [Q]) key
  let h:=p^b
  have ratio : Q=q^k*h := by change p^j=(p^f)^k*p^b;rw [ex,Nat.pow_add,Nat.pow_mul];ac_rfl
  have hsmall : h<Q := by
    rw [ratio]
    have gt:=Nat.pow_lt_pow_of_lt (by dsimp [q];omega : 1<q) kp
    simp only [Nat.pow_zero] at gt
    simpa using Nat.mul_lt_mul_of_pos_right gt (Nat.pow_pos pp : 0<h)
  have ord:=canonical_order one dom A hp size (by omega) (B:=Q) (g:=h) ⟨b,rfl⟩
    ⟨k,by rw [size];exact ratio⟩ hsmall 1
  rw [←av,Nat.pow_one,size,show p^f*Q-Q=e*Q by
    have := congrArg (fun n=>n*Q) (show (e+1)=q by dsimp [e];omega)
    change (e+1)*Q=q*Q at this;rw [Nat.succ_mul] at this;change q*Q-Q=e*Q;omega] at ord
  change e*(e*C+1)≤q*degreeOrder A one dom a 1 at crit
  rw [ord,Nat.mul_left_comm q e] at crit
  have denom : e*C+1≤q*Q := Nat.le_of_mul_le_mul_left crit ep
  have qQ : e*Q+Q=q*Q := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
  have dBound : e*D+1≤Q := by rw [qC,Nat.mul_add] at denom;omega
  have cutoff : D≤C/q := (Nat.le_div_iff_mul_le qp).mpr (by
    have qD : e*D+D=q*D := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
    rw [Nat.mul_comm];omega)
  have cap : C/q<Q := (Nat.div_lt_iff_lt_mul qp).mpr (by
    rw [Nat.mul_comm Q]
    have powle : p≤q := by change p≤p^f;simpa only [Nat.pow_one] using Nat.pow_le_pow_right pp (show 1≤f by omega)
    have qq := Nat.mul_le_mul_right Q powle
    rw [Nat.pow_succ'] at uc;exact Nat.lt_of_lt_of_le uc qq)
  have term : terminalOrder p q C=q*Q := qC ▸ terminalOrder_perturbation hp.1 j (qC ▸ cutoff) (qC ▸ cap)
  refine ⟨j,b,k,D,kp,ex,av,qC,?_,term⟩
  rw [term,qC,Nat.mul_add,←qQ] at chart
  change V+e*D≤h
  change a=Q-h at av;omega


/-- The actual first and critical chart inequalities, and divisibility of
each head, for a word ending in (q−1)C and all proper nonsingleton suffixes. -/
def Endpoints (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (p q C : Nat) :
    Nat → List Nat → Prop
  | _,[]=>True
  | V,a::U=>0<a ∧ q-1∣a ∧ (a::U).sum+V+(q-1)*C≤terminalOrder p q C ∧
    (q^(U.length+1)-1)*((q-1)*C+1)≤q^(U.length+1)*degreeOrder A one dom a (U.length+1) ∧
    Endpoints A one dom p q C 0 U

/-- If W is the part before the terminal entry (q−1)C, the two possible
shapes of (W,(q−1)C). The final chart order is recorded for induction. -/
inductive TerminalShape (p f : Nat) : Nat → Nat → List Nat → Prop where
  | diagonal (b : Nat) : TerminalShape p f 0 ((p^f-1)*p^b) [(p^f-1)*p^b]
  | perturbed (j b k r D V : Nat) (kp : 0<k) (exp : j=b+f*k)
      (bound : V+(p^f-1)*D≤p^b)
      (chart : terminalOrder p (p^f) ((p^f)^r*p^j+D)=p^f*((p^f)^r*p^j)) :
      TerminalShape p f V ((p^f)^r*p^j+D) (word (p^f) (p^j) (p^b) r)

private theorem word_sum_add {q B h : Nat} (hq : 0<q) (le : h≤B) (r : Nat) :
    (word q B h r).sum+h=q^r*B := by
  have tail (n s : Nat) : (suffix q s n).sum+s=q^n*s := by
    induction n generalizing s with
    | zero=>simp [suffix]
    | succ n ih=>
      change (q*s-s+(suffix q (q*s) n).sum)+s=_
      have e:=ih (q*s)
      have:=Nat.le_mul_of_pos_left s hq
      rw [Nat.pow_succ,Nat.mul_assoc];omega
  change (B-h+(suffix q B r).sum)+h=_
  have := tail r B;omega

/-- All-depth larger-field terminal shape theorem from the actual chart
inequalities. The induction uses exact carry-free packet costs rather
than a family-shape assumption for the tail. -/
theorem terminal_shape (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) {p f C : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 2<p^f)
    (W : List Nat) (ne : W≠[]) (V : Nat) (ends : Endpoints A one dom p (p^f) C V W) :
    TerminalShape p f V C W := by
  let q:=p^f
  let e:=q-1
  have qp : 0<q := by dsimp [q];omega
  have ep : 0<e := by dsimp [e];omega
  have pp : 0<p:=Nat.lt_trans (by decide) hp.1
  induction W generalizing V with
  | nil=>contradiction
  | cons a U ih =>
    obtain ⟨ha,ea,first,critical,more⟩:=ends
    cases U with
    | nil =>
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at first
      simp only [List.length_nil,Nat.zero_add,Nat.pow_one] at critical
      rcases double_shape A one dom hp size hq ha ea first critical with ⟨b,av,cc,vz⟩|⟨j,b,k,D,kp,ex,av,cc,bb,ch⟩
      · subst a;subst C;subst V;exact TerminalShape.diagonal b
      · subst a;subst C
        simpa only [Nat.pow_zero,Nat.one_mul,word,suffix] using TerminalShape.perturbed j b k 0 D V kp ex bb
          (by simpa only [Nat.pow_zero,Nat.one_mul] using ch)
    | cons x xs =>
      have shape:=ih (by simp) 0 more
      generalize wx : x::xs=U at shape first critical ⊢
      cases shape with
      | diagonal b =>
        change (a+(e*p^b+0))+V+e*(e*p^b)≤terminalOrder p q (e*p^b) at first
        rw [terminalOrder_small_block hp.1 qp b (show e<q by dsimp [e];omega)] at first
        have zz : e*(e*p^b)+(e*p^b)=q*(e*p^b) := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
        omega
      | perturbed j b k r D _ kp ex tailBound ch =>
        let B:=p^j
        let h:=p^b
        let Q:=q^r*B
        let U:=word q B h r
        have ratio : B=q^k*h := by dsimp [B,q,h];rw [ex,Nat.pow_add,Nat.pow_mul];ac_rfl
        have hle : h≤B := ratio ▸ Nat.le_mul_of_pos_left _ (Nat.pow_pos qp)
        have su : U.sum+h=Q := word_sum_add qp hle r
        have QS : e*Q+Q=q*Q := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e];omega]
        change (a+U.sum)+V+e*(Q+D)≤terminalOrder p q (Q+D) at first
        rw [ch,Nat.mul_add,←QS] at first
        have ah : a≤h := by omega
        have cb := critical
        simp only [word_length] at cb
        change (q^(r+1+1)-1)*(e*(Q+D)+1)≤q^(r+1+1)*degreeOrder A one dom a (r+1+1) at cb
        let R:=q^(r+1+1)-1
        have rp : 0<R := by
          have up:=Nat.pow_lt_pow_of_lt (by dsimp [q];omega : 1<q) (show 0<r+1+1 by omega)
          dsimp [R];simp only [Nat.pow_zero] at up;omega
        have cc : e*Q*R<q^(r+1+1)*degreeOrder A one dom a (r+1+1) := by
          rw [Nat.mul_comm (e*Q)]
          apply Nat.lt_of_lt_of_le _ cb
          apply Nat.mul_lt_mul_of_pos_left _ rp
          rw [Nat.mul_add];omega
        have Qr : Q=h*q^((r+1)+(k-1)) := by
          dsimp [Q];rw [ratio,show (r+1)+(k-1)=r+k by omega,Nat.pow_add];ac_rfl
        obtain ⟨small,u,v,vp,ef,av⟩:=round_packets A one dom hp size hq ha ah ea Qr cc
        have ke : k=1 := by omega
        have Bq : B=q*h := by simpa only [ke,Nat.pow_one] using ratio
        have Qnew : q^(r+1)*h=Q := by rw [Nat.pow_succ,Nat.mul_assoc,←Bq]
        have cmp : (a+U.sum)+V+e*Q+e*D≤e*Q+Q := by omega
        have bnd : V+e*D≤p^u := by change a=h-p^u at av;omega
        have we : a::U=word q h (p^u) (r+1) := by
          change a::(B-h)::suffix q B r=(h-p^u)::(q*h-h)::suffix q (q*h) r
          rw [←Bq,av]
        change TerminalShape p f V (Q+D) (a::U)
        rw [we,←Qnew]
        exact TerminalShape.perturbed b u v (r+1) D V vp ef bnd
          (by change terminalOrder p q (q^(r+1)*h+D)=q*(q^(r+1)*h);rwa [Qnew])

end MZV.ThakurVisibility
