import CarlitzAnalyticProductCharts

/-! Inclusive weak Carlitz cutoffs for the prefix in a residual relation.
The order in the original word is increasing; reversing it puts the largest
summation variable at the head of the recursion. -/
namespace MZV.Carlitz.Analytic.Weak
open Thakur CutoffRing Kernel FiniteFieldAverage FieldMoments Geometric Jets Multiplicity ProductCharts

variable {K : Type u} [CutoffRing K]
local instance : Std.Associative (fun a b : Series K=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K=>a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Series K=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Series K=>a+b) := ⟨add_comm⟩

def descending (q N : Nat) : List Nat→Series K
  | []=>1
  | a::E=>degreeSum (fun n=>degreeFactor q n a*descending q n E) (N+1)

def inclusive (q N : Nat) (P : List Nat) : Series K := descending q N P.reverse

def Limit (S : Nat→Series K) (value : Series K) :=
  ∀ j, ∃ L, ∀ N, L≤N → ∀i, i≤j → (S N).coeff i=value.coeff i

def PrefixPeriods (K : Type u) [CutoffRing K] (q : Nat) (P : List Nat) :=
  ∀ U V : List Nat, P=U++V → U≠[] → ∃ x : Series K,
    Limit (fun N=>inclusive q N U) x ∧ PeriodLine q U.sum x

def MixedPeriod (K : Type u) [CutoffRing K] (q : Nat) (P : List Nat) (a : Nat) (E : List Nat) :=
  ∃ x : Series K, Limit (fun N=>degreeSum (fun n=>inclusive q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) N) x ∧
      PeriodLine q (P.sum+a+E.sum) x

private theorem inclusive_snoc (q N a : Nat) (P : List Nat) :
    inclusive (K:=K) q N (P++[a])=degreeSum (fun n=>degreeFactor q n a*inclusive q n P) (N+1) := by
  simp only [inclusive,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  rfl

private theorem cutoff_zero (q : Nat) (W : List Nat) : descending (K:=K) q 0 W=1 := by
  induction W with
  | nil => rfl
  | cons a W ih => change 0+degreeFactor q 0 a*descending q 0 W=1; rw [zero_add,ih,degreeFactor,invEll,pow_one,mul_one]

private theorem factor_constant {q n a : Nat} (hq : 0<q) (hn : 0<n) (ha : 0<a) (hOne : (1:K)≠0)
    (hd : ∀x y : K,x≠0→y≠0→x*y≠0) : (degreeFactor (K:=K) q n a).coeff 0=0 := by
  apply (degreeFactor_order hOne hd q n a).1
  apply Nat.mul_pos _ ha
  exact Nat.lt_of_lt_of_le hn (degree_le_ellDegree hq n)

omit [CutoffRing K] in
private theorem limit_const {S : Nat→Series K} {x : Series K} (lim : Limit S x) {c : K}
    (e : ∀n,0<n → (S n).coeff 0=c) : x.coeff 0=c := by
  obtain ⟨L,h⟩:=lim 0
  exact (h (L+1) (by omega) 0 (by omega)).symm.trans (e _ (by omega))

theorem inclusive_constant {q : Nat} (hq : 0<q) (hOne : (1:K)≠0)
    (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (W : List Nat) (pw : ∀a∈W,0<a) (N : Nat) :
    (inclusive (K:=K) q N W).coeff 0=1 := by
  have h (P : List Nat) (pp : ∀a∈P,0<a) : (descending (K:=K) q N P).coeff 0=1 := by
    cases P with
    | nil => rfl
    | cons a E =>
      induction N with
      | zero => rw [cutoff_zero];rfl
      | succ N ih =>
        change (descending q N (a::E)).coeff 0+(degreeFactor q (N+1) a*descending (K:=K) q (N+1) E).coeff 0=1
        rw [ih,mul_constant,factor_constant hq (by omega) (pp a (List.mem_cons_self ..)) hOne hd,zero_mul,add_zero]
  exact h W.reverse (fun a m=>pw a (List.mem_reverse.mp m))

private theorem ds_mul (C : Series K) (F : Nat→Series K) (N : Nat) :
    degreeSum (fun n=>C*F n) N=C*degreeSum F N := (mul_dsum ..).symm

private theorem sum_append (W V : List Nat) : (W++V).sum=W.sum+V.sum := by
  induction W with
  | nil => simp
  | cons a W ih => simp [ih,Nat.add_assoc]

/-- Convert a period-line identity into the normalized polynomial D,P data
used in the critical analytic lifting theorem, including a zero limit. -/
theorem period_data {q w b k : Nat} (hq : 1<q) (wt : w=(q-1)*k)
    (F : Rows K) (U : Series K) (uB : ∃m,Bounded U m) (U0 : U.coeff 0=1)
    (S : Nat→Series K) (x : Series K) (lim : Limit S x) (line : PeriodLine q w x)
    (sums : ∀N,degreeSum (fun n=>term q w b n F) N=U*S N) :
    ∃D P : Series K, (∃m,Bounded D m) ∧ (∃m,Bounded P m) ∧ D.coeff 0=1 ∧
      P.coeff 0=x.coeff 0 ∧ PeriodRelation q w b k F D P := by
  subst w
  rcases line with zz|⟨_,D,P,r,s,bD,bP,D0,de⟩
  · subst x
    refine ⟨1,0,⟨0,bounded_X 0⟩,⟨0,fun _ _=>rfl⟩,rfl,rfl,?_⟩
    intro j; obtain ⟨L,hL⟩:=lim j
    refine ⟨L,fun N hn=>?_⟩
    rw [one_mulS,sums,coefficient_mul_agree U _ (0:Series K) j (hL N hn),mul_zero,mul_zero]
  · rw [Nat.mul_div_cancel_left _ (by omega)] at de
    let B : Series K:=1-X (q-1)
    have bz:=bin_bounds (K:=K) (show 0<q-1 by omega)
    have c0 : (li (K:=K) q [q-1]).coeff 0=1 := by
      change ((0:Series K)+degreeFactor q 0 (q-1)*1).coeff 0=1
      rw [zero_add,mul_one,degreeFactor,invEll,pow_one];rfl
    have p0 {z : Series K} (z0 : z.coeff 0=1) (t : Nat) : (seriesPow z t).coeff 0=1 := by
      induction t with
      | zero=>rfl
      | succ t ih=>rw [seriesPow,mul_constant,z0,ih,mul_one]
    have cP:=congrArg (fun f : Series K=>f.coeff 0) de
    dsimp only at cP; rw [mul_constant,D0,FiniteFieldAverage.one_mul,mul_constant,p0 c0,mul_one] at cP
    obtain ⟨m,um⟩:=uB
    refine ⟨D*seriesPow B k,U*P,⟨_,bounded_mul bD (bounded_pow bz.1 k)⟩,⟨_,bounded_mul um bP⟩,?_,?_,?_⟩
    · rw [mul_constant,D0,p0 bz.2,mul_one]
    · rw [mul_constant,U0,FiniteFieldAverage.one_mul,cP]
    · intro j; obtain ⟨L,hL⟩:=lim j
      refine ⟨L,fun N hn=>?_⟩
      rw [sums,←mul_assoc,coefficient_mul_agree _ _ x j (hL N hn)]
      apply congrArg (fun s : Series K=>s.coeff j)
      change ((D*seriesPow B k)*U)*x=seriesPow (B*li q [q-1]) k*(U*P)
      rw [pow_product]
      calc
        _ = (D*x)*(U*seriesPow B k) := by ac_rfl
        _ = _ := by rw [de]; ac_rfl

structure Numerator (K : Type u) [CutoffRing K] (q : Nat) (P : List Nat) where
  degree : Nat
  balance : (q-1)*degree=q*P.sum
  rows : Rows K
  bounded : ∃m,∀i,Bounded (rows i) m
  support : ∀i,degree<i → rows i=0
  denominator : Series K
  polynomial : ∃m,Bounded denominator m
  unit : denominator.coeff 0=1
  values : ∀n,term q P.sum degree n rows=denominator*inclusive q n P
  initial : ev rows degree=seriesPow (1+X 1) degree

private def empty (q : Nat) : Numerator K q [] where
  degree:=0
  balance:=by simp
  rows:=(emptyNumerator (K:=K) q).rows
  bounded:=(emptyNumerator (K:=K) q).bounded
  support:=(emptyNumerator (K:=K) q).support
  denominator:=1
  polynomial:=⟨0,bounded_X 0⟩
  unit:=rfl
  values:=(emptyNumerator (K:=K) q).values
  initial:=chart_empty q

private theorem numerator_step {p q f a : Nat} {P : List Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a) (pw : ∀s∈P++[a],0<s)
    (G : Numerator K q P) (x : Series K) (lim : Limit (fun N=>inclusive q N (P++[a])) x)
    (line : PeriodLine q (P++[a]).sum x) : Nonempty (Numerator K q (P++[a])) := by
  have x0 : x.coeff 0=1 := limit_const lim (fun n _=>inclusive_constant (by omega) hOne hd _ pw n)
  have nz : x≠0 := fun e=>hOne (x0.symm.trans (congrArg (fun s : Series K=>s.coeff 0) e))
  obtain ⟨k,wt⟩ := (line.resolve_left nz).1
  let w := (P++[a]).sum
  have wA : w=a+P.sum := by dsimp [w]; rw [sum_append]; simp [Nat.add_comm]
  have ew : w=(q-1)*k := wt
  have hw : 0<w := by omega
  have hk : 0<k := by by_cases e : k=0 <;> first | (subst k; simp at ew; omega) | omega
  have bb : (q-1)*(q*k)=q*w := by rw [ew]; ac_rfl
  have small : G.degree<q*k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    rw [G.balance,bb]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  let S := fun N => degreeSum (fun d=>degreeFactor q d a*inclusive (K:=K) q d P) N
  have sum (N : Nat) : degreeSum (fun d=>term q w G.degree d G.rows) N=G.denominator*S N := by
    have step (n : Nat) : term q w G.degree n G.rows=G.denominator*(degreeFactor q n a*inclusive q n P) := by
      rw [wA,term_weight_add hq (Nat.le_of_eq G.balance),G.values]; ac_rfl
    simp only [step,ds_mul]; rfl
  have limS : Limit S x := by
    intro j; obtain ⟨L,hL⟩:=lim j
    refine ⟨L+1,fun N hN i hi=>?_⟩
    cases N with
    | zero=>omega
    | succ n=>exact (congrArg (fun z : Series K=>z.coeff i) (inclusive_snoc q n a P).symm).trans (hL n (by omega) i hi)
  obtain ⟨D,Q,⟨d,bD⟩,⟨t,bQ⟩,D0,Q0,per⟩:=period_data hq ew G.rows G.denominator G.polynomial G.unit S x limS line sum
  obtain ⟨m,bm⟩:=G.bounded
  rw [ew] at per
  obtain ⟨F,⟨m',fm⟩,fs,fp,fc⟩:=cutoff_numerator hq eq fr hk hOne hd G.rows D Q bm G.support bD bQ small per
  let H : Rows K := fun i=>D*G.rows i+F i
  obtain ⟨b,bu⟩:=G.polynomial
  refine ⟨{
    degree:=q*k, balance:=bb,rows:=H,
    bounded:=⟨max (d+m) m',fun i=>bounded_add (fun n hn=>bounded_mul bD (bm i) n (by omega)) (fun n hn=>fm i n (by omega))⟩,
    support:=fun i hi=>by change D*G.rows i+F i=0; rw [G.support i (by omega),fs i hi,mul_zero,add_zero],
    denominator:=D*G.denominator,polynomial:=⟨_,bounded_mul bD bu⟩,unit:=by rw [mul_constant,D0,G.unit,mul_one],
    values:=?_,initial:=?_ }⟩
  · intro n
    change term q w (q*k) n (fun i=>D*G.rows i+F i)=_
    rw [term_add,term_mul,term_extend G.rows (Nat.le_of_lt small) (fun i hi _=>G.support i hi)]
    rw [←ew] at fp
    rw [fp]
    have s := sum (n+1)
    rw [degreeSum] at s
    rw [show (D*G.denominator)*inclusive q n (P++[a])=D*(G.denominator*S (n+1)) by rw [inclusive_snoc q n a P,mul_assoc],
        ←s,mul_add,add_comm]
  · change ev (fun i=>D*G.rows i+F i) (q*k)=_
    rw [ev_add,fc,Q0,x0,show monomial 0 (1:K)=(1:Series K) from rfl,mul_one]

/-- A polynomial numerator for every finite inclusive weak cutoff, with
the first normalized chart equal to the leading monomial of full degree. -/
theorem inclusive_numerator {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀x y : K,x≠0→y≠0→x*y≠0)
    (P : List Nat) (pos : ∀a∈P,0<a) (periods : PrefixPeriods K q P) : Nonempty (Numerator K q P) := by
  have rec (R : List Nat) : ∀ (W : List Nat), W=R.reverse →
      (∀a∈W,0<a) → PrefixPeriods K q W → Nonempty (Numerator K q W) := by
    induction R with
    | nil => rintro _ rfl _ _; exact ⟨empty q⟩
    | cons a R ih =>
      rintro _ rfl positive per
      rw [List.reverse_cons] at per positive ⊢
      have pref : PrefixPeriods K q R.reverse := by
        intro U V e ne
        exact per U (V++[a]) (by rw [e,List.append_assoc]) ne
      obtain ⟨G⟩:=ih R.reverse rfl (fun z hz=>positive z (List.mem_append_left _ hz)) pref
      obtain ⟨x,lim,line⟩:=per (R.reverse++[a]) [] (by simp) (by simp)
      exact numerator_step hq eq fr hOne hd (positive a (List.mem_append_right _ (List.mem_cons_self ..))) positive G x lim line
  exact rec P.reverse P (by simp) pos periods

private abbrev B (F : Series K) : Bi K := monomial 0 F
private abbrev Z (K : Type u) [CutoffRing K] : Series K := 1+X 1
local instance : Std.Associative (fun a b : Bi K=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Bi K=>a*b) := ⟨mul_comm⟩

theorem slice_base (q w b : Nat) (F : Rows K) : Leading.slice 0 (normalize q w 0 F b)=ev F b := by
  induction b with
  | zero =>
    change Leading.slice 0 (B (X ((q*w)*0)*F 0))=monomial 0 ((F 0).coeff 0)
    rw [Nat.mul_zero,show X (K:=K) 0=1 from rfl,one_mulS,slice0_B]
  | succ b ih =>
    rw [normalize,show count q 0=0 from rfl,Nat.mul_zero,show X (K:=K) 0=1 from rfl,one_mulS]
    change Leading.slice 0 (B (F (b+1))*seriesPow (Z (Series K)) (b+1))+
      Leading.slice 0 (normalize q w 0 F b)=_
    rw [Leading.slice_mono,ih,ev,mul_comm];rfl

private theorem ev_above (F : Rows K) (b n : Nat) (lt : b<n) : (ev F b).coeff n=0 := by
  induction b with
  | zero => exact if_neg (by omega)
  | succ b ih =>
    change (seriesPow (Z K) (b+1)*monomial 0 ((F (b+1)).coeff 0)).coeff n+(ev F b).coeff n=0
    rw [mul_comm,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,
      show (seriesPow (Z K) (b+1)).coeff n=0 from (PacketCoefficients.pos_top (b+1)).2 n lt,
      mul_zero,ih (by omega),add_zero]

private theorem ev_top (F : Rows K) (b : Nat) : (ev F b).coeff b=(F b).coeff 0 := by
  cases b with
  | zero=>rfl
  | succ b =>
    change (seriesPow (Z K) (b+1)*monomial 0 ((F (b+1)).coeff 0)).coeff (b+1)+(ev F b).coeff (b+1)=_
    rw [mul_comm,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,
      show (seriesPow (Z K) (b+1)).coeff (b+1)=1 from (PacketCoefficients.pos_top (b+1)).1,
      mul_one,ev_above _ _ _ (by omega),add_zero]

theorem weak_initial {q : Nat} {P : List Nat} (hq : 1<q) (G : Numerator K q P) (j : Nat) :
    Leading.slice 0 (normalize q P.sum j G.rows G.degree)=seriesPow (Z K) G.degree := by
  cases j with
  | zero => rw [slice_base]; exact G.initial
  | succ j =>
    have cp : 0<count q (j+1) := by rw [count]; omega
    let b:=G.degree
    have top : (G.rows b).coeff 0=1 :=
      (ev_top G.rows b).symm.trans ((congrArg (fun f : Series K=>f.coeff b) G.initial).trans (PacketCoefficients.pos_top b).1)
    have iszero (s : Nat) (hs : s<b) :
        (X ((q*P.sum-(q-1)*s)*count q (j+1))*G.rows s).coeff 0=0 := by
      have h:=Nat.mul_lt_mul_of_pos_left hs (show 0<q-1 by omega)
      change (q-1)*s<(q-1)*G.degree at h
      rw [G.balance] at h
      rw [Xcoeff,if_neg (by have:=Nat.mul_pos (show 0<q*P.sum-(q-1)*s by omega) cp; omega)]
    have low (s : Nat) (hs : s<b) : Leading.slice 0 (normalize q P.sum (j+1) G.rows s)=0 := by
      induction s with
      | zero =>
        rw [normalize,slice0_B,show q*P.sum=q*P.sum-(q-1)*0 by simp,iszero 0 hs]
        exact CarlitzSubspace.constants.zero
      | succ s ih =>
        rw [normalize]
        change Leading.slice 0 (B _*seriesPow (Z (Series K)) (s+1))+Leading.slice 0 (normalize q P.sum (j+1) G.rows s)=0
        rw [Leading.slice_mono,iszero _ hs]
        change monomial 0 (0:K)*seriesPow (Z K) (s+1)+_=0
        rw [show monomial 0 (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,ih (by omega),add_zero]
    change Leading.slice 0 (normalize q P.sum (j+1) G.rows b)=seriesPow (Z K) b
    have bd : (q-1)*b=q*P.sum := G.balance
    cases h : b with
    | zero =>
      rw [h] at bd top
      have qw : q*P.sum=0 := by simp_all
      rw [normalize,qw,Nat.zero_mul,show X (K:=K) 0=1 from rfl,one_mulS,slice0_B,top]; rfl
    | succ n =>
      rw [normalize,←bd,h,Nat.sub_self,Nat.zero_mul,show X (K:=K) 0=1 from rfl,one_mulS]
      change Leading.slice 0 (B (G.rows (n+1))*seriesPow (Z (Series K)) (n+1))+Leading.slice 0 (normalize q P.sum (j+1) G.rows n)=_
      rw [Leading.slice_mono,←h,top]
      change (1:Series K)*seriesPow (Z K) b+_= _
      rw [one_mulS,low n (by omega),add_zero]

private theorem mixed_constant {q a : Nat} (hq : 0<q) (ha : 0<a) (hOne : (1:K)≠0)
    (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (P E : List Nat) (x : Series K)
    (lim : Limit (fun N=>degreeSum (fun n=>inclusive q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) N) x) :
    x.coeff 0=if E=[] then 1 else 0 := by
  apply limit_const lim
  intro N npos
  cases N with
  | zero=>omega
  | succ N =>
    induction N with
    | zero =>
      change ((0:Series K)+inclusive q 0 P*(degreeFactor q 0 a*cutoff (degreeFactor q) 0 E)).coeff 0=_
      rw [zero_add,inclusive,cutoff_zero,one_mulS,degreeFactor,invEll,pow_one,one_mulS]
      cases E <;> rfl
    | succ N ih =>
      change (degreeSum (fun n=>inclusive (K:=K) q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) (N+1)).coeff 0+(inclusive (K:=K) q (N+1) P*(degreeFactor q (N+1) a*cutoff (degreeFactor q) (N+1) E)).coeff 0=_
      rw [mul_constant,mul_constant,factor_constant hq (by omega) ha hOne hd,zero_mul,mul_zero,add_zero]
      exact ih (by omega)

structure MixedGauge (K : Type u) [CutoffRing K] (q a : Nat) (P E : List Nat)
    (G : Numerator K q P) (H : StrictNumerator K q E) where
  k : Nat
  positive : 0<k
  weight : P.sum+a+E.sum=(q-1)*k
  small : G.degree+H.degree<q*k
  D : Series K
  Q : Series K
  denPoly : ∃m,Bounded D m
  numPoly : ∃m,Bounded Q m
  unit : D.coeff 0=1
  top : Q.coeff 0=if E=[] then 1 else 0
  relation : PeriodRelation q (P.sum+a+E.sum) (G.degree+H.degree) k
    (rowProduct G.rows H.rows G.degree H.degree) D Q

private theorem mixed_gauge {q a : Nat} {P E : List Nat} (hq : 1<q) (ha : 0<a) (hOne : (1:K)≠0)
    (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (G : Numerator K q P) (H : StrictNumerator K q E)
    (div : q-1∣P.sum+a+E.sum) (mix : MixedPeriod K q P a E) : Nonempty (MixedGauge K q a P E G H) := by
  obtain ⟨k,ew⟩:=div
  obtain ⟨x,lim,line⟩:=mix
  let w:=P.sum+a+E.sum
  let F:=rowProduct G.rows H.rows G.degree H.degree
  let U:=G.denominator*H.denominator
  let S:=fun N=>degreeSum (fun n=>inclusive (K:=K) q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) N
  have aW : (q-1)*H.degree≤q*(a+E.sum) := by
    rw [H.balance]; exact Nat.mul_le_mul_left _ (by omega)
  have step (n : Nat) : term q w (G.degree+H.degree) n F=U*(inclusive q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) := by
    dsimp only [w,F]
    rw [Nat.add_assoc,product_term_mul hq (Nat.le_of_eq G.balance) aW,
        term_weight_add hq (Nat.le_of_eq H.balance),G.values,H.values]
    dsimp only [U]; ac_rfl
  have sums (N : Nat) : degreeSum (fun n=>term q w (G.degree+H.degree) n F) N=U*S N := by
    simp only [step,ds_mul]; rfl
  have kp : 0<k := by
    by_cases z : k=0
    · simp [z] at ew; omega
    · omega
  have bcap : G.degree+H.degree<q*k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    rw [Nat.mul_add,G.balance,H.balance,show (q-1)*(q*k)=q*((q-1)*k) by ac_rfl,←ew,←Nat.mul_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨b,bG⟩:=G.polynomial
  obtain ⟨c,bH⟩:=H.polynomial
  obtain ⟨D,Q,bD,bQ,D0,Q0,per⟩:=period_data hq ew F U ⟨_,bounded_mul bG bH⟩
      (by change (_*_ :Series K).coeff 0=1;rw [mul_constant,G.unit,H.unit,mul_one]) S x lim line sums
  exact ⟨⟨k,kp,ew,bcap,D,Q,bD,bQ,D0,Q0.trans (mixed_constant (by omega) ha hOne hd P E x lim),per⟩⟩

private theorem row_bounded {q : Nat} {P E : List Nat} (G : Numerator K q P) (H : StrictNumerator K q E) :
    ∃m,∀i,Bounded (rowProduct G.rows H.rows G.degree H.degree i) m := by
  obtain ⟨b,bG⟩:=G.bounded; obtain ⟨c,bH⟩:=H.bounded
  exact rowProduct_bounded _ _ _ _ bG bH

private theorem mixed_base {q a : Nat} {P E : List Nat} (G : Numerator K q P) (H : StrictNumerator K q E) :
    ev (rowProduct G.rows H.rows G.degree H.degree) (G.degree+H.degree)=
       ev G.rows G.degree*ev H.rows H.degree := by
  have e := product_norm_mul (q:=q) (u:=P.sum) (w:=a+E.sum) (Nat.le_of_eq G.balance)
     (Nat.le_trans (Nat.le_of_eq H.balance) (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
     (Nat.le_refl _) G.rows H.rows 0
  have h:=congrArg (Leading.slice 0) e
  dsimp only at h; rw [slice0_mul,slice_base,slice_base,slice_base] at h
  exact h

private theorem mixed_first_chart {p q f a : Nat} {P E : List Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀x y : K,x≠0→y≠0→x*y≠0)
    (G : Numerator K q P) (H : StrictNumerator K q E) (A : MixedGauge K q a P E G H) :
    ∃V : Series K, seriesPow (Z K) (q*A.k)*monomial 0 (if E=[] then 1 else 0)-
      seriesPow (Z K) G.degree*chart H=X (P.sum+a+E.sum)*V := by
  let b:=G.degree+H.degree
  let F:=rowProduct G.rows H.rows G.degree H.degree
  obtain ⟨m,bF⟩:=row_bounded G H
  obtain ⟨d,bD⟩:=A.denPoly; obtain ⟨v,bQ⟩:=A.numPoly
  have rel:=A.relation
  rw [A.weight] at rel
  obtain ⟨V,hV⟩:=first_chart hq eq fr A.positive hOne hd F A.D A.Q bF (rowProduct_support G.rows H.rows G.degree H.degree)
    bD bQ A.small rel
  have ctr : monomial 0 (A.D.coeff 0)=(1:Series K) := by rw [A.unit];rfl
  rw [A.top,ev_scale] at hV
  change seriesPow (Z K) (q*A.k)*monomial 0 (if E=[] then 1 else 0)-monomial 0 (A.D.coeff 0)*ev F (q*A.k)=_ at hV
  rw [ctr,one_mulS,ev_extend _ (Nat.le_of_lt A.small) (rowProduct_support G.rows H.rows G.degree H.degree),mixed_base (a:=a),G.initial,←A.weight] at hV
  exact ⟨V,hV⟩

private theorem exact_scaled {p q f j t u : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f)
    (ch : PacketCoefficients.HasCharacteristic p K) (hd : ∀x y : K,x≠0→y≠0→x*y≠0)
    (tj : t=p^j*u) (nu : ¬p∣u) : ¬p^(j+1)∣(q-1)*t := by
  have dp : p∣q := by
    cases f with
    | zero=>simp_all
    | succ f=>rw [eq,Nat.pow_succ];exact Nat.dvd_mul_left ..
  have nd : ¬p∣q-1 := by
    intro h
    have d:=Nat.dvd_sub dp h
    rw [show q-(q-1)=1 by omega] at d
    have:=Nat.dvd_one.mp d;omega
  have prod : ¬p∣(q-1)*u := by
    rintro ⟨v,e⟩
    have h:=congrArg (PacketCoefficients.natScalar (K:=K)) e
    rw [Jets.nat_mul,Jets.nat_mul,ch.vanishes,zero_mul] at h
    exact hd _ _ (Jets.scalar_nz hp ch nd) (Jets.scalar_nz hp ch nu) h
  intro h
  rw [tj,Nat.pow_succ,show (q-1)*(p^j*u)=p^j*((q-1)*u) by ac_rfl] at h
  exact prod (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h)

/-- Full mixed singleton bound directly from actual weak-prefix periods
and the actual mixed period-line statement. -/
theorem singleton_bound (A : Alphabet K) {p f a : Nat} {P : List Nat}
    (hp : PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a)
    (pos : ∀s∈P,0<s) (periods : PrefixPeriods K A.elems.length P)
    (dv : A.elems.length-1∣P.sum) (da : A.elems.length-1∣a)
    (mix : MixedPeriod K A.elems.length P a []) :
    ∃j,A.elems.length-1∣a ∧ p^j∣a ∧ ¬p^(j+1)∣a ∧ P.sum+a≤A.elems.length*p^j := by
  let q:=A.elems.length
  have ch:=characteristic_of_prime_power A hOne hd hp eq
  have fr:=frobenius_of_characteristic hp.1 ch hd
  obtain ⟨G⟩:=inclusive_numerator hq eq fr hOne hd P pos periods
  obtain ⟨L⟩:=mixed_gauge hq ha hOne hd G (emptyNumerator q) (by simpa using Nat.dvd_add dv da) mix
  obtain ⟨V,hV⟩:=mixed_first_chart hq eq fr hOne hd G (emptyNumerator q) L
  rw [chart_empty,mul_one,if_pos rfl,show monomial 0 (1:K)=(1:Series K) from rfl,mul_one,List.sum_nil,Nat.add_zero] at hV
  obtain ⟨b,eb⟩:=dv
  obtain ⟨t,et⟩:=da
  have tp : 0<t := by by_cases e : t=0 <;> first | (subst t; simp_all) | omega
  obtain ⟨j,u,nu,tu⟩:=Leading.prime_part hp.1 tp
  refine ⟨j,⟨_,et⟩,⟨(q-1)*u,by rw [et,tu];dsimp [q];ac_rfl⟩,et ▸ exact_scaled hp.1 hq eq ch hd tu nu,?_⟩
  have epos : 0<q-1 := by dsimp [q];omega
  have eg : G.degree=q*b := by
    apply Nat.eq_of_mul_eq_mul_left epos
    rw [G.balance,eb]; dsimp [q];ac_rfl
  have weight:=L.weight
  change P.sum+a+0=(q-1)*L.k at weight
  have ek : L.k=b+t := by
    apply Nat.eq_of_mul_eq_mul_left epos
    rw [←weight,Nat.add_zero,eb,et,Nat.mul_add]
  have dd : q*L.k=G.degree+p^(f+j)*u := by
    rw [ek,Nat.mul_add,eg,tu,Nat.pow_add,←eq]; dsimp [q];ac_rfl
  change seriesPow (Z K) (q*L.k)-seriesPow (Z K) G.degree=_ at hV
  rw [dd,pow_sum] at hV
  have ident : seriesPow (Z K) G.degree*(seriesPow (Z K) (p^(f+j)*u)-1)=X (P.sum+a)*V := by
    rw [mul_sub,mul_one];exact hV
  have head : HasXOrder (seriesPow (Z K) G.degree) 0 :=
    ⟨by omega,fun h=>hOne ((PacketCoefficients.pos_zero G.degree).symm.trans h)⟩
  have order:=hasXOrder_mul hd head (binomial_multiplicity hp.1 ch hd nu (j:=f+j))
  rw [Nat.zero_add,ident] at order
  by_cases bound : P.sum+a≤p^(f+j)
  · rwa [Nat.pow_add,←eq] at bound
  · exfalso;apply order.2;rw [Xcoeff,if_neg bound]


private theorem first_mixed_bound (A : Alphabet K) {p f a i : Nat} {P U : List Nat} (hp : PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (hOne : (1:K)≠0)
    (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a) (G : Numerator K A.elems.length P)
    (pos : ∀s∈U,0<s) (allE : EulerianSuffixes K A.elems.length (U++[(A.elems.length-1)*p^i]))
    (dv : A.elems.length-1∣P.sum) (da : A.elems.length-1∣a)
    (mix : MixedPeriod K A.elems.length P a (U++[(A.elems.length-1)*p^i])) :
    P.sum+a+(U++[(A.elems.length-1)*p^i]).sum≤A.elems.length*p^i := by
  let q:=A.elems.length
  let E:=U++[(q-1)*p^i]
  have de : q-1∣E.sum := by cases U <;> exact allE.1.1
  have fr:=frobenius_of_characteristic hp.1 (characteristic_of_prime_power A hOne hd hp eq) hd
  obtain ⟨H,ch⟩:=strict_first_chart A hp hq eq hOne hd U pos allE
  obtain ⟨L⟩:=mixed_gauge hq ha hOne hd G H (Nat.dvd_add (Nat.dvd_add dv da) de) mix
  obtain ⟨V,v⟩:=mixed_first_chart hq eq fr hOne hd G H L
  have nE : E≠[] := by simp [E]
  rw [if_neg nE,show monomial 0 (0:K)=0 from CarlitzSubspace.constants.zero,mul_zero,sub_eq_add_neg,zero_add,ch] at v
  have pos0 : HasXOrder (seriesPow (Z K) G.degree) 0 :=
    ⟨by omega,fun z=>hOne ((PacketCoefficients.pos_zero G.degree).symm.trans z)⟩
  have order:=hasXOrder_mul hd pos0 (signed_order U.length (q*p^i) hOne)
  rw [Nat.zero_add] at order
  by_cases le : P.sum+a+E.sum≤q*p^i
  · exact le
  · exfalso
    have atM:=congrArg (fun S : Series K=>S.coeff (q*p^i)) v
    dsimp only at atM
    rw [Xcoeff,if_neg le] at atM
    apply order.2
    change -((seriesPow (Z K) G.degree*signed U.length (X (q*p^i))).coeff (q*p^i))=0 at atM
    simpa only [negneg,neg_zero] using congrArg Neg.neg atM

private theorem slice_top_mul (A F : Bi K) (v : Nat) (low : ∀n,n<v→Leading.slice n F=0) :
    (∀n,n<v→Leading.slice n (A*F)=0) ∧
    Leading.slice v (A*F)=Leading.slice 0 A*Leading.slice v F := by
  let J : Bi K:=⟨fun r=>⟨fun n=>(F.coeff r).coeff (v+n)⟩⟩
  have fact : F=B (X v)*J := by
    apply Series.ext;funext r;apply Series.ext;funext n
    change (F.coeff r).coeff n=((monomial 0 (X v)*J).coeff r).coeff n
    rw [monomial_mul_coeff,if_pos (Nat.zero_le r),Nat.sub_zero,Xcoeff]
    by_cases h:v≤n
    · rw [if_pos h];change _=(F.coeff r).coeff (v+(n-v))
      rw [show v+(n-v)=n by omega]
    · rw [if_neg h]
      exact congrArg (fun S : Series K=>S.coeff r) (low n (by omega))
  have eqn : A*F=B (X v)*(A*J) := by rw [fact];ac_rfl
  have j0 : Leading.slice 0 J=Leading.slice v F := by
    apply Series.ext;funext r;change (F.coeff r).coeff (v+0)=_;rfl
  constructor
  · intro n hn;rw [eqn,Leading.slice_x,if_neg (by omega : ¬v≤n)]
  · rw [eqn,Leading.slice_x,if_pos (Nat.le_refl _),Nat.sub_self,slice0_mul,j0]


private theorem mixed_geometric_bound (A : Alphabet K) {p f a i r : Nat} {P : List Nat}
    (hp : PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a)
    (G : Numerator K A.elems.length P) (dv : A.elems.length-1∣P.sum) (da : A.elems.length-1∣a)
    (mix : MixedPeriod K A.elems.length P a (word A.elems.length (p^i) (r+1)))
    (first : P.sum+a+(word A.elems.length (p^i) (r+1)).sum≤A.elems.length^(r+1)*p^i) :
    ∃j, p^j∣a ∧ P.sum+a+(word A.elems.length (p^i) (r+1)).sum≤A.elems.length^(r+2)*p^j := by
  let q:=A.elems.length
  let h:=p^i
  let d:=r+1
  let M:=q^d*h
  let E:=word q h d
  let w:=P.sum+a+E.sum
  have ep : 0<q-1 := by change 0<A.elems.length-1;omega
  have hpos : 0<h := Nat.pow_pos (by have:=hp.1;omega)
  have wp : 0<w := by change 0<P.sum+a+E.sum;omega
  have ch:=characteristic_of_prime_power A hOne hd hp eq
  have fr:=frobenius_of_characteristic hp.1 ch hd
  let H:=geometric_numerator (K:=K) hq eq fr i d
  have de := even_weight q h d
  obtain ⟨L⟩:=mixed_gauge hq ha hOne hd G H (Nat.dvd_add (Nat.dvd_add dv da) de) mix
  let F:=rowProduct G.rows H.rows G.degree H.degree
  have ew : w=(q-1)*L.k := L.weight
  have small : (q-1)*H.degree≤q*(a+E.sum) :=
    Nat.le_trans (Nat.le_of_eq H.balance) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have split (z : Nat) :
      normalize q w z (fun s=>L.D*F s) (q*L.k)=
      normalize q P.sum z G.rows G.degree*normalize q (a+E.sum) z (fun s=>L.D*H.rows s) H.degree := by
    rw [norm_scalar,norm_scalar]
    dsimp only [w,F]
    rw [Nat.add_assoc,product_norm_mul (Nat.le_of_eq G.balance) small (Nat.le_of_lt L.small)]
    ac_rfl
  have prereq (z : Nat) (hz : z<d) (n : Nat) (hn : q^z*n<(q-1)*L.k) :
      (normalize q ((q-1)*L.k) z (fun s=>L.D*F s) (q*L.k)).coeff n=0 := by
    have ex : q^z*(q^(d-z)*h)=M := by dsimp [M];rw [←Nat.mul_assoc,←Nat.pow_add,show z+(d-z)=d by omega]
    have fst : w≤M := first
    have nlt : n<q^(d-z)*h := Nat.lt_of_mul_lt_mul_left (show q^z*n<q^z*(q^(d-z)*h) by rw [ex];omega)
    obtain ⟨J,eJ⟩:=predecessor_roots hp.1 hq eq ch hd hz (Nat.le_refl H.degree) small L.D
    rw [←ew,split]
    change (normalize q P.sum z G.rows G.degree*normalize q (a+E.sum) z (fun s=>L.D*rows (expand (q^d*p^i) (degrees q (p^i) d)) s) H.degree).coeff n=0
    rw [eJ,←mul_assoc,mul_comm (normalize q P.sum z G.rows G.degree),mul_assoc,Xcoeff,if_neg (Nat.not_le_of_gt nlt)]
  obtain ⟨m,bF⟩:=row_bounded G H
  obtain ⟨dD,bD⟩:=L.denPoly;obtain ⟨dQ,bQ⟩:=L.numPoly
  have rel:=L.relation
  rw [L.weight] at rel
  obtain ⟨g,gs,all,rt⟩:=period_root_transport hp.1 hq eq ch L.positive hOne hd F L.D L.Q bF
    (rowProduct_support G.rows H.rows G.degree H.degree) bD bQ L.small rel (show 0<d by dsimp [d];omega) prereq
  obtain ⟨v,low,top⟩:=terminal_product_chart hq hpos (d:=d) (Nat.le_refl H.degree) small L.D L.unit
  have prodCharts:=slice_top_mul (normalize q P.sum d G.rows G.degree) _ v low
  have polys:=all d
  change normalize q ((q-1)*L.k) d (fun s=>L.D*F s) (q*L.k)=_ at polys
  rw [←ew,split] at polys
  have lowR (n : Nat) (hn : n<v) : Leading.slice n (residual q w d ((L.k,L.Q)::g))=0 := by
    rw [←polys];exact prodCharts.1 n hn
  have topR : Leading.slice v (residual q w d ((L.k,L.Q)::g))=
      monomial 0 (1:K)*seriesPow (1+X 1) (G.degree+H.degree) := by
    rw [←polys,show monomial 0 (1:K)=(1:Series K) from rfl,one_mulS,pow_sum]
    refine prodCharts.2.trans ?_
    rw [weak_initial hq G d,top];rfl
  obtain ⟨b,eb⟩:=dv
  obtain ⟨t,et⟩:=da
  obtain ⟨s,es⟩:=de
  change E.sum=(q-1)*s at es
  have tp : 0<t := by by_cases z : t=0 <;> first | (subst t;simp_all) | omega
  obtain ⟨j,u,nu,tu⟩:=Leading.prime_part hp.1 tp
  have bg : G.degree=q*b := by
    apply Nat.eq_of_mul_eq_mul_left ep
    rw [G.balance,eb];dsimp [q];ac_rfl
  have bh : H.degree=q*s := by
    apply Nat.eq_of_mul_eq_mul_left ep
    rw [H.balance]; change q*E.sum=_;rw [es];ac_rfl
  have ek : L.k=b+t+s := by
    apply Nat.eq_of_mul_eq_mul_left ep
    rw [←ew];dsimp only [w];rw [eb,et,es,Nat.mul_add,Nat.mul_add]
  have disp : q*L.k=(G.degree+H.degree)+p^(f+j)*u := by
    rw [ek,bg,bh,Nat.pow_add,←eq,tu,Nat.mul_add,Nat.mul_add];dsimp [q];ac_rfl
  have hcnt : 0<(q-1)*count q d := by change 0<(q-1)*(q*count q r+1);exact Nat.mul_pos ep (by omega)
  have boundg (z : Nat×Series K) (m : z∈g) : (q-1)*z.1<w ∧ z.1≤L.k := by
    obtain ⟨s,_,_⟩:=gs z m
    rw [←ew] at s
    exact ⟨s,Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (by rwa [←ew] : (q-1)*z.1<(q-1)*L.k))⟩
  rw [←ew] at rt
  have higher:=Leading.terminal_chart_bound hp.1 hq ch ew wp hcnt hOne hd L.Q g boundg rt lowR 1 hOne topR disp nu
  refine ⟨j,⟨(q-1)*u,by rw [et,tu];dsimp [q];ac_rfl⟩,?_⟩
  change w≤q^(r+2)*p^j
  rw [Nat.pow_add p f j,←eq] at higher
  change w≤q^(r+1)*(q*p^j) at higher
  simpa only [Nat.pow_succ q (r+1),Nat.mul_assoc] using higher


/-- Both inequalities required by the shortest-prefix comparison for a
classified nonempty tail. Their hypotheses are the actual coefficientwise
mixed and prefix periods, Eulerian suffix descent, and weight divisibility. -/
theorem extension_bound (A : Alphabet K) {p f a i n : Nat} {P E : List Nat}
    (hp : PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a)
    (pos : ∀s∈P,0<s) (periods : PrefixPeriods K A.elems.length P)
    (dv : A.elems.length-1∣P.sum) (da : A.elems.length-1∣a)
    (mix : MixedPeriod K A.elems.length P a E)
    (desc : ∀ {a b : Nat} {W : List Nat}, (∀s∈a::b::W,0<s) →
      Eulerian K A.elems.length (a::b::W) → Eulerian K A.elems.length (b::W))
    (he : Eulerian K A.elems.length E) (sh : Family p A.elems.length i n E) :
    ∃j, A.elems.length-1∣a ∧ p^j∣a ∧
      P.sum+a+E.sum≤A.elems.length^(n+1)*p^i ∧
      (A.elems.length-1)*(A.elems.length^n*p^i)+1≤A.elems.length^(E.length+1)*p^j := by
  let q:=A.elems.length
  have fr:=frobenius_of_characteristic hp.1 (characteristic_of_prime_power A hOne hd hp eq) hd
  obtain ⟨G⟩:=inclusive_numerator hq eq fr hOne hd P pos periods
  have tf:=family_tail (by have:=hp.1; omega : 0<p) hq sh
  have endpos {t : Nat} {xs : List Nat} (h : Tail q t xs) :
      (∃v,xs=t::v) ∧ (∀z∈xs,0<z) := by
    induction h with
    | single t ht => exact ⟨⟨[],rfl⟩,by simpa using ht⟩
    | duplicate t ht _ => exact ⟨⟨_,rfl⟩,by simpa using ht⟩
    | step h ih =>
      obtain ⟨v,e⟩:=ih.1
      refine ⟨⟨_,rfl⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact Nat.mul_pos (show 0<q by dsimp [q]; omega) (ih.2 _ (e ▸ List.mem_cons_self ..))
      · exact ih.2 z l
  obtain ⟨⟨v,ev⟩,pp⟩:=endpos tf
  change E.reverse=q^n*((q-1)*p^i)::v at ev
  have tt : q^n*((q-1)*p^i)=(q-1)*p^(f*n+i) := by rw [Nat.pow_add,Nat.pow_mul,←eq]; dsimp [q]; ac_rfl
  rw [tt] at ev
  have ee : E=v.reverse++[(q-1)*p^(f*n+i)] := by simpa using congrArg List.reverse ev
  have posE : ∀s∈E, 0<s := fun s m=>pp s (List.mem_reverse.mpr m)
  have all:=all_of_suffix desc E posE he
  have first : P.sum+a+E.sum≤q^(n+1)*p^i := by
    rw [ee] at posE all mix ⊢
    have bb:=first_mixed_bound A hp hq eq hOne hd ha G (fun s m=>posE s (List.mem_append_left _ m)) all dv da mix
    have rr : q*p^(f*n+i)=q^(n+1)*p^i := by rw [Nat.pow_add,Nat.pow_mul,←eq,Nat.pow_succ];dsimp [q];ac_rfl
    exact rr ▸ bb
  have last:=family_terminal_le sh
  cases sh with
  | ordinary =>
    rw [word_geom] at mix first last ⊢
    obtain ⟨j,pd,higher⟩:=mixed_geometric_bound A hp hq eq hOne hd ha G dv da mix first
    refine ⟨j,da,pd,first,?_⟩
    rw [word_length]
    apply Nat.le_trans _ higher
    omega
  | binary b =>
    change P.sum+a+(p^i::geometric 2 (p^i) n).sum≤A.elems.length^(n+1)*p^i at first
    rw [b,binary_weight] at first
    omega

end MZV.Carlitz.Analytic.Weak
