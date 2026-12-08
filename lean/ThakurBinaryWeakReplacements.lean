import ThakurBinaryWeakCollapse

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CutoffRing FieldMoments FiniteFieldAverage
open Thakur.FrobeniusDescent Joint WordCuts WordConvolution
variable {K : Type u} [CutoffRing K] (A : Alphabet K)

private theorem transfer_limit {P Q : Word} (wt : P.sum=Q.sum)
    (same : ∀n,Thakur.Weak.inclusive A n P=Thakur.Weak.inclusive A n Q)
    (per : ∃x,Analytic.Weak.Limit (fun n=>Thakur.Weak.inclusive A n P) x ∧ Jets.PeriodLine A.elems.length P.sum x) :
    ∃x,Analytic.Weak.Limit (fun n=>Thakur.Weak.inclusive A n Q) x ∧ Jets.PeriodLine A.elems.length Q.sum x := by
  simpa only [←same,←wt] using per

theorem Minimal.replacement {P Q : Word} {a c : Nat} (m : Minimal A P a c)
    (wt : P.sum=Q.sum) (same : ∀n,Thakur.Weak.inclusive A n P=Thakur.Weak.inclusive A n Q)
    (pp : Positive Q) (pre : Thakur.Weak.PrefixPeriods A Q) : Minimal A Q a c ∧ P.length=Q.length ∨ P.length<Q.length := by
  have d:=m.obstruction.data
  have mix : Thakur.Weak.MixedPeriod A Q a [c]:=by
    simpa only [Thakur.Weak.MixedPeriod,←wt,←same] using d.mixed
  have obs : Obstruction A Q a c:=⟨⟨pp,d.head,d.terminal,pre,d.tail,mix⟩,m.obstruction.fails,wt ▸ m.obstruction.prefix_weight⟩
  have le:=(m.least Q a c obs).2 (by rw [wt])
  by_cases eq : P.length=Q.length
  · exact Or.inl ⟨⟨obs,by simpa only [←wt,←eq] using m.least⟩,eq⟩
  · exact Or.inr (by omega)

/-- A matching pair of inclusive cutoffs can be folded to its singleton
inside every continuation, while preserving the needed weak prefix periods. -/
theorem Minimal.no_initial_fold {x y a c : Nat} {T : Word}
    (same : ∀n,Thakur.Weak.inclusive A n [x,y]=Thakur.Weak.inclusive A n [x+y]) :
    ¬Minimal A (x::y::T) a c := by
  intro m
  have d:=m.obstruction.data
  have pp : Positive ((x+y)::T):=by
    intro i mem
    rcases List.mem_cons.mp mem with e|t
    · have px:=d.positive x (by simp);omega
    · exact d.positive i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t))
  have wt (V : Word) : (x::y::V).sum=((x+y)::V).sum:=by simp only [List.sum_cons,Nat.add_assoc]
  have sameV (V : Word) :=weak_append_congr A same V
  have pre : Thakur.Weak.PrefixPeriods A ((x+y)::T):=by
    intro U V cut ne
    cases U with
    | nil=>exact False.elim (ne rfl)
    | cons u U=>
      obtain ⟨head,tail⟩:=List.cons.inj cut
      subst u
      have old:=d.prefixPeriods (x::y::U) V (by rw [tail];rfl) (by simp)
      exact transfer_limit A (wt U) (sameV U) old
  rcases m.replacement A (wt T) (sameV T) pp pre with ⟨_,eq⟩|lt <;> simp at * <;> omega

variable (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
include one hd size

theorem Minimal.not_initial_canonical_pair {b k a c : Nat} (lt : b<k) (T : Word) :
    ¬Minimal A ((2^k-2^b)::2^k::T) a c := by
  apply Minimal.no_initial_fold
  have le:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt lt)
  intro n;rw [show 2^k-2^b+2^k=2*2^k-2^b by omega]
  exact dyadic_pair_collapse one hd A size lt n

theorem Minimal.not_triple (b a c : Nat) : ¬Minimal A [2^b,2*2^b,5*2^b] a c := by
  have h:=Minimal.not_initial_canonical_pair A one hd size (a:=a) (c:=c) (b:=b) (k:=b+1) (by omega) [5*2^b]
  simpa only [Nat.pow_succ',show 2*2^b-2^b=2^b by omega] using h

/-- These two equal-weight binary pairs have exactly the same inclusive
finite sums, even after appending an arbitrary continuation. -/
theorem quarter_diagonal_cutoffs (b : Nat) (T : Word) (n : Nat) :
    Thakur.Weak.inclusive A n ([2^b,3*2^b]++T)=Thakur.Weak.inclusive A n ([2*2^b,2*2^b]++T) := by
  apply weak_append_congr
  intro m
  let D:=2^b
  have sz : A.elems.length=2^1:=by simpa using size
  have inc (i : Nat) : powerSum A i (2*D)*Thakur.Weak.inclusive A i [D]=powerSum A i (3*D):=by
    have h:=dyadic_increment one hd A size (b:=b) (k:=b+1) (by omega) i
    simpa only [Nat.pow_succ',show 2*2^b-2^b=2^b by omega,show 2*(2*2^b)-2^b=3*2^b by omega] using h
  have fr (i : Nat) : Thakur.Weak.inclusive A i [2*D]=Thakur.Weak.inclusive A i [D]*Thakur.Weak.inclusive A i [D]:=by
    have e:=inclusive_frobenius A one hd prime_two sz [D] i 1
    simpa only [List.map_cons,List.map_nil,Nat.pow_one,powK,mul_one] using e
  change degreeSum (fun i=>powerSum A i (3*D)*Thakur.Weak.inclusive A i [D]) (m+1)=
    degreeSum (fun i=>powerSum A i (2*D)*Thakur.Weak.inclusive A i [2*D]) (m+1)
  exact congrArg (fun g=>degreeSum g (m+1)) (funext fun i=>by rw [←inc i,fr i,mul_assoc])


private theorem binary_singleton_line {s : Nat} (pos : 0<s) :
    ∃x,Analytic.Weak.Limit (fun n=>Thakur.Weak.inclusive A n [s]) x ∧ Jets.PeriodLine A.elems.length [s].sum x := by
  refine ⟨zeta A [s],?_,Or.inr ?_⟩
  · intro j;refine ⟨j,fun N ge i le=>?_⟩
    dsimp only
    rw [weak_singleton_cutoff]
    exact zeta_coefficient_stable A [] pos (by omega)
  · exact EvenSingleton.singleton_eulerian one hd A prime_two (f:=1) (by simpa using size)
      (by omega) pos (by simp [size])

theorem Minimal.quarter_to_diagonal (b : Nat) {T : Word} {a c : Nat}
    (m : Minimal A ([2^b,3*2^b]++T) a c) : Minimal A ([2*2^b,2*2^b]++T) a c := by
  let D:=2^b
  have dp : 0<D:=Nat.pow_pos (by decide)
  have wt (V : Word) : ([D,3*D]++V).sum=([2*D,2*D]++V).sum:=by simp;omega
  have pos : Positive ([2*D,2*D]++T):=by
    intro i hi;rcases List.mem_append.mp hi with h|t
    · simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self] at h;omega
    · exact m.obstruction.data.positive _ (List.mem_append_right _ t)
  have pre : Thakur.Weak.PrefixPeriods A ([2*D,2*D]++T):=by
    intro U V split nz
    cases U with
    | nil=>exact False.elim (nz rfl)
    | cons x U=>
      have h:=List.cons.inj split
      rw [←h.1]
      cases U with
      | nil=>exact binary_singleton_line A one hd size (by omega)
      | cons y U=>
        obtain ⟨hy,tt⟩:=List.cons.inj h.2
        rw [←hy]
        change T=U++V at tt
        have old:=m.obstruction.data.prefixPeriods ([D,3*D]++U) V (by rw [tt];rfl) (by simp)
        exact transfer_limit A (wt U) (quarter_diagonal_cutoffs A one hd size b U) old
  rcases m.replacement A (wt T) (quarter_diagonal_cutoffs A one hd size b T) pos pre with h|lt
  · exact h.1
  · simp at lt

/-- Representatives needed for a globally minimal binary mixed prefix, after
identifying prefixes with equal finite sums. -/
inductive ReducedPrefix : Word→Prop where
  | singleton (s : Nat) : ReducedPrefix [s]
  | diagonal (b d : Nat) : ReducedPrefix ((2^b)::geometric 2 (2^b) d)
  | exceptional (b k : Nat) (lt : b<k) : ReducedPrefix [2^k,3*2^k-2^b]
  | three_five (b : Nat) : ReducedPrefix [3*2^b,5*2^b]

theorem Minimal.reduced_prefix {P : Word} {a c : Nat} (m : Minimal A P a c) (fam : DyadicFamily P) :
    ∃Q,Minimal A Q a c ∧ ReducedPrefix Q ∧ Q.sum=P.sum ∧ Q.length=P.length := by
  cases fam with
  | singleton s=>exact ⟨_,m,.singleton s,rfl,rfl⟩
  | canonical b k d lt=>exact False.elim (Minimal.not_canonical one hd A size lt m)
  | filled k d=>exact ⟨_,m,.diagonal k d,rfl,rfl⟩
  | quarter b d=>
    let D:=2^b
    let V:=geometric 2 (4*D) d
    have red:=Minimal.quarter_to_diagonal A one hd size b (T:=V) m
    refine ⟨_,red,?_,?_,rfl⟩
    · have e:=ReducedPrefix.diagonal (b+1) (d+1)
      simpa only [Nat.pow_succ',geometric,show 2*(2*2^b)=4*2^b by omega] using e
    · change (2*D::2*D::V).sum=(D::3*D::V).sum
      simp;omega
  | exceptional b k lt=>exact ⟨_,m,.exceptional b k lt,rfl,rfl⟩
  | one_three b=>
    have red:=Minimal.quarter_to_diagonal A one hd size b (T:=[]) m
    refine ⟨_,red,?_,?_,rfl⟩
    · simpa only [Nat.pow_succ',geometric] using ReducedPrefix.diagonal (b+1) 0
    · simp;omega
  | three_five b=>exact ⟨_,m,.three_five b,rfl,rfl⟩
  | triple b=>exact False.elim (Minimal.not_triple A one hd size b a c m)

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur ThakurVisibility.BinaryShape WordCuts Joint
variable {K : Type u} [CutoffRing K] (C : Context K)

/-- Every failure of binary visibility would give one of four explicit
prefix types and a primitive, positive-excess terminal double. -/
theorem mzv_binary_reduced_obstruction (size : C.A.elems.length=2^1) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
    {W : Word} (pos : Positive W) (ne : W≠[]) (hid : (C.mzv prime_two size).hidden W) (bad : ¬Weak.Eulerian C.A W) :
    ∃Q a c n b D,Minimal C.A Q a c ∧ ReducedPrefix Q ∧ b<n ∧ a+2^b=2^n ∧ c=2^n+D ∧
      0<D ∧ Q.sum+D≤2^b ∧ ¬∃(R : Word) (i j : Nat),Q=R.map (2*·) ∧ a=2*i ∧ c=2*j := by
  obtain ⟨P,a,c,m,pre⟩:=C.mzv_binary_minimal size h sp zr lr pos ne hid bad
  have pn : P≠[]:=by intro z;have :=m.obstruction.prefix_weight;rw [z] at this;exact Nat.not_lt_zero 0 this
  obtain ⟨Q,mq,fq,_,_⟩:=m.reduced_prefix C.A C.one C.domain (by simpa using size) (pre P [] (by simp) pn).2
  obtain ⟨n,b,D,bn,ah,ct,pd,cap⟩:=mq.obstruction.range C.A C.one C.domain (by simpa using size)
  exact ⟨Q,a,c,n,b,D,mq,fq,bn,ah,ct,pd,cap,mq.primitive C.A C.one C.domain (by simpa using size)⟩

end MZV.ValueAlgebra.Context

