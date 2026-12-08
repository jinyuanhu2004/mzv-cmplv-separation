import CarlitzCanonicalCutoffs
import ThakurBinaryMinimalRange

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage
open CarlitzPellarin CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace ValueAlgebra Joint WordCuts
variable {K : Type u} [CutoffRing K] {R : Type v} [CutoffRing R]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x*y) := ⟨mul_comm⟩

private theorem cancel_factor {u v x y : R} (unit : u*v=1) (eq : u*x=u*y) : x=y := by
  have h:=congrArg (v*·) eq
  simpa only [←mul_assoc,mul_comm v u,unit,one_mul] using h

private theorem slide_product {q : Nat} (t : R) (k n : Nat) :
    (t-iterate q t k)*product q (iterate q t (k+1)) t n =
      (t-iterate q t (n+k))*product q (iterate q t k) t n := by
  induction n with
  | zero=>simp only [Nat.zero_add,product]
  | succ n ih=>
    simp only [product,iter_iter,show k+1+n=n+1+k by omega,show k+n=n+k by omega]
    calc
      _ = (t-iterate q t (n+1+k))*((t-iterate q t k)*product q (iterate q t (k+1)) t n) := by ac_rfl
      _ = _ := by rw [ih]

variable (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

/-- At a Frobenius exponent minus one, taking the inclusive finite sum
increases the normalized head index by one. -/
theorem inclusive_special_head {p f : Nat} (hp : PrimeBase p) (sz : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k n : Nat) :
    powK (ell (nodes one hd hq) n) (A.elems.length^(k+1)-1)*
      (incl one hd).cast (cutoff (powerSum A) (n+1) [A.elems.length^(k+1)-1])=
        standardHead (nodes one hd hq) (k+2) n := by
  let q:=A.elems.length
  let N:=nodes one hd hq
  let t:=N.t
  let B:=q^(k+1)
  let I:=incl one hd
  let H:=standardHead N (k+1) n
  let L:=powK (ell N n) (B-1)
  let S:=powerSum A n (B-1)
  let U:=cutoff (powerSum A) n [B-1]
  have rep : L*I.cast S=H:=actual_special one hd A hp sz hq n (k+1)
  have ca:=canonical_cutoff one hd A hp sz hq (B:=B) (g:=1) ⟨0,rfl⟩ ⟨k+1,by dsimp[B,q];omega⟩ 0 n
  simp only [Nat.pow_zero,Nat.mul_one,fixedProduct,mul_one,word,suffix,window,powK,mul_one] at ca
  let Y:=powK (iterate q t n) B
  have base : (t-powK t B)*L*I.cast U=(powK t B-Y)*H:=ca.trans (congrArg (_*·) rep)
  obtain ⟨v,hv⟩:=unit_gap one hd A hp sz hq (a:=1) (b:=B) ⟨0,rfl⟩ ⟨k,by dsimp[B,q];omega⟩
  simp only [powK,mul_one] at hv
  apply cancel_factor hv
  have tail : cutoff (powerSum A) (n+1) [B-1]=U+S:=by
    rw [cutoff_succ_cons];change U+S*1=U+S;rw [mul_one]
  change (t-powK t B)*(L*I.cast (cutoff (powerSum A) (n+1) [B-1]))=_
  rw [tail,I.add,mul_add,mul_add,←mul_assoc (t-powK t B) L,base,rep]
  rw [←add_mul,add_comm (powK t B-Y),sub_chain]
  have slide:=congrArg (·*invL N n) (slide_product (q:=q) t (k+1) n)
  have yt:Y=iterate q t (n+(k+1)):=by dsimp only [Y,B];rw [←iterate_power,iter_iter]
  change (t-Y)*H=(t-powK t (q^(k+1)))*_
  rw [yt,←iterate_power q t (k+1)]
  simpa only [standardHead,mul_assoc] using slide.symm


include one hd in
/-- Exact identity for each degree, before taking a limit. -/
theorem special_increment {p f : Nat} (hp : PrimeBase p) (sz : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k n : Nat) :
    let q:=A.elems.length; let B:=q^(k+1)
    powerSum A n (q*B-B)*cutoff (powerSum A) (n+1) [B-1]=powerSum A n (q*B-1) := by
  let q:=A.elems.length
  let B:=q^(k+1)
  let N:=nodes one hd hq
  let L:=ell N n
  let I:=incl one hd
  have bpow : ∃j,B=p^j:=⟨f*(k+1),by dsimp [B,q];rw [sz,Nat.pow_mul]⟩
  have unit : L*invL N n=1:=unit_ell N n
  have bpos : 0<B:=Nat.pow_pos (by omega)
  have ble : B≤q*B:=Nat.le_mul_of_pos_left _ (by omega)
  have wt : q*B-1=(q*B-B)+(B-1):=by omega
  have qb : q*B=q^(k+2):=(Nat.pow_succ' ..).symm
  have sub:=inclusive_special_head one hd A hp sz hq k n
  have pure:=pure_head one hd A hp sz hq bpow n
  have big:=actual_special one hd A hp sz hq n (k+2)
  change powK L (B-1)*I.cast (cutoff (powerSum A) (n+1) [B-1])=_ at sub
  change powK L (q*B-B)*I.cast (powerSum A n (q*B-B))=1 at pure
  change powK L (q^(k+2)-1)*I.cast (powerSum A n (q^(k+2)-1))=_ at big
  rw [←qb] at big
  apply embed_injective one hd
  change I.cast (powerSum A n (q*B-B)*cutoff (powerSum A) (n+1) [B-1])=I.cast (powerSum A n (q*B-1))
  apply cancel_factor (u:=powK L (q*B-1)) (v:=powK (invL N n) (q*B-1)) (by rw [←pow_mul,unit,pow_one_base])
  rw [big,I.mul]
  calc
    _ = (powK L (q*B-B)*I.cast (powerSum A n (q*B-B)))*(powK L (B-1)*I.cast (cutoff (powerSum A) (n+1) [B-1])) := by
      rw [wt,FieldMoments.pow_add];ac_rfl
    _ = _ := by rw [pure,one_mul,sub]

theorem weak_singleton_cutoff (s n : Nat) :
    Weak.inclusive A n [s]=cutoff (powerSum A) (n+1) [s] := by
  change degreeSum (fun i=>powerSum A i s*1) (n+1)=_
  induction n with
  | zero=>rfl
  | succ n ih=>rw [degreeSum,ih,cutoff_succ_cons];rfl

include one hd in
/-- Binary specialization, with an arbitrary common power of two. -/
theorem dyadic_increment (size : A.elems.length=2) {b k : Nat} (lt : b<k) (n : Nat) :
    powerSum A n (2^k)*Weak.inclusive A n [2^k-2^b]=powerSum A n (2*2^k-2^b) := by
  let m:=k-b-1
  let B:=2^(m+1)
  have eq : 2^k=B*2^b:=by dsimp only [B];rw [←Nat.pow_add];congr 1;dsimp [m];omega
  have sz : A.elems.length=2^1:=by simpa using size
  have base:=special_increment one hd A prime_two sz (by omega) m n
  dsimp only at base
  rw [size] at base
  change powerSum A n (2*B-B)*cutoff (powerSum A) (n+1) [B-1]=powerSum A n (2*B-1) at base
  rw [show 2*B-B=B by omega] at base
  have raised:=congrArg (fun x : Series K=>powK x (2^b)) base
  dsimp only at raised
  rw [pow_mul,←powerSum_scale_prime_power A one hd prime_two sz,←powerSum_scale_prime_power A one hd prime_two sz] at raised
  have cf:=Thakur.FrobeniusDescent.cutoff_frobenius A one hd prime_two sz [B-1] (n+1) b
  rw [←cf] at raised
  have ss : 2^b*(B-1)=2^k-2^b:=by rw [Nat.mul_sub,Nat.mul_one,eq,Nat.mul_comm]
  have tt : (2*B-1)*2^b=2*2^k-2^b:=by rw [Nat.sub_mul,Nat.one_mul,eq,Nat.mul_assoc]
  rw [weak_singleton_cutoff]
  simpa only [List.map_cons,List.map_nil,ss,tt,←eq] using raised


private theorem inclusive_snoc (P : Word) (s n : Nat) :
    Weak.inclusive A n (P++[s])=degreeSum (fun i=>powerSum A i s*Weak.inclusive A i P) (n+1) := by
  simp only [Thakur.Weak.inclusive,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Thakur.Weak.descending]

theorem weak_append_congr {P Q : Word} (eq : ∀n,Weak.inclusive A n P=Weak.inclusive A n Q) (V : Word) (n : Nat) :
    Weak.inclusive A n (P++V)=Weak.inclusive A n (Q++V) := by
  have step (T : Word) (m : Nat) : Thakur.Weak.descending A m (T++P.reverse)=Thakur.Weak.descending A m (T++Q.reverse) := by
    induction T generalizing m with
    | nil=>exact eq m
    | cons s T ih=>
      change degreeSum _ (m+1)=degreeSum _ (m+1)
      exact congrArg (fun g=>degreeSum g (m+1)) (funext fun i=>congrArg (powerSum A i s*·) (ih i))
  simpa only [Thakur.Weak.inclusive,List.reverse_append] using step V.reverse n

include one hd in
theorem dyadic_pair_collapse (size : A.elems.length=2) {b k : Nat} (lt : b<k) (n : Nat) :
    Weak.inclusive A n [2^k-2^b,2^k]=Weak.inclusive A n [2*2^k-2^b] := by
  rw [show [2^k-2^b,2^k]=[2^k-2^b]++[2^k] from rfl,inclusive_snoc]
  change degreeSum _ (n+1)=degreeSum (fun i=>powerSum A i (2*2^k-2^b)*1) (n+1)
  exact congrArg (fun g=>degreeSum g (n+1)) (funext fun i=>by rw [mul_one];exact dyadic_increment one hd A size lt i)

include one hd in
/-- The entire positive-deficit canonical prefix has the inclusive weak
cutoffs of the singleton of the same weight, at every degree. -/
theorem canonical_weak_collapse (size : A.elems.length=2) {b k : Nat} (lt : b<k) (d n : Nat) :
    let W:=(2^k-2^b)::geometric 2 (2^k) d
    Weak.inclusive A n W=Weak.inclusive A n [W.sum] := by
  let N:=2^k
  have hle : 2^b≤N:=Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)
  induction d generalizing k n with
  | zero=>
    dsimp only
    have eq:=dyadic_pair_collapse one hd A size lt n
    have hh : 2*2^k-2^b=(2^k-2^b)+2^k:=by omega
    simpa only [geometric,List.sum_cons,List.sum_nil,Nat.add_zero,hh] using eq
  | succ d ih=>
    let V:=geometric 2 (2*2^k) d
    have cut:=weak_append_congr A (dyadic_pair_collapse one hd A size lt) V n
    have hsum : ((2^k-2^b)::2^k::V).sum=((2*2^k-2^b)::V).sum:=by simp only [List.sum_cons];omega
    have pwr : 2*2^k=2^(k+1):=(Nat.pow_succ' ..).symm
    change Weak.inclusive A n ([2^k-2^b,2^k]++V)=Weak.inclusive A n [((2^k-2^b)::2^k::V).sum]
    rw [cut,hsum]
    dsimp only [V]
    rw [pwr]
    apply ih (by omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Any equally weighted singleton with identical cutoffs is a valid
replacement for a nonempty minimal prefix. This forces the prefix length to one. -/
theorem Minimal.singleton_collapse {P : Word} {a c : Nat} (m : Minimal A P a c)
    (eq : ∀n,Weak.inclusive A n P=Weak.inclusive A n [P.sum]) : P.length=1 := by
  have d:=m.obstruction.data
  have v:=m.obstruction.prefix_weight
  have ne : P≠[]:=by intro e;rw [e] at v;exact Nat.not_lt_zero 0 v
  have wt : [P.sum].sum=P.sum:=by simp
  have pre : Weak.PrefixPeriods A [P.sum]:=by
    intro U V split nz
    cases U with
    | nil=>exact False.elim (nz rfl)
    | cons x xs=>
      obtain ⟨ex,rest⟩:=List.cons.inj split
      have zs:=List.append_eq_nil_iff.mp rest.symm
      subst x;rw [zs.1]
      obtain ⟨z,lim,per⟩:=d.prefixPeriods P [] (by simp) ne
      exact ⟨z,by simpa only [←eq] using lim,wt.symm ▸ per⟩
  have mix : Weak.MixedPeriod A [P.sum] a [c]:=by
    simpa only [Thakur.Weak.MixedPeriod,←eq,wt] using d.mixed
  have sp : Positive [P.sum]:=fun i hi=>(List.mem_singleton.mp hi) ▸ v
  have better:= (m.least [P.sum] a c ⟨⟨sp,d.head,d.terminal,pre,d.tail,mix⟩,m.obstruction.fails,wt.symm ▸ v⟩).2 (by rw [wt])
  have pos:=List.length_pos_iff.mpr ne
  change P.length≤1 at better;omega

include one hd in
theorem Minimal.not_canonical {a c b k d : Nat} (size : A.elems.length=2) (lt : b<k) :
    ¬Minimal A ((2^k-2^b)::geometric 2 (2^k) d) a c := by
  intro m
  have eq:=m.singleton_collapse A (canonical_weak_collapse one hd A size lt d)
  cases d <;> simp [geometric] at eq

end MZV.ThakurVisibility.BinaryShape
