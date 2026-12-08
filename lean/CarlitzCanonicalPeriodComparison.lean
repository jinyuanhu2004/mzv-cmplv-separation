import CarlitzCanonicalEuler
import ResidualConcrete
import EvenSingleton

/-! The larger-field positive-offset comparison for actual strict Thakur
values, with only the global coaction inputs. -/
namespace MZV.CarlitzCanonical
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient ValueAlgebra Joint WordCuts OrdinaryGauge
open Carlitz.Analytic
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local instance : CutoffRing R := ambientRing one dom
private local instance : Std.Associative (fun a b : R=>a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : R=>a*b) := ⟨mul_comm⟩

def periodCoefficient (q w : Nat) (z : Series K) :=
  ∃ r : R, IsRational dom r ∧ (incl one dom).cast z=r*powK ((incl one dom).cast (li q [q-1])) (w/(q-1))

private theorem periodCoefficient_of_line {q w : Nat} {z : Series K} (h : Jets.PeriodLine q w z) :
    periodCoefficient one dom q w z := by
  rcases h with zero|⟨_,rat⟩
  · exact ⟨0,rational_zero one dom,by rw [zero,(incl one dom).zero,zero_mul]⟩
  · obtain ⟨r,rr,e⟩:=rational_multiple_to_ambient one dom _ _ rat
    rw [embedded_pow] at e;exact ⟨r,rr,e⟩

private theorem line_of_periodCoefficient (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {w : Nat} {z : Series K} (div : A.elems.length-1∣w)
    (h : periodCoefficient one dom A.elems.length w z) : Jets.PeriodLine A.elems.length w z := by
  let q:=A.elems.length
  obtain ⟨r,hr,e⟩:=h
  have s : zeta A [q-1]=li q [q-1] := by
    apply zeta_eq_li_of_degreeFactors;intro a ha n;obtain rfl:=List.mem_singleton.mp ha
    exact CarlitzSubspace.actual_small_power A one dom hp size hq n _ (by dsimp[q];omega) (by omega)
  have base (i : Nat) : (seriesPow (li (K:=K) q [q-1]) i).coeff 0=1 := by
    rw [←s];induction i with
    | zero=>rfl
    | succ i ih=>rw [seriesPow,mul_constant,singleton_constant,ih,mul_one]
  refine Or.inr ⟨div,rational_multiple_from_ambient A one dom hq _ _ (fun az=>one ((base _).symm.trans az)) r hr ?_⟩
  rw [embedded_pow];exact e

include one dom in
theorem line_sub (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {w : Nat} {x y : Series K} (div : A.elems.length-1∣w)
    (hx : Jets.PeriodLine A.elems.length w x) (hy : Jets.PeriodLine A.elems.length w y) :
    Jets.PeriodLine A.elems.length w (x-y) := by
  obtain ⟨a,ra,ea⟩:=periodCoefficient_of_line one dom hx
  obtain ⟨b,rb,eb⟩:=periodCoefficient_of_line one dom hy
  apply line_of_periodCoefficient one dom A hp size hq div
  exact ⟨a-b,(rational_closed one dom).sub ra rb,by rw [map_sub,ea,eb,sub_mul]⟩

include one dom in
theorem line_product (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {a b : Nat} {x y : Series K} (da : A.elems.length-1∣a) (db : A.elems.length-1∣b)
    (hx : Jets.PeriodLine A.elems.length a x) (hy : Jets.PeriodLine A.elems.length b y) :
    Jets.PeriodLine A.elems.length (a+b) (x*y) := by
  let e:=A.elems.length-1
  have pe : 0<e:=by dsimp[e];omega
  have ea : e*(a/e)=a:=Nat.mul_div_cancel' da
  have eb : e*(b/e)=b:=Nat.mul_div_cancel' db
  have expr : (a+b)/e=a/e+b/e := by
    rw [←show e*(a/e+b/e)=a+b by rw [Nat.mul_add,ea,eb],Nat.mul_div_cancel_left _ pe]
  obtain ⟨s,rs,vx⟩:=periodCoefficient_of_line one dom hx
  obtain ⟨t,rt,vy⟩:=periodCoefficient_of_line one dom hy
  apply line_of_periodCoefficient one dom A hp size hq (Nat.dvd_add da db)
  refine ⟨s*t,rational_mul dom rs rt,?_⟩
  change _=_*powK _ ((a+b)/e)
  rw [(incl one dom).mul,vx,vy,expr,FieldMoments.pow_add];ac_rfl

private theorem diff_swap (a b c d : Series K) : (a-b)-(c-d)=(a-c)-(b-d) := by
  have nn (x y : Series K) : -(x-y)=y-x := by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  rw [sub_eq_add_neg (a-b),nn,sub_eq_add_neg (a-c),nn]
  simp only [sub_eq_add_neg]
  letI : Std.Associative (fun a b : Series K=>a+b) := ⟨add_assoc⟩
  letI : Std.Commutative (fun a b : Series K=>a+b) := ⟨add_comm⟩
  ac_rfl

include one dom in
theorem positive_of_strict_period (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (large : 2<A.elems.length) {B g h t : Nat} (hg : ∃ d,g=p^d) (hh : ∃ d,h=p^d)
    (k l : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h) (gh : g<h) (hb : h<B)
    (r j i : Nat) (pr : 0<r) (head : j+1=t+g) (head' : i+1=t+h) (pt : 0<t) (lam : K) (nz : lam≠0)
    (u : Word) (pu : Positive u)
    (strict : let q:=A.elems.length;Jets.PeriodLine q (B*q^r+t) (strictResidual A (j+1) (i+1) (word q B g r) (word q B h r) lam)) :
    zeta A (u++(j+1)::word A.elems.length B g r)≠scale lam (zeta A (u++(i+1)::word A.elems.length B h r)) := by
  let q:=A.elems.length
  have hq : 1<q:=by dsimp[q];omega
  let V:=B*q^r
  let U:=word q B g r
  let W:=word q B h r
  let J:=suffix q B r
  have bv : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have wu : U.sum=V-g:=canonical_word_sum (by omega : 0<q) (by omega) r
  have ww : W.sum=V-h:=canonical_word_sum (by omega : 0<q) (by omega) r
  have eu:=canonical_eulerian one dom A hp size hq hg k bg (by omega) r
  have ew:=canonical_eulerian one dom A hp size hq hh l bh hb r
  apply positive_of_periods one dom A hp size large hg hh k l bg bh gh hb r j i pr head head' pt lam nz u pu strict
  dsimp only
  intro eq eg eh;rw [eq] at strict
  change Jets.PeriodLine q (V+t) (zeta A ((j+1)::U)-Lift (1:K)*zeta A ((i+1)::W)) at strict
  rw [show Lift (1:K)=(1:Series K) from rfl,one_mul] at strict
  have ca:=EvenSingleton.singleton_eulerian one dom A hp size hq (by omega : 0<j+1) eg
  have cb:=EvenSingleton.singleton_eulerian one dom A hp size hq (by omega : 0<i+1) eh
  have pa : Jets.PeriodLine q (j+1) (zeta A [j+1]) := Or.inr (by simpa [Thakur.Weak.Eulerian] using ca)
  have pb : Jets.PeriodLine q (i+1) (zeta A [i+1]) := Or.inr (by simpa [Thakur.Weak.Eulerian] using cb)
  have wl : j+1+U.sum=V+t := by omega
  have wr : i+1+W.sum=V+t := by omega
  have pl:=line_product one dom A hp size hq eg eu.1 pa (Or.inr eu)
  have pr:=line_product one dom A hp size hq eh ew.1 pb (Or.inr ew)
  change Jets.PeriodLine q (j+1+U.sum) (zeta A [j+1]*zeta A U) at pl
  change Jets.PeriodLine q (i+1+W.sum) (zeta A [i+1]*zeta A W) at pr
  rw [wl] at pl;rw [wr] at pr
  have dw : q-1∣V+t := wl ▸ Nat.dvd_add eg eu.1
  change Jets.PeriodLine q (V+t) ((zeta A [j+1]*zeta A U-zeta A ((j+1)::U))-
    (zeta A [i+1]*zeta A W-zeta A ((i+1)::W)))
  rw [diff_swap];exact line_sub one dom A hp size hq dw (line_sub one dom A hp size hq dw pl pr) strict


include one dom in
/-- With empty common prefix the strict residual vanishes, so the comparison
is unconditional over every finite field of order greater than two. -/
theorem positive_no_prefix (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (large : 2<A.elems.length) {B g h t : Nat} (hg : ∃ d,g=p^d) (hh : ∃ d,h=p^d)
    (k l : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h) (gh : g<h) (hb : h<B)
    (r j i : Nat) (pr : 0<r) (head : j+1=t+g) (head' : i+1=t+h) (pt : 0<t) (lam : K) (nz : lam≠0) :
    zeta A ((j+1)::word A.elems.length B g r)≠scale lam (zeta A ((i+1)::word A.elems.length B h r)) := by
  intro eq
  apply positive_of_strict_period one dom A hp size large hg hh k l bg bh gh hb r j i pr head head' pt lam nz []
    (by intro _ h;simp at h) _ eq
  apply Or.inl
  unfold strictResidual;rw [eq]
  have v (s : Series K) : scale lam s=Lift lam*s := by
    apply Series.ext;funext n;rw [lift_coeff];rfl
  rw [v,sub_eq_add_neg,add_neg]

end MZV.CarlitzCanonical
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz CarlitzCanonical CarlitzSubspace FieldMoments FiniteFieldAverage Joint WordCuts
open Carlitz.Analytic
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr

/-- A fixed proportionality, rather than an unspecified scalar, yields the
strict residual line whenever the two tails are Eulerian. -/
theorem strict_residual_of_euler {a b : Nat} {I J U : Word} (pa : 0<a) (pb : 0<b)
    (pi : Positive I) (pj : Positive J) (pu : Positive U) (wt : a+I.sum=b+J.sum)
    (ei : Thakur.Weak.Eulerian C.A I) (ej : Thakur.Weak.Eulerian C.A J) {c : K}
    (linked : zeta C.A (U++a::I)=scale c (zeta C.A (U++b::J))) :
    Jets.PeriodLine C.A.elems.length (a+I.sum) (strictResidual C.A a b I J c) := by
  let V:=C.mzv hp size
  let s:=C.mzv_spans hp size sp
  let gen:=C.mzv_generator_law hp size h sp zr lr
  have pos {a : Nat} {t : Word} (pa : 0<a) (pt : Positive t) : Positive (a::t) := by
    intro i hi;rcases List.mem_cons.mp hi with e|e
    · exact e ▸ pa
    · exact pt i e
  have tails {a : Nat} {I : Word} (pi : Positive I) (ei : Thakur.Weak.Eulerian C.A I) :
      ∀ l t, a::I=l++t → l≠[] → t≠[] → V.hidden t := by
    intro l t eq ne nt;cases l with
    | nil=>exact False.elim (ne rfl)
    | cons x l=>exact C.mzv_hidden_suffix_of_euler hp size h sp zr lr pi (List.cons.inj eq).2 nt ei
  have prim:=V.primitive_residual h s zr pu (pos pa pi) (pos pb pj) (by simp) (by simp) (tails pi ei) (tails pj ej) linked
  have wc : Weight C.A C.one C.domain 0 (C.scalar c).val := by
    obtain ⟨u,v,nv,hu,hv,e⟩:=constant_rational C.A C.one C.domain c
    change Weight _ _ _ 0 (constantValue C.A C.one C.domain c).val;rw [←e];exact Weight.rational nv hu hv
  have wr : Weight C.A C.one C.domain (a+I.sum) (C.scalar c*V.val (b::J)).val := by
    rw [wt];exact Weight.mul wc (V.val_weight (b::J)) |> fun e=>by simpa using e
  have wx : Weight C.A C.one C.domain (a+I.sum) (V.val (a::I)-C.scalar c*V.val (b::J)).val :=
    Weight.add (V.val_weight (a::I)) (Weight.neg wr)
  apply C.analytic_period hp size _ _ _ _ (V.primitive_period h s zr gen _ wx prim)
  change plus C.domain (V.val (a::I)).val (opp C.domain (times C.domain (C.scalar c).val (V.val (b::J)).val))=_
  rw [V.word_embedding (pos pa pi),V.word_embedding (pos pb pj)]
  change plus C.domain _ (opp C.domain (times C.domain (embed C.one C.domain (CarlitzInterpolation.Lift c)) _))=_
  rw [mul_embed,strictResidual,sub_eq_add_neg,←add_embed];rfl

/-- Arbitrary common prefix in the positive-offset case, conditional only
on weight grading, common small spanning, and the two coaction relation laws. -/
theorem canonical_positive_separation (large : 2<C.A.elems.length) {B g H t : Nat}
    (hg : ∃ d,g=p^d) (hh : ∃ d,H=p^d)
    (k l : Nat) (bg : B=C.A.elems.length^(k+1)*g) (bh : B=C.A.elems.length^(l+1)*H) (gh : g<H) (hb : H<B)
    (r j i : Nat) (pr : 0<r) (head : j+1=t+g) (head' : i+1=t+H) (pt : 0<t) (lam : K) (nz : lam≠0)
    (u : Word) (pu : Positive u) :
    zeta C.A (u++(j+1)::word C.A.elems.length B g r)≠scale lam (zeta C.A (u++(i+1)::word C.A.elems.length B H r)) := by
  intro linked
  let q:=C.A.elems.length
  let U:=word q B g r
  let W:=word q B H r
  let V:=B*q^r
  have hq : 1<q:=C.large
  have bv : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have wu : U.sum=V-g:=canonical_word_sum (by omega : 0<q) (by omega) r
  have ww : W.sum=V-H:=canonical_word_sum (by omega : 0<q) (by omega) r
  have eu:=canonical_eulerian C.one C.domain C.A hp size hq hg k bg (by omega) r
  have ew:=canonical_eulerian C.one C.domain C.A hp size hq hh l bh hb r
  have per:=C.strict_residual_of_euler hp size h sp zr lr (by omega : 0<j+1) (by omega : 0<i+1)
    (canonical_positive hq (by omega : g<B) r) (canonical_positive hq hb r) pu
    (by change j+1+U.sum=i+1+W.sum;omega) eu ew linked
  change Jets.PeriodLine q (j+1+U.sum) (strictResidual C.A (j+1) (i+1) U W lam) at per
  rw [show j+1+U.sum=V+t by omega] at per
  exact positive_of_strict_period C.one C.domain C.A hp size large hg hh k l bg bh gh hb r j i pr head head' pt lam nz u pu per linked

end MZV.ValueAlgebra.Context
