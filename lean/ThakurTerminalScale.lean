import ThakurCanonicalDepths
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type v} [CutoffRing S]

private theorem first_order_blocks (one : (1:S)≠0) (D : DomainLaw S) {v u w : Nat} (vu : v<u) (vw : v<w)
    (P Q : Poly S) (pu : (Polynomial.evaluate (1:S)).cast P≠0)
    (h : HasRoot (powK (lin (1:S)) v*P-powK (lin 1) u*Q) 1 w) : False := by
  let Y:=lin (1:S)
  let Z:=P-powK Y (u-v)*Q
  have diff : powK Y v*P-powK Y u*Q=powK Y v*Z := by
    dsimp only [Z];rw [mul_sub,←mul_assoc,←FieldMoments.pow_add,show v+(u-v)=u by omega]
  have abs:=root_le_of_unit_factor one D _ Z w v h diff (by
    change (Polynomial.evaluate (1:S)).cast (P-powK Y (u-v)*Q)≠0
    rw [map_sub,(Polynomial.evaluate _).mul,(Polynomial.evaluate _).pow,lin_eval,show (1:S)-1=0 by rw [sub_eq_add_neg,add_neg],
      pow_zero_base (by omega),zero_mul,sub_eq_add_neg,neg_zero,add_zero]
    exact pu)
  omega

theorem order_alternatives (one : (1:S)≠0) (D : DomainLaw S) {v u w : Nat}
    (P Q : Poly S) (pu : (Polynomial.evaluate (1:S)).cast P≠0) (qu : (Polynomial.evaluate (1:S)).cast Q≠0)
    (h : HasRoot (powK (lin (1:S)) v*P-powK (lin 1) u*Q) 1 w) : v=u ∨ (w≤v ∧ w≤u) := by
  by_cases e:v=u
  · exact Or.inl e
  by_cases lt:v<u
  · have le : w≤v:=Nat.le_of_not_lt (fun k=>first_order_blocks one D lt k P Q pu h)
    exact Or.inr ⟨le,by omega⟩
  · have rev {P Q : Poly S} : HasRoot (P-Q) 1 w→HasRoot (Q-P) 1 w := by
      rintro ⟨T,rep⟩;refine ⟨-T,?_⟩
      rw [mul_neg,←rep];apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    have le : w≤u:=Nat.le_of_not_lt (fun k=>first_order_blocks one D (by omega:u<v) k Q P qu (rev h))
    exact Or.inr ⟨by omega,le⟩

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R :=ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq

/-- Origin orders of any two represented constant-field monomial tails
agree unless their common weight already lies below both origin orders. -/
theorem monomial_order_alternatives (j i : Nat) {t u v z r s : Nat} (U V : Word) (lam c d : K)
    (nz : lam≠0) (nc : c≠0) (nd : d≠0) (P Q : Poly R)
    (rp : Represents one hd hq t (fun n=>cutoff (powerSum A) n U) P)
    (rq : Represents one hd hq u (fun n=>cutoff (powerSum A) n V) Q)
    (nu : U≠[]) (nv : V≠[]) (wt : j+1+t=i+1+u)
    (per : Analytic.Jets.PeriodLine q₀ (j+1+t) (strictResidual A (j+1) (i+1) U V lam))
    (rm : Reduction one hd ((dilate θ).cast P.val) ((coefficientMap (base one hd)).cast (tailMonomial c v r)).val)
    (rn : Reduction one hd ((dilate θ).cast Q.val) ((coefficientMap (base one hd)).cast (tailMonomial d z s)).val) :
    v=z ∨ (j+1+t≤v ∧ j+1+t≤z) := by
  have root:=strict_difference_root one hd A hp size hq j i U V lam P Q _ _ rp rq nu nv wt per rm rn
  rw [mapped_tail,mapped_tail] at root
  let b:=base one hd
  let C:=@Polynomial.consts R _
  let H : Nat→Poly R:=residueHeadPoly q₀
  let Z : Poly R:=Polynomial.Z
  let Y:=lin (1:R)
  let E:=Polynomial.evaluate (1:R)
  let T (c:R) (j r : Nat):=H j*C.cast c*powK Z r
  have val (c : R) (j r : Nat) : E.cast (T c j r)=c := by
    dsimp only [T];rw [E.mul,E.mul,E.pow,Polynomial.eval_Z,pow_one_base,Polynomial.eval_const,residueHeadPoly_one hq,one_mul,mul_one]
  have sn (x : K) (ne : x≠0) : b.cast x≠0:=fracOrder_nonzero one hd (constant_order one hd ne)
  let D:=ambient_domain one hd
  apply order_alternatives (fracOrder_nonzero one hd (fracOrder_one one hd)) D (T (b.cast c) j r) (T (b.cast lam*b.cast d) i s)
  · rw [val];exact sn _ nc
  · rw [val];exact D _ _ (sn _ nz) (sn _ nd)
  · change HasRoot (H j*(C.cast (b.cast c)*(powK Y v*powK Z r))-C.cast (b.cast lam)*
      (H i*(C.cast (b.cast d)*(powK Y z*powK Z s)))) 1 _ at root
    dsimp only [T];rw [C.mul]
    letI : Std.Associative (fun x y:Poly R=>x*y):=⟨mul_assoc⟩
    letI : Std.Commutative (fun x y:Poly R=>x*y):=⟨mul_comm⟩
    have rel (a b l y z h k X Z : Poly R) :
        y*(h*a*X)-z*(k*(l*b)*Z)=h*(a*(y*X))-l*(k*(b*(z*Z))) := by congr 1 <;> ac_rfl
    rw [rel];exact root

omit [CutoffRing K] hp size hq in
theorem double_le_of_distinct_powers {p v u : Nat} (hp : 1<p) (vp : ∃j,v=p^j) (up : ∃j,u=p^j) (lt : v<u) : 2*v≤u := by
  obtain ⟨j,rfl⟩:=vp;obtain ⟨i,rfl⟩:=up
  have ji : j<i:=Nat.lt_of_not_ge (fun ge=>Nat.not_lt.mpr (Nat.pow_le_pow_right (by omega) ge) lt)
  have le:=Nat.pow_le_pow_right (show 0<p by omega) (show j+1≤i by omega)
  rw [Nat.pow_succ'] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2≤p by omega)) le

include one hd in
/-- Matched terminal scale is a theorem for any two actual canonical
residuals of equal weight that lie on the strict difference period line. -/
theorem canonical_terminal_scale {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (lam : K) (nz : lam≠0) (wt : a+1+(B*q₀^r-g)=b+1+(C*q₀^s-h))
    (per : Analytic.Jets.PeriodLine q₀ (a+1+(B*q₀^r-g))
      (strictResidual A (a+1) (b+1) (word q₀ B g r) (word q₀ C h s) lam)) : B*q₀^r=C*q₀^s := by
  let q:=q₀
  let V:=B*q^r
  let W:=C*q^s
  have facts {B g : Nat} (hg : ∃j,g=p^j) (k r : Nat) (bg : B=q^(k+1)*g) :
      (∃j,B*q^r=p^j) ∧ 2*g≤B*q^r := by
    obtain ⟨j,gj⟩:=hg
    have rad : B=p^(f*(k+1)+j):=by rw [bg,gj,show q=p^f from size,Nat.pow_add p (f*(k+1)) j,Nat.pow_mul]
    have q2 : 2≤q:=hq
    refine ⟨⟨f*(k+1)+j+f*r,by rw [rad,show q=p^f from size,Nat.pow_add p (f*(k+1)+j) (f*r),Nat.pow_mul]⟩,?_⟩
    apply Nat.le_trans (Nat.mul_le_mul_right g q2)
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right B (Nat.pow_pos (by omega)))
    rw [bg,Nat.pow_succ,Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have v:=facts hg k r bg;have w:=facts hh l s ch
  obtain ⟨P,rp⟩:=canonical_numerator one hd A hp size hq hg k bg r
  obtain ⟨Q,rq⟩:=canonical_numerator one hd A hp size hq hh l ch s
  have S (i : Nat) : powK (-1:K) i≠0 := by
    have neg : (-1:K)≠0:=by intro z;exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg z).trans neg_zero))
    induction i with
    | zero=>exact one
    | succ i ih=>exact hd _ _ neg ih
  have choices:=monomial_order_alternatives one hd A hp size hq a b _ _ lam _ _ nz (S _) (S _) P Q rp rq
    (by simp [word]) (by simp [word]) wt per (canonical_model one hd A hp size hq hg k bg gb r P rp)
    (canonical_model one hd A hp size hq hh l ch hc s Q rq)
  rcases choices with yes|⟨wv,ww⟩
  · exact yes
  · change a+1+(V-g)=b+1+(W-h) at wt
    change a+1+(V-g)≤V at wv;change a+1+(V-g)≤W at ww
    change (∃j,V=p^j) ∧ 2*g≤V at v
    change (∃j,W=p^j) ∧ 2*h≤W at w
    by_cases e:V=W
    · exact e
    by_cases lt:V<W
    · have :=double_le_of_distinct_powers hp.1 v.1 w.1 lt;omega
    · have :=double_le_of_distinct_powers hp.1 w.1 v.1 (by omega);omega

include one hd in
/-- Unequal depth comparison without prescribing the terminal scale.
The only index restriction beyond the canonical families concerns the
adjacent-depth endpoint in small or even characteristic. -/
theorem deeper_canonical_of_period {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (rs : r<s) (large : 2<q₀) (adj : s=r+1 → a+1≤C ∨ (3≤p ∧ (3<q₀ ∨ a+1≠2*C)))
    (lam : K) (nz : lam≠0) (wt : a+1+(B*q₀^r-g)=b+1+(C*q₀^s-h))
    (per : Analytic.Jets.PeriodLine q₀ (a+1+(B*q₀^r-g)) (strictResidual A (a+1) (b+1) (word q₀ B g r) (word q₀ C h s) lam))
    (P : Word) : ¬Linked (zeta A) (P++(a+1)::word q₀ B g r) (P++(b+1)::word q₀ C h s) := by
  let q:=q₀
  have scale:=canonical_terminal_scale one hd A hp size hq hg hh k l r s a b bg ch gb hc lam nz wt per
  have changeScale (d : Nat) (len : s=d+r) : B=C*q^d := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n:=r) (by omega:0<q₀))
    change B*q₀^r=C*q₀^d*q₀^r
    rw [Nat.mul_assoc,←Nat.pow_add,←len];exact scale
  rw [←scale] at wt
  by_cases adjac : s=r+1
  · have eB:=changeScale 1 (by omega)
    rw [Nat.pow_one,Nat.mul_comm] at eB
    have range:=adj adjac
    change B=q₀*C at eB
    rw [eB] at bg gb wt per ⊢;rw [adjac] at per ⊢
    exact canonical_adjacent_of_period one hd A hp size hq hg hh k l r bg ch gb hc large (by omega) (by omega) lam nz range wt per P
  · let m:=s-(r+2)
    have len : s=m+(r+2):=by dsimp[m];omega
    have eB:=changeScale (m+2) (by omega)
    rw [len] at per ⊢
    exact canonical_gap_of_period one hd A hp size hq hg hh k l r m bg ch gb hc eB large lam nz wt per P

include one hd in
/-- Over odd fields with q>3, distinct depths of two canonical tails
separate the actual unprefixed words at every common weight. -/
theorem odd_deeper_no_prefix {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (rs : r<s) (pq : 3≤p) (large : 3<q₀)
    (wt : a+1+(B*q₀^r-g)=b+1+(C*q₀^s-h)) (lam : K) (nz : lam≠0) :
    zeta A ((a+1)::word q₀ B g r)≠scale lam (zeta A ((b+1)::word q₀ C h s)) := by
  intro eq
  let U:=word q₀ B g r
  let V:=word q₀ C h s
  have pr : Analytic.Jets.PeriodLine q₀ (a+1+(B*q₀^r-g)) (strictResidual A (a+1) (b+1) U V lam) := by
    apply Or.inl;unfold strictResidual
    have v (x : Series K):scale lam x=Lift lam*x :=by apply Series.ext;funext n;rw [lift_coeff];rfl
    rw [show zeta A ((a+1)::U)=_ from eq,v,sub_eq_add_neg,add_neg]
  exact deeper_canonical_of_period one hd A hp size hq hg hh k l r s a b bg ch gb hc rs (by omega)
    (fun _=>Or.inr ⟨pq,Or.inl large⟩) lam nz wt pr []
    (linked_prefixed A (P:=[]) nz (by intro x hx;simp at hx) (by omega) (by omega)
      (canonical_positive hq gb _) (canonical_positive hq hc _) eq)

end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts CarlitzCanonical ThakurGauss
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
local notation "q₀" => C.A.elems.length

/-- Actual prefixed canonical MZVs of distinct tail depths, with neither
weight equality, terminal-scale matching nor any jet supplied as input. -/
theorem deeper_canonical_separation {B D g h' : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h'=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : D=q₀^(l+1)*h') (gb : g<B) (hc : h'<D)
    (rs : r<s) (large : 2<q₀) (adj : s=r+1 → a+1≤D ∨ (3≤p ∧ (3<q₀ ∨ a+1≠2*D)))
    (P : Word) (pp : Positive P) (lam : K) (nz : lam≠0) :
    zeta C.A (P++(a+1)::word q₀ B g r)≠scale lam (zeta C.A (P++(b+1)::word q₀ D h' s)) := by
  intro eq
  let U:=word q₀ B g r
  let V:=word q₀ D h' s
  have pu:=canonical_positive C.large gb r
  have pv:=canonical_positive C.large hc s
  have linked:=linked_prefixed C.A nz pp (by omega:0<a+1) (by omega:0<b+1) pu pv eq
  have grow:=SheatsExchange.degree_growth C.A hp size C.large C.one C.domain
  have ov:=zeta_order C.A C.one C.domain grow _ linked.1 linked.2.2.1
  have ne : zeta C.A (P++(a+1)::U)≠0:=by intro z;exact ov.2 (congrArg (fun y:Series K=>y.coeff _) z)
  have total:=thakur_weight_of_relation C.A C.one C.domain h linked.2.2.1 linked.2.2.2.1 ne eq
  simp only [WordConvolution.sum_append,List.sum_cons] at total
  have wt : a+1+U.sum=b+1+V.sum :=Nat.add_left_cancel total
  have eu:=canonical_eulerian C.one C.domain C.A hp size C.large hg k bg gb r
  have ev:=canonical_eulerian C.one C.domain C.A hp size C.large hh l ch hc s
  have pr:=C.strict_residual_of_euler hp size h sp zr lr (by omega) (by omega) pu pv pp wt eu ev eq
  have wtU : U.sum=B*q₀^r-g:=canonical_word_sum (by have:=C.large;omega) (Nat.le_of_lt gb) _
  have wtV : V.sum=D*q₀^s-h':=canonical_word_sum (by have:=C.large;omega) (Nat.le_of_lt hc) _
  change Analytic.Jets.PeriodLine q₀ (a+1+U.sum) (strictResidual C.A (a+1) (b+1) U V lam) at pr
  rw [wtU] at pr;rw [wtU,wtV] at wt
  exact deeper_canonical_of_period C.one C.domain C.A hp size C.large hg hh k l r s a b bg ch gb hc rs large adj lam nz wt pr P linked

end MZV.ValueAlgebra.Context
