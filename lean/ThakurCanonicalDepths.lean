import ThakurOriginForcing
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "B₀" => base one hd
local notation "C₀" => coefficientMap (base one hd)
local instance : CutoffRing R :=ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq

omit hp size hq in
theorem map_head (k q : Nat) : (C₀).cast (residueHeadPoly q k)=residueHeadPoly q k := by
  rw [residueHeadPoly,map_residueHeadAt,coeff_lin,(base one hd).one];rfl

omit hp size hq in
private theorem map_constant (c : K) :
    (C₀).cast (Polynomial.consts.cast c)=Polynomial.consts.cast ((B₀).cast c) := Subtype.ext (BaseChange.mono _ 0 c)

/-- Strict periods for genuine head-times-tail summands give a polynomial
root at one, for any two supplied constant-field models of the two tails. -/
theorem strict_difference_root (j i : Nat) {t u : Nat} (U V : Word) (c : K) (P Q : Poly R) (M N : Poly K)
    (rp : Represents one hd hq t (fun n=>cutoff (powerSum A) n U) P)
    (rq : Represents one hd hq u (fun n=>cutoff (powerSum A) n V) Q)
    (nu : U≠[]) (nv : V≠[]) (wt : j+1+t=i+1+u)
    (per : Analytic.Jets.PeriodLine q₀ (j+1+t) (strictResidual A (j+1) (i+1) U V c))
    (rm : Reduction one hd ((dilate θ).cast P.val) ((C₀).cast M).val)
    (rn : Reduction one hd ((dilate θ).cast Q.val) ((C₀).cast N).val) :
    HasRoot (residueHeadPoly q₀ j*(C₀).cast M-
      Polynomial.consts.cast ((B₀).cast c)*(residueHeadPoly q₀ i*(C₀).cast N)) 1 (j+1+t) := by
  let F:=headPoly one hd hq j*P-Polynomial.consts.cast ((B₀).cast c)*(headPoly one hd hq i*Q)
  let G:=residueHeadPoly q₀ j*M-Polynomial.consts.cast c*(residueHeadPoly q₀ i*N)
  obtain ⟨gauge,zero⟩:=strict_difference_gauge one hd A hp size hq j i U V c P Q rp rq wt per
  have head (a : Nat) : Reduction one hd ((dilate θ).cast (headPoly one hd hq a).val)
      (residueHeadPoly q₀ a).val := by
    rw [head_val,chart_dilation,residueHeadPoly_val];exact origin_head one hd A hp size hq a
  have const : Reduction one hd (Lift ((B₀).cast c)) (Lift ((B₀).cast c)) := by
    by_cases z:c=0
    · subst c;rw [(base one hd).zero,show Lift (0:R)=0 from constants.zero];exact Reduction.zero one hd
    · exact Reduction.from_eq one hd (chart_monomial one hd (constant_order one hd z) 0)
  have reps := ((head j).mul one hd rm).sub one hd (const.mul one hd ((head i).mul one hd rn))
  have eq : (C₀).cast G=residueHeadPoly q₀ j*(C₀).cast M-Polynomial.consts.cast ((B₀).cast c)*(residueHeadPoly q₀ i*(C₀).cast N) := by
    dsimp only [G];rw [map_sub,(C₀).mul,(C₀).mul,(C₀).mul,map_constant,map_head,map_head]
  rw [←eq];apply forcing_root one hd hq (by omega:0<j+1+t) F G gauge (zero nu nv)
  rw [eq]
  change Reduction one hd ((dilate θ).cast ((headPoly one hd hq j).val*P.val-
    Lift ((B₀).cast c)*((headPoly one hd hq i).val*Q.val))) _
  rw [map_sub,(dilate θ).mul,(dilate θ).mul,(dilate θ).mul,dilate_lift];exact reps

def tailMonomial {T : Type v} [CutoffRing T] (c : T) (v e : Nat) : Poly T :=
    Polynomial.consts.cast c*(powK (lin 1) v*powK Polynomial.Z e)

omit hp size hq in
theorem mapped_tail (c : K) (v e : Nat) : (C₀).cast (tailMonomial c v e)=tailMonomial ((B₀).cast c) v e := by
  rw [tailMonomial,(C₀).mul,(C₀).mul,(C₀).pow,(C₀).pow,coeff_lin,(base one hd).one,
    map_constant,coefficientMap_Z];rfl

/-- The canonical origin monomial as an explicit polynomial over the
constant field, as required by the strict-period root theorem. -/
theorem canonical_model {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=q₀^(k+1)*g)
    (gb : g<B) (r : Nat) (P : Poly R)
    (rp : Represents one hd hq (B*q₀^r-g) (fun n=>cutoff (powerSum A) n (word q₀ B g r)) P) :
    Reduction one hd ((dilate θ).cast P.val)
      ((C₀).cast (tailMonomial (powK (-1:K) (r+1)) (B*q₀^r) (g*ellDegree q₀ k))).val := by
  let q:=q₀
  let v:=B*q^r
  have vp : ∃i,v=p^i := by
    obtain ⟨s,eq⟩:=hg
    exact ⟨f*(k+1)+s+f*r,by dsimp only [v,q];rw [bg,eq,size,Nat.pow_add p (f*(k+1)+s) (f*r),Nat.pow_add p (f*(k+1)) s,Nat.pow_mul,Nat.pow_mul]⟩
  have ch:=scalar_characteristic one hd (characteristic_of_prime_power A one hd hp size)
  have frob : Frobenius (Series R) p:=⟨hp.1,FieldFrobenius.pow_add_prime hp.1
    (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain (ambient_domain one hd))⟩
  have fr : powK (1-X 1 : Series R) v=1-X v := by
    obtain ⟨s,e⟩:=vp;rw [e,←iterate_power,iter_sub frob,iterate_one,iterate_power,Xpow,Nat.one_mul]
  rw [mapped_tail,(base one hd).pow,(base one hd).neg,(base one hd).one]
  change Reduction one hd ((dilate θ).cast P.val) (Lift (powK (-1:R) (r+1))*
    (Polynomial.incl.cast (powK (lin (1:R)) v)*Polynomial.incl.cast (powK Polynomial.Z (g*ellDegree q k))))
  rw [Polynomial.incl.pow,Polynomial.incl.pow,show Polynomial.incl.cast (lin (1:R))=1-X 1 from rfl,
    show Polynomial.incl.cast (Polynomial.Z:Poly R)=X 1 from rfl,Xpow,Nat.one_mul,fr]
  exact canonical_origin one hd A hp size hq hg k bg gb r P rp

/-- A strict period and two represented monomial tail residues of different
depth scales force the upper bound on the weight excess. -/
theorem monomial_tail_cap_of_positive_heads {B g h k v t r s : Nat} (pp : ∃j,B=p^j) (gp : 0<t+g) (hh : 0<t+h)
    (first : q₀*g+(q₀-1)*r=B*q₀^(k+1)) (second : q₀*h+(q₀-1)*s=B)
    (U V : Word) (nu : U≠[]) (nv : V≠[]) (gv : g≤v) (hv : h≤v)
    (lam c d : K) (nz : lam≠0) (nc : c≠0) (nd : d≠0) (P Q : Poly R)
    (rp : Represents one hd hq (v-g) (fun n=>cutoff (powerSum A) n U) P)
    (rq : Represents one hd hq (v-h) (fun n=>cutoff (powerSum A) n V) Q)
    (rm : Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial c v r)).val)
    (rn : Reduction one hd ((dilate θ).cast Q.val) ((C₀).cast (tailMonomial d v s)).val)
    (per : Analytic.Jets.PeriodLine q₀ (v+t) (strictResidual A (t+g) (t+h) U V lam)) : t≤B := by
  let j:=t+g-1
  let i:=t+h-1
  have ja : j+1=t+g := by dsimp [j];omega
  have ib : i+1=t+h := by dsimp [i];omega
  have jv : j+1+(v-g)=v+t := by omega
  have iw : i+1+(v-h)=v+t := by omega
  have root:=strict_difference_root one hd A hp size hq j i U V lam P Q _ _ rp rq nu nv (jv.trans iw.symm)
    (by rw [jv,ja,ib];exact per) rm rn
  rw [jv,mapped_tail,mapped_tail] at root
  let C:=(B₀).cast c
  let D:=(B₀).cast d
  let L:=(B₀).cast lam
  have sn (a : K) (ne : a≠0) : (B₀).cast a≠0 := fracOrder_nonzero one hd (constant_order one hd ne)
  apply tail_cap_of_positive_heads one hd A hp size hq (v:=v) pp gp hh first second C (L*D) (sn c nc) ((ambient_domain one hd) _ _ (sn _ nz) (sn _ nd))
  letI : Std.Associative (fun a b:Poly R=>a*b):=⟨mul_assoc⟩
  letI : Std.Commutative (fun a b:Poly R=>a*b):=⟨mul_comm⟩
  let y:=powK (lin (1:R)) v
  let Z : Poly R:=Polynomial.Z
  let H : Nat→Poly R:=residueHeadPoly q₀
  let C' : ScalarMap R (Poly R):=Polynomial.consts
  have eq (A B c d l X Y y : Poly R) :
      y*(c*X*A-l*d*Y*B)=A*(c*(y*X))-l*(B*(d*(y*Y))) := by
    rw [mul_sub];congr 1 <;> ac_rfl
  change HasRoot (y*(C'.cast C*powK Z r*H j-C'.cast (L*D)*powK Z s*H i)) 1 (v+t)
  rw [C'.mul,eq];exact root

theorem monomial_tail_cap {B g h k v t r s : Nat} (pp : ∃j,B=p^j) (gp : 0<g) (hh : 0<h)
    (first : q₀*g+(q₀-1)*r=B*q₀^(k+1)) (second : q₀*h+(q₀-1)*s=B)
    (U V : Word) (nu : U≠[]) (nv : V≠[]) (gv : g≤v) (hv : h≤v)
    (lam c d : K) (nz : lam≠0) (nc : c≠0) (nd : d≠0) (P Q : Poly R)
    (rp : Represents one hd hq (v-g) (fun n=>cutoff (powerSum A) n U) P)
    (rq : Represents one hd hq (v-h) (fun n=>cutoff (powerSum A) n V) Q)
    (rm : Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial c v r)).val)
    (rn : Reduction one hd ((dilate θ).cast Q.val) ((C₀).cast (tailMonomial d v s)).val)
    (per : Analytic.Jets.PeriodLine q₀ (v+t) (strictResidual A (t+g) (t+h) U V lam)) : t≤B := by
  exact monomial_tail_cap_of_positive_heads one hd A hp size hq pp (by omega : 0<t+g) (by omega : 0<t+h)
    first second U V nu nv gv hv lam c d nz nc nd P Q rp rq rm rn per

omit [CutoffRing K] hp size hq in
private theorem head_exponent {q : Nat} (hq : 1<q) (g k : Nat) :
    q*g+(q-1)*(g*ellDegree q k)=q^(k+1)*g := by
  rw [show (q-1)*(g*ellDegree q k)=(q-1)*ellDegree q k*g by ac_rfl,
    ←Nat.add_mul,Nat.add_comm q,CarlitzInterpolation.ell_cost hq,Nat.pow_succ']

omit one hd A hp size hq in
private theorem positive_power_sign {T : Type v} [CutoffRing T] (one : (1:T)≠0) (D : DomainLaw T) (r : Nat) : powK (-1:T) r≠0 := by
  have n : (-1:T)≠0 := by
    intro eq;apply one
    exact (negneg (1:T)).symm.trans ((congrArg Neg.neg eq).trans neg_zero)
  induction r with
  | zero=>exact one
  | succ r ih=>exact D _ _ n ih

include one hd in
/-- The cap of the actual unequal-depth canonical comparison, with no
chart, valuation or minimization assumptions in its hypotheses. -/
theorem canonical_tail_cap {B C g h t : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r m : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (depth : B=C*q₀^(m+1)) (lam : K) (nz : lam≠0)
    (per : Analytic.Jets.PeriodLine q₀ (B*q₀^r+t)
      (strictResidual A (t+g) (t+h) (word q₀ B g r) (word q₀ C h (m+1+r)) lam)) : t≤C := by
  let v:=B*q₀^r
  let j:=m+1+r
  have id : C*q₀^j=v := by rw [show v=B*q₀^r from rfl,depth];dsimp [j];rw [Nat.pow_add,Nat.mul_assoc]
  have cp : ∃a,C=p^a := by obtain ⟨i,ei⟩:=hh;exact ⟨f*(l+1)+i,by rw [ch,ei,size,Nat.pow_add p (f*(l+1)) i,Nat.pow_mul]⟩
  have pg : 0<g := by obtain ⟨a,rfl⟩:=hg;exact Nat.pow_pos (by have:=hp.1;omega)
  have ph : 0<h := by obtain ⟨a,rfl⟩:=hh;exact Nat.pow_pos (by have:=hp.1;omega)
  have bV : B≤v:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have cV : C≤v:=id ▸ Nat.le_mul_of_pos_right C (Nat.pow_pos (by omega))
  obtain ⟨P,rp⟩:=canonical_numerator one hd A hp size hq hg k bg r
  obtain ⟨Q,rq⟩:=canonical_numerator one hd A hp size hq hh l ch j
  have lp:=canonical_model one hd A hp size hq hg k bg gb r P rp
  have lq:=canonical_model one hd A hp size hq hh l ch hc j Q rq
  rw [id] at lq rq
  exact monomial_tail_cap one hd A hp size hq cp pg ph
    ((head_exponent hq g k).trans (bg.symm.trans depth)) ((head_exponent hq h l).trans ch.symm)
    (word q₀ B g r) (word q₀ C h j) (by simp [word]) (by simp [word]) (by omega:g≤v) (by omega:h≤v)
    lam _ _ nz (positive_power_sign one hd _) (positive_power_sign one hd _) P Q rp rq lp lq per

omit [CutoffRing K] hp size hq in
private theorem head_under_scale {q B g : Nat} (hq : 1<q) (k : Nat) (h : B=q^(k+1)*g) : q*g≤B := by
  rw [h,Nat.pow_succ,Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

include one hd in
/-- At matching terminal scale, a gap of at least two depths is
impossible for the actual canonical families, after any common prefix,
as soon as their unprefixed difference is on the strict period line. -/
theorem canonical_gap_of_period {B C g h a b : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r m : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (depth : B=C*q₀^(m+2)) (large : 2<q₀) (lam : K) (nz : lam≠0)
    (wt : a+(B*q₀^r-g)=b+(B*q₀^r-h))
    (per : Analytic.Jets.PeriodLine q₀ (a+(B*q₀^r-g))
      (strictResidual A a b (word q₀ B g r) (word q₀ C h (m+(r+2))) lam))
    (U : Word) :
    ¬Linked (zeta A) (U++a::word q₀ B g r) (U++b::word q₀ C h (m+(r+2))) := by
  let q:=q₀
  let V:=B*q^r
  let L:=q^m*C
  have bV : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have cB : C≤B:=depth ▸ Nat.le_mul_of_pos_right C (Nat.pow_pos (by omega))
  have bq : B=q*(q*L) := by rw [depth];dsimp only [L,q];rw [Nat.pow_succ,Nat.pow_succ];ac_rfl
  have gq:=head_under_scale hq k bg
  change q*g≤B at gq;rw [bq] at gq
  have gl: g≤q*L:=Nat.le_of_mul_le_mul_left gq (by dsimp[q];omega)
  have cL : C≤L:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by dsimp[q];omega))
  have bound : a≤(q+1)*L := by
    rw [Nat.add_mul,Nat.one_mul]
    by_cases ag : a≤g
    · omega
    · let t:=a-g
      have ja : t+g=a:=by dsimp[t];omega
      have jb : t+h=b:=by change a+(V-g)=b+(V-h) at wt;omega
      have order : V+t=a+(B*q₀^r-g) :=by change V+t=a+(V-g);omega
      have dt : B=C*q₀^(m+1+1):=depth
      have delta:=canonical_tail_cap one hd A hp size hq hg hh k l r (m+1) bg ch gb hc dt lam nz
        (t:=t) (by rw [show B*q₀^r+t=a+(B*q₀^r-g) from order,ja,jb,show m+1+1+r=m+(r+2) by omega];exact per)
      omega
  have fpos : 0<f := by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
  have min : GeneralGrowth.FiniteUniqueMinimum p q₀:=size ▸ SheatsExchange.finite_unique_minimum hp.1 fpos
  exact depth_gap_two one hd A hp size large min hg hh ⟨k+1,bg⟩ ⟨l+1,ch⟩ gb hc r m bq bound U

omit hp size hq in
theorem linked_prefixed {P I J : Word} {a b : Nat} {c : K} (nz : c≠0)
    (pp : Positive P) (pa : 0<a) (pb : 0<b) (pi : Positive I) (pj : Positive J)
    (eq : zeta A (P++a::I)=scale c (zeta A (P++b::J))) :
    Linked (zeta A) (P++a::I) (P++b::J) := by
  have pos {x : Nat} {T : Word} (px : 0<x) (pt : Positive T) : Positive (P++x::T) := by
    intro y hy;rcases List.mem_append.mp hy with l|r
    · exact pp y l
    · rcases List.mem_cons.mp r with e|e
      · exact e ▸ px
      · exact pt y e
  exact ⟨by simp,by simp,pos pa pi,pos pb pj,Or.inl ⟨c,nz,eq⟩⟩

include one hd in
/-- Unconditional same-weight two-term separation for actual unprefixed
canonical tails at a common top scale and depth gap at least two. -/
theorem canonical_gap_no_prefix {B C g h a b : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r m : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (depth : B=C*q₀^(m+2)) (large : 2<q₀) (pa : 0<a) (pb : 0<b)
    (wt : a+(B*q₀^r-g)=b+(B*q₀^r-h)) (lam : K) (nz : lam≠0) :
    zeta A (a::word q₀ B g r)≠scale lam (zeta A (b::word q₀ C h (m+(r+2)))) := by
  intro eq
  let I:=word q₀ B g r
  let J:=word q₀ C h (m+(r+2))
  have line : Analytic.Jets.PeriodLine q₀ (a+(B*q₀^r-g)) (strictResidual A a b I J lam) := by
    apply Or.inl
    have v (s : Series K) : scale lam s=Lift lam*s := by apply Series.ext;funext n;rw [lift_coeff];rfl
    change zeta A (a::I)-Lift lam*zeta A (b::J)=0
    rw [show zeta A (a::I)=_ from eq,v,sub_eq_add_neg,add_neg]
  exact canonical_gap_of_period one hd A hp size hq hg hh k l r m bg ch gb hc depth large lam nz wt line []
    (linked_prefixed A (P:=[]) nz (by intro x hx;simp at hx) pa pb
      (canonical_positive hq gb _) (canonical_positive hq hc _) eq)


omit [CutoffRing K] hp size hq in
theorem canonical_even_entries {q B g : Nat} (hq : 1<q) (k : Nat) (scale : B=q^(k+1)*g)
    (r : Nat) : ∀i∈word q B g r,q-1∣i := by
  have su (r B : Nat) : ∀i∈suffix q B r,q-1∣i := by
    induction r generalizing B with
    | zero=>intro i hi;simp [suffix] at hi
    | succ r ih=>
      intro i hi
      rcases List.mem_cons.mp hi with e|e
      · rw [e];simpa using power_gap_div hq 1 B
      · exact ih _ _ e
  intro i hi;rcases List.mem_cons.mp hi with e|e
  · rw [e,scale];exact power_gap_div hq (k+1) g
  · exact su r B i e

include one hd in
/-- Adjacent canonical tails in odd characteristic (the ternary endpoint
a=2H excepted), and in characteristic two for a≤H. The even-head
condition and the large-head cap are consequences of the actual period. -/
theorem canonical_adjacent_of_period {H g h a b : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r : Nat) (bg : q₀*H=q₀^(k+1)*g) (ch : H=q₀^(l+1)*h) (gb : g<q₀*H) (hc : h<H)
    (large : 2<q₀) (pa : 0<a) (pb : 0<b) (lam : K) (nz : lam≠0)
    (range : a≤H ∨ (3≤p ∧ (3<q₀ ∨ a≠2*H)))
    (wt : a+(q₀*H*q₀^r-g)=b+(q₀*H*q₀^r-h))
    (per : Analytic.Jets.PeriodLine q₀ (a+(q₀*H*q₀^r-g))
      (strictResidual A a b (word q₀ (q₀*H) g r) (word q₀ H h (r+1)) lam)) (P : Word) :
    ¬Linked (zeta A) (P++a::word q₀ (q₀*H) g r) (P++b::word q₀ H h (r+1)) := by
  let q:=q₀
  let V:=q*H*q^r
  let U:=word q (q*H) g r
  let W:=word q H h (r+1)
  have top : H*q^(r+1)=V:=by dsimp [V];rw [Nat.pow_succ];ac_rfl
  have su : U.sum=V-g:=canonical_word_sum (by omega:0<q₀) (Nat.le_of_lt gb) r
  have sw : W.sum=V-h:=(canonical_word_sum (by omega:0<q₀) (by omega) (r+1)).trans (congrArg (·-h) top)
  have ev:=adjacent_heads_even one hd A hp size hq pa pb (canonical_positive hq gb _) (canonical_positive hq hc _)
    (canonical_even_entries hq k bg r) (canonical_even_entries hq l ch (r+1)) (by simp [word_length])
    (by change a+U.sum=b+W.sum;rw [su,sw];exact wt) nz (by change Analytic.Jets.PeriodLine q (a+U.sum) _;rw [su];exact per)
  have gh : g≤H:=Nat.le_of_mul_le_mul_left (head_under_scale hq k bg) (by omega)
  have hqH : H≤q*H :=Nat.le_mul_of_pos_left _ (by dsimp[q];omega)
  have bV : q*H≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp[q];omega))
  have bd : a≤2*H := by
    by_cases ag:a≤g
    · omega
    · let t:=a-g
      have ja : t+g=a :=by dsimp[t];omega
      have ib : t+h=b :=by change a+(V-g)=b+(V-h) at wt;omega
      have wv : V+t=a+(q₀*H*q₀^r-g) :=by change V+t=a+(V-g);omega
      have dt : q₀*H=H*q₀^(0+1) := by simp [Nat.mul_comm]
      have cap:=canonical_tail_cap one hd A hp size hq hg hh k l r 0 bg ch gb hc dt lam nz (t:=t)
        (by rw [show q₀*H*q₀^r+t=a+(q₀*H*q₀^r-g) from wv,ja,ib,show 0+1+r=r+1 by omega];exact per)
      omega
  have strict : a<(q₀-1)*H := by
    have eh : 2*H≤(q₀-1)*H:=Nat.mul_le_mul_right _ (by omega)
    rcases range with sm|⟨_,big|ne⟩
    · omega
    · exact Nat.lt_of_le_of_lt bd (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    · omega
  exact adjacent_small_head one hd A hp size hq hg hh ⟨k+1,bg⟩ ⟨l+1,ch⟩ gb hc ev.1
    (range.elim Or.inl (fun z=>Or.inr ⟨z.1,bd⟩)) strict r P

end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts CarlitzCanonical ThakurGauss
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
local notation "q₀" => C.A.elems.length

/-- A common prefix is arbitrary, under the four structural coaction
inputs. The comparison at unequal canonical depths is analytic and explicit. -/
theorem canonical_gap_separation {B D g j a b : Nat} (hg : ∃i,g=p^i) (hh : ∃i,j=p^i)
    (k l r m : Nat) (bg : B=q₀^(k+1)*g) (ch : D=q₀^(l+1)*j) (gb : g<B) (hc : j<D)
    (depth : B=D*q₀^(m+2)) (large : 2<q₀) (pa : 0<a) (pb : 0<b)
    (wt : a+(B*q₀^r-g)=b+(B*q₀^r-j)) (lam : K) (nz : lam≠0) (P : Word) (pp : Positive P) :
    zeta C.A (P++a::word q₀ B g r)≠scale lam (zeta C.A (P++b::word q₀ D j (m+(r+2)))) := by
  intro linked
  let V:=B*q₀^r
  let I:=word q₀ B g r
  let J:=word q₀ D j (m+(r+2))
  have hq:=C.large
  have wtI : I.sum=V-g:=canonical_word_sum (by omega) (by omega) _
  have top : D*q₀^(m+(r+2))=V := by
    rw [show V=B*q₀^r from rfl,depth,show m+(r+2)=m+2+r by omega,Nat.pow_add,Nat.mul_assoc]
  have wtJ : J.sum=V-j:= (canonical_word_sum (by omega:0<q₀) (by omega:j≤D) _).trans (congrArg (·-j) top)
  have pi:=canonical_positive hq gb r
  have pj:=canonical_positive hq hc (m+(r+2))
  have ei:=canonical_eulerian C.one C.domain C.A hp size hq hg k bg gb r
  have ej:=canonical_eulerian C.one C.domain C.A hp size hq hh l ch hc (m+(r+2))
  have pr:=C.strict_residual_of_euler hp size h sp zr lr pa pb pi pj pp
    (by change a+I.sum=b+J.sum;rw [wtI,wtJ];exact wt) ei ej linked
  change Analytic.Jets.PeriodLine q₀ (a+I.sum) (strictResidual C.A a b I J lam) at pr
  rw [wtI] at pr
  exact canonical_gap_of_period C.one C.domain C.A hp size hq hg hh k l r m bg ch gb hc depth large lam nz wt pr P
    (linked_prefixed C.A nz pp pa pb pi pj linked)

end MZV.ValueAlgebra.Context


