import ThakurCanonicalAdjacentFull
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq one hd

/-- A strict difference period and proportionality of the prefixed
canonical words are incompatible in lexicographically increasing depth
and deficit. This includes the singleton-tail case. -/
theorem ordered_canonical_pair {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (ordered : r<s ∨ (r=s ∧ g<h)) (large : 2<q₀)
    (lam : K) (nz : lam≠0) (wt : a+1+(B*q₀^r-g)=b+1+(C*q₀^s-h))
    (per : Analytic.Jets.PeriodLine q₀ (a+1+(B*q₀^r-g))
      (strictResidual A (a+1) (b+1) (word q₀ B g r) (word q₀ C h s) lam))
    (P : Word) (pp : Positive P) :
    zeta A (P++(a+1)::word q₀ B g r)≠scale lam (zeta A (P++(b+1)::word q₀ C h s)) := by
  intro eq
  let q:=q₀
  let U:=word q B g r
  let W:=word q C h s
  have pr : 0<q:=by dsimp[q];omega
  have linked:=linked_prefixed A nz pp (by omega:0<a+1) (by omega:0<b+1) (canonical_positive hq gb _) (canonical_positive hq hc _) eq
  have scale:=canonical_terminal_scale one hd A hp size hq hg hh k l r s a b bg ch gb hc lam nz wt per
  rcases ordered with lt|⟨rs,gh⟩
  · by_cases adj:s=r+1
    · have eB : B=q*C := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n:=r) pr)
        rw [adj,Nat.pow_succ] at scale
        exact scale.trans (by dsimp only [q];ac_rfl)
      change B=q₀*C at eB
      rw [←scale] at wt
      rw [eB] at bg gb wt per linked
      rw [adj] at per linked
      exact canonical_adjacent_complete one hd A hp size hq hg hh k l r a b bg ch gb hc large lam nz wt per P linked
    · exact deeper_canonical_of_period one hd A hp size hq hg hh k l r s a b bg ch gb hc lt large
        (fun bad=>False.elim (adj bad)) lam nz wt per P linked
  · subst s
    have cb : C=B:=(Nat.eq_of_mul_eq_mul_right (Nat.pow_pos pr) scale).symm
    rw [cb] at ch hc wt per eq linked
    let V:=B*q^r
    have bv : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos pr)
    change a+1+(V-g)=b+1+(V-h) at wt
    have pair : b+1+g=a+1+h:=by omega
    by_cases rr:r=0
    · subst r
      have fpos : 0<f:=by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
      obtain ⟨n,ord,gap⟩:=finite_field_uniform_packet A hp fpos size one hd (by omega:0<a+1) (by omega:0<b+1) (by omega) lam nz
      exact double_ne_after_prefix_of_packet A hd P pp (by omega:0<a+1) (by omega:0<b+1) lam ord gap _
        (fun x hx d=>degreeOrder_spec A one hd (pp x hx) d) (fun x hx=>SheatsExchange.degree_growth A hp size hq one hd x (pp x hx)) eq
    · by_cases ag : a+1≤g
      · exact equal_depth_nonpositive one hd A hp size hq hg hh gh hc ⟨k+1,bg⟩ ⟨l+1,ch⟩ (by omega) ag pair P r linked
      · let t:=a+1-g
        have ht : 0<t:=by dsimp[t];omega
        have ha : a+1=t+g:=by dsimp[t];omega
        have hb : b+1=t+h:=by omega
        have w : a+1+(V-g)=V+t:=by omega
        have pp' : Analytic.Jets.PeriodLine q₀ (B*q₀^r+t) _:=w ▸ per
        exact positive_of_strict_period one hd A hp size large hg hh k l bg ch gh hc r a b (by omega) ha hb ht lam nz P pp pp' eq

omit hp size in
theorem scaled_reverse {x y : Series K} {c : K} (nz : c≠0) (rel : x=scale c y) :
    ∃d:K,d≠0 ∧ y=scale d x := by
  let d:=powK c (q₀-2)
  have unit : d*c=1 := by rw [mul_comm];change powK c ((q₀-2)+1)=1;rw [show q₀-2+1=q₀-1 by omega];exact fermat A one hd nz
  refine ⟨d,fun z=>one (by rw [z,zero_mul] at unit;exact unit.symm),?_⟩
  apply Series.ext;funext i
  rw [rel];change y.coeff i=d*(c*y.coeff i)
  rw [←mul_assoc,unit,one_mul]

def StrictExtraction (A : Alphabet K) (P I J : Word) (a b : Nat) : Prop :=
  ∀c : K,c≠0→zeta A (P++a::I)=scale c (zeta A (P++b::J)) →
    Analytic.Jets.PeriodLine A.elems.length (a+I.sum) (strictResidual A a b I J c)

/-- Full assertion for two canonical tails at any depths from strict
period extraction in the two orientations; grading supplies the common
weight, and every local comparison is proved above. -/
theorem canonical_pair {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (large : 2<q₀) (P : Word) (pp : Positive P) (lam : K) (nz : lam≠0) :
    let I:=word q₀ B g r;let J:=word q₀ C h s
    a+1+I.sum=b+1+J.sum → StrictExtraction A P I J (a+1) (b+1) → StrictExtraction A P J I (b+1) (a+1) →
    zeta A (P++(a+1)::I)=scale lam (zeta A (P++(b+1)::J)) →
    ((a+1)::I)=(b+1)::J ∧ lam=1 := by
  dsimp only;intro wt forward back eq
  have si:=(canonical_word_sum (by omega:0<q₀) (Nat.le_of_lt gb) r)
  have sj:=(canonical_word_sum (by omega:0<q₀) (Nat.le_of_lt hc) s)
  rw [si,sj] at wt
  have first:=forward lam nz eq
  rw [si] at first
  by_cases lt:r<s ∨ (r=s ∧ g<h)
  · exact False.elim (ordered_canonical_pair one hd A hp size hq hg hh k l r s a b bg ch gb hc lt large lam nz wt first P pp eq)
  by_cases rt:s<r ∨ (s=r ∧ h<g)
  · obtain ⟨d,nd,rev⟩:=scaled_reverse one hd A hq nz eq
    have second:=back d nd rev
    rw [sj] at second
    exact False.elim (ordered_canonical_pair one hd A hp size hq hh hg l k s r b a ch bg hc gb rt large d nd wt.symm second P pp rev)
  have rs : r=s:=by omega
  have gh : g=h:=by omega
  have scale:=canonical_terminal_scale one hd A hp size hq hg hh k l r s a b bg ch gb hc lam nz wt first
  subst s;subst h
  have bc:=Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega:0<q₀)) scale
  rw [←bc] at wt eq ⊢
  have ab:a=b:=by omega
  subst b
  let I:=word q₀ B g r
  have linked:=linked_prefixed A nz pp (by omega:0<a+1) (by omega:0<a+1) (canonical_positive hq gb _) (canonical_positive hq gb _) eq
  have o:=zeta_order A one hd (SheatsExchange.degree_growth A hp size hq one hd) _ linked.1 linked.2.2.1
  exact ⟨rfl,scalar_eq_one_of_self_scale A _ lam _ hd o.2 eq⟩

include one hd in
/-- Unconditional separation for any two unprefixed canonical-headed
residuals of the same weight over any finite field of size above two. -/
theorem canonical_pair_no_prefix {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : C=q₀^(l+1)*h) (gb : g<B) (hc : h<C)
    (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let I:=word q₀ B g r;let J:=word q₀ C h s
    a+1+I.sum=b+1+J.sum →
    (zeta A ((a+1)::I)=scale lam (zeta A ((b+1)::J)) ↔ ((a+1)::I)=(b+1)::J ∧ lam=1) := by
  dsimp only;intro wt
  have ex (I J : Word) (a b : Nat) : StrictExtraction A [] I J a b := by
    intro c _ e;apply Or.inl
    change zeta A (a::I)=scale c (zeta A (b::J)) at e
    change zeta A (a::I)-Lift c*zeta A (b::J)=0
    have scl (v:Series K):scale c v=Lift c*v:=by apply Series.ext;funext n;rw [lift_coeff];rfl
    rw [e,scl,sub_eq_add_neg,add_neg]
  refine ⟨canonical_pair one hd A hp size hq hg hh k l r s a b bg ch gb hc large [] (by intro x hx;simp at hx) lam nz wt (ex _ _ _ _) (ex _ _ _ _),?_⟩
  rintro ⟨rw1,rfl⟩;rw [rw1]
  apply Series.ext;funext i;exact (one_mul _).symm

end MZV.ThakurGauss
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts CarlitzCanonical ThakurGauss
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
local notation "q₀" => C.A.elems.length

/-- Rigidity of the full prefixed Thakur words whenever the two tails
after the designated heads are canonical Eulerian words, over any field
of order greater than two. -/
theorem canonical_pair_separation {B D g h' : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h'=p^j)
    (k l r s a b : Nat) (bg : B=q₀^(k+1)*g) (ch : D=q₀^(l+1)*h') (gb : g<B) (hc : h'<D)
    (large : 2<q₀) (P : Word) (pp : Positive P) (lam : K) (nz : lam≠0) :
    let I:=word q₀ B g r;let J:=word q₀ D h' s
    zeta C.A (P++(a+1)::I)=scale lam (zeta C.A (P++(b+1)::J)) ↔
      ((a+1)::I)=(b+1)::J ∧ lam=1 := by
  dsimp only
  constructor
  · intro eq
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
    exact canonical_pair C.one C.domain C.A hp size C.large hg hh k l r s a b bg ch gb hc large P pp lam nz wt
      (fun _ _ rel=>C.strict_residual_of_euler hp size h sp zr lr (by omega) (by omega) pu pv pp wt eu ev rel)
      (fun _ _ rel=>C.strict_residual_of_euler hp size h sp zr lr (by omega) (by omega) pv pu pp wt.symm ev eu rel) eq
  · rintro ⟨eq,rfl⟩;rw [eq];apply Series.ext;funext i;exact (mul_comm _ _ |>.trans (mul_one _)).symm

end MZV.ValueAlgebra.Context

