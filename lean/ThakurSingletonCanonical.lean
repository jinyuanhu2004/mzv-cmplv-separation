import ThakurResidualTerminal
import ThakurDeepPerturbation
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge TerminalLucas
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include one hd hp size hq

theorem singleton_all_euler {C : Nat} (pc : 0<C) :
    ∀u T,[(q₀-1)*C]=u++T→T≠[]→Thakur.Weak.Eulerian A T := by
  intro u T eq ne;cases u with
  | nil=>exact (congrArg (Thakur.Weak.Eulerian A) eq) ▸ EvenSingleton.singleton_eulerian one hd A hp size hq (Nat.mul_pos (by omega) pc) ⟨C,rfl⟩
  | cons j u=>have lt:=congrArg List.length eq;simp only [List.length_cons,List.length_nil,List.length_append] at lt
              have : T.length=0:=by omega
              exact False.elim (ne (List.length_eq_zero_iff.mp this))

theorem canonical_all_euler {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=q₀^(k+1)*g) (gb : g<B) (r : Nat) :
    ∀u T,word q₀ B g r=u++T→T≠[]→Thakur.Weak.Eulerian A T := by
  intro u;induction u generalizing B g k r with
  | nil=>intro T eq _;cases eq;exact canonical_eulerian one hd A hp size hq hg k bg gb r
  | cons x u ih=>
    intro T eq ne;cases r with
    | zero=>
      have sol:=congrArg List.tail eq
      change []=u++T at sol
      have len:=congrArg List.length sol;simp only [List.length_nil,List.length_append] at len
      exact False.elim (ne (List.length_eq_zero_iff.mp (by omega)))
    | succ r=>
      have sol:=congrArg List.tail eq
      change word q₀ (q₀*B) B r=u++T at sol
      obtain ⟨i,ei⟩:=hg
      have pk : ∃j,B=p^j:=⟨f*(k+1)+i,by rw [bg,ei,size,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul]⟩
      exact ih pk 0 (by simp) (by simpa using Nat.mul_lt_mul_of_pos_right hq (by omega:0<B)) r T sol ne

/-- Proportionality after extraction determines the singleton's terminal
scale from the opposing arbitrary positive-depth canonical chain. -/
theorem singleton_canonical_scale {B g C : Nat} (hg : ∃j,g=p^j) (k r a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (r+1)
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    Terminal.terminalOrder p q₀ C=q₀*(q₀^r*B) := by
  dsimp only;intro wt per
  let Q:=q₀^r*B
  let U:=word q₀ B g r
  let W:=word q₀ B g (r+1)
  have snoc : U++[(q₀-1)*Q]=W:=by simp only [U,Q,W,word,List.cons_append,Thakur.FrobeniusDescent.suffix_snoc]
  have pc' : 0<(q₀-1)*C:=Nat.mul_pos (by omega) pc
  have pos : Positive ([]++[(q₀-1)*C]):=by intro x hx;simp only [List.nil_append,List.mem_singleton] at hx;exact hx ▸ pc'
  have wpos:=canonical_positive hq gb (r+1)
  have line:=strict_terminal_equality one hd A hp size hq a b C Q [] U pos (snoc ▸ wpos)
    (singleton_all_euler one hd A hp size hq pc) (snoc ▸ canonical_all_euler one hd A hp size hq hg k bg gb (r+1)) lam nz
    (by simpa only [List.nil_append,List.sum_cons,List.sum_nil,Nat.add_zero,snoc] using wt)
    (by simpa only [List.nil_append,List.sum_cons,List.sum_nil,Nat.add_zero,snoc] using per)
  obtain ⟨i,ei⟩:=hg
  have pq : Q=p^(f*r+(f*(k+1)+i)):=by dsimp[Q];rw [bg,ei,size,Nat.pow_add p (f*r) _,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul,Nat.pow_mul]
  rw [pq,Terminal.terminalOrder_power hp.1 hq] at line
  exact line.trans (congrArg (q₀*·) pq.symm)


/-- A singleton opposite an explicit monomial tail of scale Bq^(r+1)
has head at most Q+B, with Q=Bq^r. This also applies to the exceptional
double after inserting its explicit model and terminal order. -/
theorem singleton_against_monomial_cap {B C h a b x : Nat} (pk : ∃j,B=p^j) (large : 2<q₀)
    (r : Nat) (pc : 0<C) (ph : 0<h) (hv : h≤q₀*(q₀^r*B)) (form : q₀*h+(q₀-1)*x=B)
    (J : Word) (nj : J≠[]) (lam d : K) (nz : lam≠0) (nd : d≠0) (P : Poly R)
    (rep : Represents one hd hq (q₀*(q₀^r*B)-h) (fun n=>cutoff (powerSum A) n J) P)
    (model : Reduction one hd ((dilate θ).cast P.val)
      ((coefficientMap (base one hd)).cast (tailMonomial d (q₀*(q₀^r*B)) x)).val)
    (matchOrder : Terminal.terminalOrder p q₀ C=q₀*(q₀^r*B)) :
    let c:=(q₀-1)*C;let Q:=q₀^r*B
    a+c=b+(q₀*Q-h) →
    Analytic.Jets.PeriodLine q₀ (a+c) (strictResidual A a b [c] J lam) →
    a≤(Q-(q₀-1)*Terminal.lucasMaximum p q₀ C)+B := by
  dsimp only;intro wt per
  let q:=q₀
  let Q:=q^r*B
  let v:=q*Q
  let c:=(q-1)*C
  let D:=Terminal.lucasMaximum p q C
  let g:=Q-(q-1)*D
  have qp : 0<q:=by dsimp[q];omega
  have pc' : 0<c:=Nat.mul_pos (by dsimp[q];omega) pc
  have pos : Positive ([]++[c]):=by intro y hy;simp only [List.nil_append,List.mem_singleton] at hy;exact hy ▸ pc'
  obtain ⟨S,sr,_⟩:=strict_origin one hd A hp size hq [] C pos (singleton_all_euler one hd A hp size hq pc)
  change Represents one hd hq (c+0) (fun n=>cutoff (powerSum A) n [c]) S at sr
  rw [Nat.add_zero] at sr
  obtain ⟨j,ej⟩:=pk
  have qpow : ∃i,Q=p^i:=⟨f*r+j,by dsimp[Q,q];rw [ej,size,Nat.pow_add p (f*r) j,Nat.pow_mul]⟩
  obtain ⟨pg,gq,cw,id,sm⟩:=singleton_matched one hd A hp size hq C Q pc qpow large matchOrder S sr
  change 0<g at pg;change g≤Q at gq;change c=v-g at cw
  change a≤g+B
  by_cases small:a≤g
  · omega
  let t:=a-g
  have t1 : t+g=a:=by dsimp[t];omega
  have qv : Q≤v:=Nat.le_mul_of_pos_left _ qp
  change a+c=b+(v-h) at wt;change h≤v at hv
  have t2 : t+h=b:=by dsimp[t];omega
  have w : v+t=a+c:=by dsimp[t];omega
  have cap:=monomial_tail_cap one hd A hp size hq ⟨j,ej⟩ pg ph (v:=v) (t:=t) (k:=r) (r:=q*D) (s:=x)
    (by change q*g+(q-1)*(q*D)=B*q^(r+1);rw [id,Nat.pow_succ];dsimp only [Q,q];ac_rfl)
    form [c] J (by simp) nj (Nat.le_trans gq qv) hv lam (powK (-1:K) (C-q*D)) d nz
    (by
      have sign : (-1:K)≠0:=by intro eq;exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg eq).trans neg_zero))
      generalize C-q*D=n;induction n with
      | zero=>exact one
      | succ n ih=>exact hd _ _ sign ih) nd S P (cw ▸ sr) rep sm model
    (by rw [w,t1,t2];exact per)
  omega

theorem singleton_canonical_cap_sharp {B g C : Nat} (hg : ∃j,g=p^j) (k r a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (r+1)
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    a+1≤(q₀^r*B-(q₀-1)*Terminal.lucasMaximum p q₀ C)+B := by
  dsimp only;intro wt per
  have matchOrder:=singleton_canonical_scale one hd A hp size hq hg k r a b bg gb pc lam nz wt per
  let q:=q₀
  let v:=B*q^(r+1)
  let Q:=q^r*B
  have vl : v=q*Q:=by dsimp[v,Q];rw [Nat.pow_succ];ac_rfl
  have qb : B≤v:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp[q];omega))
  have gs : g≤q*Q:=vl ▸ Nat.le_trans (Nat.le_of_lt gb) qb
  obtain ⟨i,ei⟩:=hg
  have hg : ∃j,g=p^j:=⟨i,ei⟩
  have pb : ∃j,B=p^j:=⟨f*(k+1)+i,by rw [bg,ei,size,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul]⟩
  have pg : 0<g:=ei ▸ Nat.pow_pos (by have:=hp.1;omega)
  have head : q*g+(q-1)*(g*ellDegree q k)=B:=by
    rw [show (q-1)*(g*ellDegree q k)=(q-1)*ellDegree q k*g by ac_rfl,←Nat.add_mul,Nat.add_comm q,CarlitzInterpolation.ell_cost hq,bg,Nat.pow_succ']
  have weight:=canonical_word_sum (by omega:0<q₀) (Nat.le_of_lt gb) (r+1)
  obtain ⟨P,rp⟩:=canonical_numerator one hd A hp size hq hg k bg (r+1)
  have model:=canonical_model one hd A hp size hq hg k bg gb (r+1) P rp
  have signN (m:Nat) : powK (-1:K) m≠0 :=by
    have ng : (-1:K)≠0:=by intro eq;exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg eq).trans neg_zero))
    induction m with
    | zero=>exact one
    | succ m ih=>exact hd _ _ ng ih
  change B*q₀^(r+1)=q₀*(q₀^r*B) at vl
  rw [weight,vl] at wt
  rw [vl] at rp model
  exact singleton_against_monomial_cap one hd A hp size hq pb large r pc pg gs head _ (by simp [word]) lam _ nz
    (signN _) P rp model matchOrder wt per


theorem singleton_canonical_cap {B g C : Nat} (hg : ∃j,g=p^j) (k r a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (r+1)
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    a+1≤q₀^r*B+B := by
  dsimp only;intro wt per
  exact Nat.le_trans (singleton_canonical_cap_sharp one hd A hp size hq hg k r a b bg gb pc large lam nz wt per)
    (Nat.add_le_add_right (Nat.sub_le ..) _)

theorem longer_stair_exclusion {P I J : Word} (gap : I.length<J.length)
    (stairgap : minChainOrder (degreeOrder A one hd) I<minChainOrder (degreeOrder A one hd) J) :
    ¬Linked (zeta A) (P++I) (P++J) := by
  intro rel
  have pp : Positive P:=fun x hx=>rel.2.2.1 x (List.mem_append_left _ hx)
  have grow:=SheatsExchange.degree_growth A hp size hq one hd
  have lt:=prepend_order _ grow P I J pp gap stairgap
  have oi:=zeta_order A one hd grow _ rel.1 rel.2.2.1
  have oj:=zeta_order A one hd grow _ rel.2.1 rel.2.2.2.1
  apply Nat.ne_of_lt lt
  rcases rel.2.2.2.2 with ⟨_,nz,eq⟩|⟨_,nz,eq⟩
  · exact order_eq_of_scaled hd nz oi oj eq
  · exact (order_eq_of_scaled hd nz oj oi eq).symm

/-- Any even singleton against a canonical tail at least two entries
longer is excluded at every common prefix after strict period extraction. -/
theorem singleton_canonical_gap {B g C : Nat} (hg : ∃j,g=p^j) (k m a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (m+2)
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    ∀P,¬Linked (zeta A) (P++[a+1,c]) (P++(b+1)::W) := by
  dsimp only;intro wt per P
  let q:=q₀
  let L:=q^m*B
  let v:=B*q^(m+2)
  let c:=(q-1)*C
  let W:=word q B g (m+2)
  let nu:=degreeOrder A one hd
  have qp : 0<q:=by dsimp[q];omega
  have cap:=singleton_canonical_cap one hd A hp size hq hg k (m+1) a b bg gb pc large lam nz wt per
  have bL : B≤L:=Nat.le_mul_of_pos_left _ (Nat.pow_pos qp)
  have lim : a+1≤(q+1)*L:=by
    change a+1≤q^(m+1)*B+B at cap
    rw [Nat.pow_succ',Nat.mul_assoc] at cap
    change a+1≤q*L+B at cap
    rw [Nat.add_mul,Nat.one_mul];omega
  have pv : v=q*(q*(q^m*B)):=by dsimp[v];rw [Nat.pow_succ,Nat.pow_succ];ac_rfl
  have gg:=stair_gap large (by omega:0<B) 0 m pv
  simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,stair] at gg
  have fp : 0<f:=by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
  have minim : GeneralGrowth.FiniteUniqueMinimum p q₀:=size ▸ SheatsExchange.finite_unique_minimum hp.1 fp
  have cap':=Nat.le_trans (head_bound one hd A hp size hq minim (by omega:0<a+1) (by decide:0<1)) (Nat.mul_le_mul_left _ lim)
  have op:=canonical_stair one hd A hp size hq hg ⟨k+1,bg⟩ gb (m+2)
  have pc' : 0<c:=Nat.mul_pos (by dsimp[q];omega) pc
  apply longer_stair_exclusion one hd A hp size hq (P:=P) (I:=[a+1,c]) (J:=(b+1)::W)
  · simp only [List.length_cons,List.length_nil,word_length,W];omega
  · change nu (a+1) 1+(nu c 0+0)<nu (b+1) W.length+minChainOrder nu W
    rw [show nu c 0=0 from degreeOrder_zero A one hd pc',op]
    change nu (a+1) 1+0<nu (b+1) W.length+stair q (B*q^(m+2)) B (m+2)
    change ellDegree q 1*((q+1)*L)+0<stair q (B*q^(m+2)) B (m+2) at gg
    change nu (a+1) 1≤ellDegree q 1*((q+1)*L) at cap'
    omega


/-- For a singleton opposite a double, any first-degree head bound at or
below the longer tail staircase separates the values after every prefix. -/
theorem singleton_double_stair {a b c L : Nat} (pc : 0<c) (pb : 0<b) (J : Word) (len : J.length=2)
    (value : minChainOrder (degreeOrder A one hd) J=L) (low : degreeOrder A one hd a 1≤L) (P : Word) :
    ¬Linked (zeta A) (P++[a,c]) (P++b::J) := by
  let v:=degreeOrder A one hd
  have high:=SheatsExchange.degree_growth A hp size hq one hd b pb 0 2 (by decide)
  rw [degreeOrder_zero A one hd pb] at high
  apply longer_stair_exclusion one hd A hp size hq (I:=[a,c]) (J:=b::J)
  · simp [len]
  · change v a 1+(v c 0+0)<v b J.length+minChainOrder v J
    rw [show v c 0=0 from degreeOrder_zero A one hd pc,len,value]
    change v a 1≤L at low;change 0<v b 2 at high;omega

/-- If the singleton against a canonical double reaches the maximal
head 2B, its Lucas maximum must vanish, so the singleton is itself a
canonical word. This argument works in every characteristic. -/
theorem singleton_canonical_endpoint {B g C : Nat} (hg : ∃j,g=p^j) (k a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (endpoint : a+1=2*B)
    (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g 1
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    ∀P,Positive P → zeta A (P++[a+1,c])≠scale lam (zeta A (P++(b+1)::W)) := by
  dsimp only;intro wt per P pp
  have cap:=singleton_canonical_cap_sharp one hd A hp size hq hg k 0 a b bg gb pc large lam nz wt per
  have sc:=singleton_canonical_scale one hd A hp size hq hg k 0 a b bg gb pc lam nz wt per
  simp only [Nat.pow_zero,Nat.one_mul] at cap sc
  let q:=q₀
  let D:=Terminal.lucasMaximum p q C
  change a+1≤B-(q-1)*D+B at cap
  have z : (q-1)*D=0:=by omega
  have d0 : D=0:=by rcases Nat.mul_eq_zero.mp z with z|z;exact False.elim (by dsimp[q] at z;omega);exact z
  change q*(C-D)=q*B at sc
  rw [d0,Nat.sub_zero] at sc
  have cb:=Nat.eq_of_mul_eq_mul_left (by dsimp[q];omega:0<q) sc
  subst C
  obtain ⟨i,ei⟩:=hg
  have pb : ∃j,B=p^j:=⟨f*(k+1)+i,by rw [bg,ei,size,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul]⟩
  have hqB : B<q₀*B:=by simpa using Nat.mul_lt_mul_of_pos_right hq (by omega:0<B)
  have id : word q₀ (q₀*B) B 0=[(q₀-1)*B]:=by simp [word,suffix,Nat.sub_mul]
  have sum:=canonical_word_sum (by omega:0<q₀) (Nat.le_of_lt gb) 1
  have w : a+1+(q₀*B*q₀^0-B)=a+1+(q₀-1)*B:=by simp [Nat.sub_mul]
  apply fun eq=>ordered_canonical_pair one hd A hp size hq pb ⟨i,ei⟩ 0 k 0 1 a b (by simp) bg hqB gb
    (Or.inl (by decide)) large lam nz (by rw [w,←sum];exact wt) (by rw [w,id];exact per) P pp (by rw [id];exact eq)

/-- A positive singleton against a canonical double is separated over every
odd-characteristic field of order greater than two. In characteristic two
the same proof applies to every short head at most B. -/
theorem singleton_canonical_adjacent {B g C : Nat} (hg : ∃j,g=p^j) (k a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (range : a+1≤B ∨ 3≤p)
    (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g 1
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    ∀P,Positive P → zeta A (P++[a+1,c])≠scale lam (zeta A (P++(b+1)::W)) := by
  dsimp only;intro wt per P pp eq
  by_cases ep:a+1=2*B
  · exact singleton_canonical_endpoint one hd A hp size hq hg k a b bg gb pc large ep lam nz wt per P pp eq
  let q:=q₀
  let c:=(q-1)*C
  let W:=word q B g 1
  have pv:=canonical_positive hq gb 1
  have pc' : 0<c:=Nat.mul_pos (by dsimp[q];omega) pc
  have pc'' : Positive [c]:=by intro x hx;rw [List.mem_singleton.mp hx];exact pc'
  have lW : W.length=2:=word_length .. 
  have e:=adjacent_heads_even one hd A hp size hq (by omega:0<a+1) (by omega:0<b+1) pc'' pv
    (fun x hx=>List.mem_singleton.mp hx ▸ Nat.dvd_mul_right (q-1) C) (canonical_even_entries hq k bg 1)
    lW (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) nz
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per)
  have cap:=singleton_canonical_cap one hd A hp size hq hg k 0 a b bg gb pc large lam nz wt per
  simp only [Nat.pow_zero,Nat.one_mul] at cap
  obtain ⟨i,ei⟩:=hg
  have pb : ∃j,B=p^j:=⟨f*(k+1)+i,by rw [bg,ei,size,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul]⟩
  have pf : 0<f:=by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
  have minim : GeneralGrowth.FiniteUniqueMinimum p q₀:=size ▸ SheatsExchange.finite_unique_minimum hp.1 pf
  have le : 2*B≤(q₀-1)*B:=Nat.mul_le_mul_right _ (by omega)
  have first:=small_first one hd A hp size hq minim pb (by omega:0<a+1) e.1
    (range.imp_right (fun h=>⟨h,by omega⟩)) (by omega)
  have so:=canonical_stair one hd A hp size hq ⟨i,ei⟩ ⟨k+1,bg⟩ gb 1
  have value : minChainOrder (degreeOrder A one hd) W=(q₀-1)*B := by
    rw [so];simp [stair,Nat.sub_mul,Nat.mul_sub,Nat.mul_comm]
  exact singleton_double_stair one hd A hp size hq pc' (by omega:0<b+1) W lW value first P
    (linked_prefixed A nz pp (by omega) (by omega) pc'' pv eq)


theorem singleton_canonical_of_period {B g C : Nat} (hg : ∃j,g=p^j) (k r a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (range : r=0→a+1≤B ∨ 3≤p)
    (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (r+1)
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    ∀P,Positive P → zeta A (P++[a+1,c])≠scale lam (zeta A (P++(b+1)::W)) := by
  dsimp only;intro wt per P pp eq
  cases r with
  | zero=>exact singleton_canonical_adjacent one hd A hp size hq hg k a b bg gb pc large (range rfl) lam nz wt per P pp eq
  | succ r=>
    have sc : Positive [(q₀-1)*C]:=by intro i hi;rw [List.mem_singleton.mp hi];exact Nat.mul_pos (by omega) pc
    exact singleton_canonical_gap one hd A hp size hq hg k r a b bg gb pc large lam nz wt per P
      (linked_prefixed A nz pp (by omega) (by omega) sc (canonical_positive hq gb _) eq)

/-- Equal-weight singleton against any deeper canonical tail, unconditionally
over all odd finite fields q>2 (and the stated even-field range). -/
theorem singleton_canonical_no_prefix {B g C : Nat} (hg : ∃j,g=p^j) (k r a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (range : r=0→a+1≤B ∨ 3≤p)
    (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (r+1)
    a+1+c=b+1+W.sum → zeta A [a+1,c]≠scale lam (zeta A ((b+1)::W)) := by
  dsimp only;intro wt eq
  apply singleton_canonical_of_period one hd A hp size hq hg k r a b bg gb pc large range lam nz wt _ [] (by intro y hy;simp at hy) eq
  apply Or.inl;unfold strictResidual
  have l (x:Series K):scale lam x=Lift lam*x:=by apply Series.ext;funext i;rw [lift_coeff];rfl
  rw [eq,l,sub_eq_add_neg,add_neg]

end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts CarlitzCanonical ThakurGauss
variable {K : Type u} [CutoffRing K] (S : Context K) {p f : Nat} (hp : PrimeBase p) (size : S.A.elems.length=p^f)
    (h : S.Direct) (sp : S.SmallSpan) (zr : (S.mzv hp size).preserves h) (lr : S.carlitz.preserves h)
include hp size h sp zr lr
local notation "q₀" => S.A.elems.length

/-- The singleton versus deeper canonical comparison with an arbitrary
common prefix. Weight equality and the strict period are both derived. -/
theorem singleton_canonical_separation {B g C : Nat} (hg : ∃j,g=p^j) (k r a b : Nat)
    (bg : B=q₀^(k+1)*g) (gb : g<B) (pc : 0<C) (large : 2<q₀) (range : r=0→a+1≤B ∨ 3≤p)
    (lam : K) (nz : lam≠0) (P : Word) (pp : Positive P) :
    let c:=(q₀-1)*C;let W:=word q₀ B g (r+1)
    zeta S.A (P++[a+1,c])≠scale lam (zeta S.A (P++(b+1)::W)) := by
  dsimp only;intro eq
  let c:=(q₀-1)*C
  let W:=word q₀ B g (r+1)
  have cp : 0<c:=Nat.mul_pos (by omega) pc
  have pu : Positive [c]:= by intro i hi;rw [List.mem_singleton.mp hi];exact cp
  have pv:=canonical_positive S.large gb (r+1)
  have link:=linked_prefixed S.A nz pp (by omega:0<a+1) (by omega:0<b+1) pu pv eq
  have order:=zeta_order S.A S.one S.domain (SheatsExchange.degree_growth S.A hp size S.large S.one S.domain) _ link.1 link.2.2.1
  have ne : zeta S.A (P++[a+1,c])≠0:=by intro z;exact order.2 (congrArg (fun y:Series K=>y.coeff _) z)
  have total:=thakur_weight_of_relation S.A S.one S.domain h link.2.2.1 link.2.2.2.1 ne eq
  simp only [WordConvolution.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at total
  have wt : a+1+c=b+1+W.sum:=Nat.add_left_cancel total
  have eu:=EvenSingleton.singleton_eulerian S.one S.domain S.A hp size S.large cp (show q₀-1∣c from ⟨C,rfl⟩)
  have ev:=canonical_eulerian S.one S.domain S.A hp size S.large hg k bg gb (r+1)
  have line:=S.strict_residual_of_euler hp size h sp zr lr (by omega:0<a+1) (by omega:0<b+1) pu pv pp
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) eu ev eq
  exact singleton_canonical_of_period S.one S.domain S.A hp size S.large hg k r a b bg gb pc large range lam nz wt
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using line) P pp eq

end MZV.ValueAlgebra.Context

