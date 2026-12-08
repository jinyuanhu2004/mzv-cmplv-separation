import ThakurSingletonDiagonal
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "C₀" => coefficientMap (base one hd)
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length

/-- Common finite arithmetic, staircase, and first-chart data of a canonical
chain and a nondiagonal exceptional double. B is the initial scale and
Bq^r the vanishing order at the first node. -/
structure RegularTail (W : Word) (B g r : Nat) : Prop where
  power : ∃j,B=p^j
  deficit : ∃j,g=p^j
  positive : 0<g
  gap : q₀*g≤B
  length : W.length=r+1
  weight : W.sum=B*q₀^r-g
  even : ∀z∈W,q₀-1∣z
  profile : TerminalProfile A p W (B*q₀^r)
  stair : minChainOrder (degreeOrder A one hd) W=CarlitzCanonical.stair q₀ (B*q₀^r) B r
  chart : ∃x c, ∃P : Poly R,c≠0 ∧ q₀*g+(q₀-1)*x=B ∧
    Represents one hd hq (B*q₀^r-g) (fun n=>cutoff (powerSum A) n W) P ∧
    Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial c (B*q₀^r) x)).val

include hp size hq one hd
theorem canonical_regular {B g : Nat} (hg : ∃j,g=p^j) (k r : Nat) (bg : B=q₀^(k+1)*g) (gb : g<B) :
    RegularTail one hd A (p:=p) hq (word q₀ B g (r+1)) B g (r+1) := by
  obtain ⟨i,ei⟩:=hg
  have hp' : ∃j,g=p^j:=⟨i,ei⟩
  have upper : q₀*g≤B:=by rw [bg,Nat.pow_succ,Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have pro:=canonical_terminal_profile one hd A hp size hq hp' k r bg gb
  rw [show q₀*(q₀^r*B)=B*q₀^(r+1) by rw [Nat.pow_succ];ac_rfl] at pro
  refine ⟨⟨f*(k+1)+i,by rw [bg,ei,size,Nat.pow_add p (f*(k+1)) i,Nat.pow_mul]⟩,hp',
    ei ▸ Nat.pow_pos (by have:=hp.1;omega),upper,word_length ..,canonical_word_sum (by omega) (Nat.le_of_lt gb) _,
    canonical_even_entries hq k bg _,pro,canonical_stair one hd A hp size hq hp' ⟨k+1,bg⟩ gb _,?_⟩
  obtain ⟨P,rp⟩:=canonical_numerator one hd A hp size hq hp' k bg (r+1)
  refine ⟨_,_,P,?_,?_,rp,canonical_model one hd A hp size hq hp' k bg gb _ P rp⟩
  · have nsign (m:Nat) : powK (-1:K) m≠0 :=by
      have ng : (-1:K)≠0:=by intro eq;exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg eq).trans neg_zero))
      induction m with
      | zero=>exact one
      | succ m ih=>exact hd _ _ ng ih
    exact nsign _
  · rw [show (q₀-1)*(g*ellDegree q₀ k)=(q₀-1)*ellDegree q₀ k*g by ac_rfl,←Nat.add_mul,Nat.add_comm q₀,
      CarlitzInterpolation.ell_cost hq,bg,Nat.pow_succ']

theorem exceptional_regular (i j : Nat) :
    let q:=q₀;let e:=q-1;let J:=p^i;let D:=q^(j+1);let B:=q^(j+2)*J
    RegularTail one hd A (p:=p) hq [e*(D*J),(q^(j+1+2)-1-e*D)*J] B J 1 := by
  let q:=q₀;let e:=q-1;let J:=p^i;let D:=q^(j+1);let Q:=q^(j+2);let B:=Q*J
  let a:=e*D;let w:=q*Q-1;let W:=[e*(D*J),(q^(j+1+2)-1-e*D)*J]
  have jp : 0<J:=Nat.pow_pos (by have:=hp.1;omega)
  have qp : 0<q:=by dsimp[q];omega
  have dp : 0<D:=Nat.pow_pos qp
  have qq : 0<Q:=Nat.pow_pos qp
  have ar:=exceptional_arithmetic hq (j+1)
  change Q-D=a ∧ e*a+(Q-1)=w-a ∧ a+(w-a)=w ∧ 0<a ∧ 0<w-a at ar
  have qs : q^(j+1+2)=q*Q:=Nat.pow_succ' ..
  have mc : [a,w-a].map (J*·)=W:=by
    simp only [List.map_cons,List.map_nil,W,qs]
    rw [show J*a=e*(D*J) by dsimp[a];ac_rfl,show J*(w-a)=(q*Q-1-e*D)*J by change J*(w-a)=(w-a)*J;ac_rfl]
  have sum : W.sum=w*J:=by rw [←mc];simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.mul_add,ar.2.2.1,Nat.mul_comm]
  have v : B*q^1=(q*Q)*J:=by dsimp[B];rw [Nat.pow_one];ac_rfl
  have weight : W.sum=B*q^1-J:=by rw [sum,v];dsimp[w];rw [Nat.sub_mul,Nat.one_mul]
  have pr:=exceptional_terminal_profile one hd A hp size hq i j
  change TerminalProfile A p W (q*B) at pr
  rw [show q*B=B*q^1 by rw [Nat.pow_one,Nat.mul_comm]] at pr
  obtain ⟨u,C,eW,_,pos,all⟩:=pr
  have pB : ∃t,B=p^t:=⟨f*(j+2)+i,by dsimp[B,Q,q,J];rw [size,Nat.pow_add p (f*(j+2)) i,Nat.pow_mul]⟩
  have pD : ∃t,D*J=p^t:=⟨f*(j+1)+i,by dsimp[D,J,q];rw [size,Nat.pow_add p (f*(j+1)) i,Nat.pow_mul]⟩
  have via : e∣Q-1:=by simpa only [Nat.mul_one] using power_gap_div hq (j+2) 1
  have ev : ∀x∈W,e∣x:=by
    intro x hx;rw [←mc] at hx;simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h
    · rw [h];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right e D) J
    · rw [h,←ar.2.1];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_add (Nat.dvd_mul_right e a) via) J
  have pc : 0<(q^(j+1+2)-1-e*D)*J:=by rw [qs];exact Nat.mul_pos ar.2.2.2.2 jp
  have sto:=special_double_stair one hd A hp size hq pD pc
  have id : q*(D*J)=B:=by dsimp[B,Q,D];rw [Nat.pow_succ' (m:=q) (n:=j+1),Nat.mul_assoc]
  rw [id] at sto
  have stairV : CarlitzCanonical.stair q (B*q^1) B 1=e*B:=by simp [stair,e,Nat.sub_mul,Nat.mul_comm,Nat.mul_sub]
  have upper : q*J≤B:=by rw [←id,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ dp)
  refine ⟨pB,⟨i,rfl⟩,jp,upper,rfl,weight,ev,?_,sto.trans stairV.symm,?_⟩
  · have pr:=exceptional_terminal_profile one hd A hp size hq i j
    change TerminalProfile A p W (B*q^1);rw [Nat.pow_one,Nat.mul_comm B q];exact pr
  · obtain ⟨P,rp⟩:=strict_cutoffs one hd A hp size hq W pos all
    rw [weight] at rp
    have rep : Represents one hd hq (w*J) (fun n=>cutoff (powerSum A) n ([a,w-a].map (J*·))) P:=by rw [mc,←sum,weight];exact rp
    have model:=(scaled_exceptional_models one hd A hp size hq (j+1) i P rep).1.1
    change Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial (powK ((-1:K)*(powK (-1:K) e*(-1))) J) ((q*Q)*J) (ellDegree q (j+1)*J))).val at model
    rw [←v] at model
    refine ⟨_,_,P,?_,?_,rp,model⟩
    · have powN (b:K) (nb:b≠0) (m:Nat) : powK b m≠0:=by induction m with | zero=>exact one | succ m ih=>exact hd _ _ nb ih
      have ng : (-1:K)≠0:=by intro eq;exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg eq).trans neg_zero))
      exact powN _ (hd _ _ ng (hd _ _ (powN _ ng _) ng)) _
    · change q*J+e*(ellDegree q (j+1)*J)=Q*J
      rw [←Nat.mul_assoc,←Nat.add_mul,Nat.add_comm q,CarlitzInterpolation.ell_cost hq];dsimp only [Q];rw [Nat.pow_succ' (m:=q) (n:=j+1)]


theorem regular_depth_cap {I J : Word} {B H g h r s k a b : Nat}
    (U : RegularTail one hd A (p:=p) hq I B g r) (W : RegularTail one hd A (p:=p) hq J H h s)
    (scale : B=H*q₀^(k+1)) (lam : K) (nz : lam≠0) (wt : a+1+I.sum=b+1+J.sum)
    (per : Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J lam)) :
    a+1≤g+H := by
  let q:=q₀
  let v:=B*q^r
  have qp : 0<q:=by dsimp[q];omega
  have top:=terminal_profiles_equal one hd A hp size hq U.profile W.profile a b wt lam nz per
  have up : g≤v:=Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ qp) U.gap) (Nat.le_mul_of_pos_right _ (Nat.pow_pos qp))
  have vp : h≤v:=by change h≤B*q₀^r;rw [top];exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ qp) W.gap) (Nat.le_mul_of_pos_right _ (Nat.pow_pos qp))
  by_cases lo:a+1≤g
  · omega
  let t:=a+1-g
  have ja : t+g=a+1:=by dsimp[t];omega
  have wi : I.sum=v-g:=U.weight
  have wj : J.sum=v-h:=W.weight.trans (congrArg (·-h) top.symm)
  have ib : t+h=b+1:=by rw [wi,wj] at wt;dsimp[t];omega
  have eq : v+t=a+1+I.sum:=by rw [wi];dsimp[t];omega
  obtain ⟨x,c,P,nc,xc,rp,pm⟩:=U.chart
  obtain ⟨y,d,Q,nd,yd,rq,qm⟩:=W.chart
  rw [←top] at rq qm
  have ui : I≠[]:=by intro bad;have z:=U.length;rw [bad] at z;simp at z
  have wv : J≠[]:=by intro bad;have z:=W.length;rw [bad] at z;simp at z
  have cap:=monomial_tail_cap one hd A hp size hq W.power U.positive W.positive (xc.trans scale) yd I J ui wv up vp lam c d nz nc nd P Q rp rq pm qm
    (t:=t) (by rw [eq,ja,ib];exact per)
  omega

/-- The valuation bound for any two regular tails whose depths differ by
at least two. The initial scales are determined from the strict period. -/
theorem regular_gap {I J : Word} {B H g h r m a b : Nat}
    (U : RegularTail one hd A (p:=p) hq I B g r) (W : RegularTail one hd A (p:=p) hq J H h (m+(r+2)))
    (large : 2<q₀) (lam : K) (nz : lam≠0) (wt : a+1+I.sum=b+1+J.sum)
    (per : Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J lam)) (P : Word) :
    ¬Linked (zeta A) (P++(a+1)::I) (P++(b+1)::J) := by
  let q:=q₀
  let v:=B*q^r
  let L:=q^m*H
  have qp : 0<q:=by dsimp[q];omega
  have top:=terminal_profiles_equal one hd A hp size hq U.profile W.profile a b wt lam nz per
  have scale : B=H*q^(m+2):=by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n:=r) qp)
    rw [top,show m+(r+2)=m+2+r by omega,Nat.pow_add,Nat.mul_assoc]
  have bq : B=q*(q*L):=by rw [scale];dsimp[L];rw [Nat.pow_succ,Nat.pow_succ];ac_rfl
  have cap:=regular_depth_cap one hd A hp size hq U W (k:=m+1) scale lam nz wt per
  have ug:=U.gap;change q*g≤B at ug;rw [bq] at ug
  have gq:=Nat.le_of_mul_le_mul_left ug qp
  have hl : H≤L:=Nat.le_mul_of_pos_left _ (Nat.pow_pos qp)
  have bound : a+1≤(q+1)*L:=by rw [Nat.add_mul,Nat.one_mul];omega
  have hpH : 0<H:=by obtain ⟨j,hj⟩:=W.power;rw [hj];exact Nat.pow_pos (by have:=hp.1;omega)
  have gap:=stair_gap large hpH r m bq
  have head:=Nat.le_trans (head_bound one hd A hp size hq (field_minimum A hp size hq) (by omega:0<a+1) (by omega:0<r+1))
    (Nat.mul_le_mul_left _ bound)
  have li:=U.length;have lj:=W.length
  apply longer_stair_exclusion one hd A hp size hq (I:=(a+1)::I) (J:=(b+1)::J)
  · simp only [List.length_cons,li,lj];omega
  · change degreeOrder A one hd (a+1) I.length+minChainOrder _ I<degreeOrder A one hd (b+1) J.length+minChainOrder _ J
    rw [li,U.stair,W.stair]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_right head _) gap) (Nat.le_add_left ..)


/-- Adjacent regular tails whose shallower deficit is at most H/q,
where H is the initial scale of the deeper tail. Covers all larger
finite fields including characteristic two. -/
theorem regular_adjacent_small {I J : Word} {B H g h r a b : Nat}
    (U : RegularTail one hd A (p:=p) hq I B g r) (W : RegularTail one hd A (p:=p) hq J H h (r+1))
    (large : 2<q₀) (small : q₀*g≤H) (lam : K) (nz : lam≠0) (wt : a+1+I.sum=b+1+J.sum)
    (per : Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J lam)) (P : Word) :
    ¬Linked (zeta A) (P++(a+1)::I) (P++(b+1)::J) := by
  let q:=q₀
  have qp : 0<q:=by dsimp[q];omega
  have top:=terminal_profiles_equal one hd A hp size hq U.profile W.profile a b wt lam nz per
  have bs : B=q*H:=by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n:=r) qp)
    rw [top,Nat.pow_succ];ac_rfl
  have sc : B=H*q^1:=by rw [Nat.pow_one,Nat.mul_comm];exact bs
  have cap:=regular_depth_cap one hd A hp size hq U W (k:=0) sc lam nz wt per
  have pi : Positive I:=by obtain ⟨_,_,_,_,pos,_⟩:=U.profile;exact pos
  have pj : Positive J:=by obtain ⟨_,_,_,_,pos,_⟩:=W.profile;exact pos
  have gp:=U.positive
  have ulen:=U.length;have wlen:=W.length
  have ev:=adjacent_heads_even one hd A hp size hq (by omega:0<a+1) (by omega:0<b+1) pi pj U.even W.even (by omega) wt nz per
  have three : 3*g≤H:=Nat.le_trans (Nat.mul_le_mul_right g large) small
  have eH : 2*H≤(q₀-1)*H:=Nat.mul_le_mul_right _ (by omega)
  have first : degreeOrder A one hd (a+1) 1≤(q₀-1)*H:=by
    by_cases low:a+1≤H
    · exact small_first one hd A hp size hq (field_minimum A hp size hq) W.power (by omega) ev.1 (Or.inl low) (by omega)
    by_cases p2:p=2
    · exact half_first one hd A hp size hq p2 large W.power (by omega) (by omega) ev.1
    · exact small_first one hd A hp size hq (field_minimum A hp size hq) W.power (by omega) ev.1
        (Or.inr ⟨by have:=hp.1;omega,by omega⟩) (by omega)
  have head:=adjacent_head_bound one hd A hp size hq (field_minimum A hp size hq) W.power (by omega) ev.1 first r
  have posv:=SheatsExchange.degree_growth A hp size hq one hd (b+1) (by omega) 0 (r+2) (by omega)
  rw [degreeOrder_zero A one hd (by omega:0<b+1)] at posv
  apply longer_stair_exclusion one hd A hp size hq (I:=(a+1)::I) (J:=(b+1)::J)
  · simp only [List.length_cons,ulen,wlen];omega
  · change degreeOrder A one hd (a+1) I.length+minChainOrder _ I<degreeOrder A one hd (b+1) J.length+minChainOrder _ J
    rw [ulen,wlen,U.stair,W.stair,top,bs]
    change degreeOrder A one hd (a+1) (r+1)+stair q (H*q^(r+1)) (q*H) r<
      degreeOrder A one hd (b+1) (r+2)+(H*q^(r+1)-H+stair q (H*q^(r+1)) (q*H) r)
    change degreeOrder A one hd (a+1) (r+1)≤H*(q^(r+1)-1) at head
    rw [Nat.mul_sub,Nat.mul_one] at head;omega

/-- The nonsingleton exceptional double against any longer canonical
tail. The adjacent case also has a small enough deficit after its scales
are matched, even over larger fields of characteristic two. -/
theorem exceptional_canonical_deeper {H h : Nat} (pp : ∃s,h=p^s) (k r i j a b : Nat)
    (hb : H=q₀^(k+1)*h) (hh : h<H) (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let q:=q₀;let e:=q-1;let U:=[e*(q^(j+1)*p^i),(q^(j+1+2)-1-e*q^(j+1))*p^i]
    let W:=word q H h (r+2)
    a+1+U.sum=b+1+W.sum →
    Analytic.Jets.PeriodLine q (a+1+U.sum) (strictResidual A (a+1) (b+1) U W lam) →
    ∀P,¬Linked (zeta A) (P++(a+1)::U) (P++(b+1)::W) := by
  dsimp only;intro wt per P
  have U:=exceptional_regular one hd A hp size hq i j
  dsimp only at U
  have W:=canonical_regular one hd A hp size hq pp k (r+1) hb hh
  cases r with
  | succ m=>
    have len : m+1+1+1=m+(1+2):=by omega
    rw [len] at W
    exact regular_gap one hd A hp size hq (r:=1) (m:=m) U W large lam nz wt per P
  | zero=>
    have top:=terminal_profiles_equal one hd A hp size hq U.profile W.profile a b wt lam nz per
    have eq : q₀^(j+1)*p^i=H:=by
      apply Nat.eq_of_mul_eq_mul_right (show 0<q₀^2 by have:=hq;exact Nat.pow_pos (by omega))
      change q₀^(j+2)*p^i*q₀^1=H*q₀^2 at top
      rw [←top,show q₀^(j+2)=q₀^(j+1)*q₀ by rw [Nat.pow_succ],show q₀^2=q₀^1*q₀ by rw [Nat.pow_succ]];ac_rfl
    have incl : q₀*p^i≤H:=by
      rw [←eq];exact Nat.mul_le_mul_right _ (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q₀ by omega) (show 1≤j+1 by omega))
    exact regular_adjacent_small one hd A hp size hq U W large incl lam nz wt per P

end MZV.ThakurGauss

