import ThakurRegularTails
import ThakurDoubleJetSeparation
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage Joint CarlitzCanonical WordCuts OrdinaryGauge
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length

/-- Both the arithmetic profile and the two-node Taylor coefficient,
with scales existentially quantified for easy use with explicit families. -/
def ProfiledDouble (W : Word) (noncanonical : Bool) := ∃B D g, RegularTail one hd A (p:=p) hq W B g 1 ∧
  DoubleJet one hd A hq B D g W noncanonical

include hp size hq one hd
theorem canonical_profiled_double {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=q₀^(k+1)*g) (gb : g<B) :
    ProfiledDouble one hd A (p:=p) hq (word q₀ B g 1) false :=
  ⟨_,_,_,canonical_regular one hd A hp size hq hg k 0 bg gb,canonical_double_jet one hd A hp size hq hg k bg⟩

theorem exceptional_profiled_double (i j : Nat) :
    let q:=q₀;let e:=q-1
    ProfiledDouble one hd A (p:=p) hq [e*(q^(j+1)*p^i),(q^(j+1+2)-1-e*q^(j+1))*p^i] true := by
  have reg:=exceptional_regular one hd A hp size hq i j
  have jet:=exceptional_double_jet one hd A hp size hq i j
  let q:=q₀;let e:=q-1;let D:=q^(j+1);let B:=q^(j+2);let g:=p^i
  have id : (q^(j+1+2)-1-e*D)*g=q*(B*g)-g-e*(D*g):=by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.pow_succ' (m:=q) (n:=j+2),Nat.mul_assoc,Nat.mul_assoc]
  dsimp only;refine ⟨B*g,D*g,g,reg,?_⟩
  change DoubleJet one hd A hq (B*g) (D*g) g [e*(D*g),(q^(j+1+2)-1-e*D)*g] true
  rw [id];exact jet

/-- Two classified doubles with unequal heads are separated at every
common prefix if either is nondiagonal exceptional. Both scales, both
head ranges and all cutoff data are treated internally. -/
theorem profiled_double_disjoint {I J : Word} {s t : Bool} (U : ProfiledDouble one hd A (p:=p) hq I s)
    (W : ProfiledDouble one hd A (p:=p) hq J t) (noncanonical : s=true ∨ t=true) (a b : Nat) (ne : a≠b)
    (wt : a+1+I.sum=b+1+J.sum) (lam : K) (nz : lam≠0)
    (per : Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J lam)) (P : Word) :
    ¬Linked (zeta A) (P++(a+1)::I) (P++(b+1)::J) := by
  obtain ⟨B,D,g,ui,uj⟩:=U
  obtain ⟨H,E,h,wi,wj⟩:=W
  have eq:=terminal_profiles_equal one hd A hp size hq ui.profile wi.profile a b wt lam nz per
  have hb:=Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n:=1) (by omega:0<q₀)) eq
  subst H
  have mv:=uj.scale.symm.trans wj.scale
  have de:=Nat.eq_of_mul_eq_mul_left (by omega:0<q₀) mv
  subst E
  let v:=q₀*B
  have same : B*q₀^1=v:=by dsimp[v];rw [Nat.pow_one,Nat.mul_comm]
  have sI:=ui.weight;have sJ:=wi.weight
  rw [same] at sI sJ
  by_cases pos:v<a+1+I.sum
  · have w: a+1+(v-g)=b+1+(v-h):=by rwa [sI,sJ] at wt
    rw [sI] at per pos
    exact False.elim (ne (noncanonical_double_separation one hd A hp size hq a b B D g h I J s t uj wj noncanonical w pos lam nz per).2)
  have st : minChainOrder (degreeOrder A one hd) I=minChainOrder (degreeOrder A one hd) J:=ui.stair.trans wi.stair.symm
  have len:=ui.length.trans wi.length.symm
  have qq : 0<q₀:=by omega
  have gi : g≤v:=by have u:=ui.gap;exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ qq) u) (Nat.le_mul_of_pos_left _ qq)
  have hj : h≤v:=by have u:=wi.gap;exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ qq) u) (Nat.le_mul_of_pos_left _ qq)
  have gp : g≠h:=by intro eq;rw [sI,sJ,eq] at wt;omega
  by_cases gh:g<h
  · exact equal_stair_nonpositive one hd A hp size hq ui.deficit wi.deficit gh (by omega) gi hj sI sJ wt
      (by omega) len (by rw [ui.length];decide) st P
  · intro rel;exact equal_stair_nonpositive one hd A hp size hq wi.deficit ui.deficit (by omega) (by omega) hj gi sJ sI wt.symm
      (by omega) len.symm (by rw [wi.length];decide) st.symm P rel.symm


/-- Sharp singleton cap against any regular double. -/
theorem singleton_regular_cap {V : Word} {B g : Nat} (R : RegularTail one hd A (p:=p) hq V B g 1)
    (C a b : Nat) (pc : 0<C) (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C
    a+1+c=b+1+V.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] V lam) →
    Terminal.terminalOrder p q₀ C=q₀*B ∧ a+1≤(B-(q₀-1)*Terminal.lucasMaximum p q₀ C)+B := by
  dsimp only;intro wt per
  let c:=(q₀-1)*C
  have ps : Positive [c]:=by intro x hx;rw [List.mem_singleton.mp hx];exact Nat.mul_pos (by omega) pc
  have sp : TerminalProfile A p [c] (Terminal.terminalOrder p q₀ C):=⟨[],C,rfl,rfl,ps,singleton_all_euler one hd A hp size hq pc⟩
  have sc:=terminal_profiles_equal one hd A hp size hq sp R.profile a b
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) lam nz
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per)
  have eq : B*q₀^1=q₀*(q₀^0*B):=by simp [Nat.mul_comm]
  have qc : q₀*(q₀^0*B)=q₀*B:=by simp
  have mt:=sc.trans eq
  refine ⟨mt.trans qc,?_⟩
  have ne : V≠[]:=by intro z;have l:=R.length;rw [z] at l;simp at l
  obtain ⟨x,d,P,nd,xc,rp,rm⟩:=R.chart
  have w:=R.weight
  rw [eq] at w rp rm
  have qq : 0<q₀:=by omega
  have hv : g≤q₀*(q₀^0*B):=by rw [qc];exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ qq) R.gap) (Nat.le_mul_of_pos_left _ qq)
  rw [w] at wt
  have cap:=singleton_against_monomial_cap one hd A hp size hq R.power large 0 pc R.positive hv xc V ne lam d nz nd P rp rm mt wt per
  simpa only [Nat.pow_zero,Nat.one_mul] using cap

/-- A positive even singleton against any nondiagonal exceptional double
over odd finite fields, and over larger fields of characteristic two for
short head at most the scale B. -/
theorem singleton_regular_exceptional {V : Word} {B D g : Nat} (R : RegularTail one hd A (p:=p) hq V B g 1)
    (jet : DoubleJet one hd A hq B D g V true) (C a b : Nat) (pc : 0<C) (large : 2<q₀) (range : a+1≤B ∨ 3≤p)
    (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C
    a+1+c=b+1+V.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] V lam) →
    ∀P,¬Linked (zeta A) (P++[a+1,c]) (P++(b+1)::V) := by
  dsimp only;intro wt per P
  have h:=singleton_regular_cap one hd A hp size hq R C a b pc large lam nz wt per
  have scale:=h.1;have cap:=h.2
  by_cases endpt:a+1=2*B
  · let M:=Terminal.lucasMaximum p q₀ C
    change a+1≤B-(q₀-1)*M+B at cap
    have ez:(q₀-1)*M=0:=by omega
    have m0 : M=0:=by rcases Nat.mul_eq_zero.mp ez with z|z;omega;exact z
    change q₀*(C-M)=q₀*B at scale
    rw [m0,Nat.sub_zero] at scale
    have cb:=Nat.eq_of_mul_eq_mul_left (by omega:0<q₀) scale
    subst C
    have w:=R.weight
    rw [show B*q₀^1=q₀*B by simp [Nat.mul_comm]] at w
    rw [w] at wt
    have ident : (q₀-1)*B+B=q₀*B:=by rw [←Nat.succ_mul,show (q₀-1).succ=q₀ by omega]
    exact False.elim (matched_singleton_vs_exceptional one hd A hp size hq a b B D g R.power V jet (by omega) wt
      (by omega) lam nz per)
  have ps : Positive V:=by obtain ⟨_,_,_,_,v,_⟩:=R.profile;exact v
  have st:=R.stair
  change minChainOrder (degreeOrder A one hd) V=B*q₀^1-B+0 at st
  have sto : minChainOrder (degreeOrder A one hd) V=(q₀-1)*B:=by rw [st];simp [Nat.add_zero,Nat.pow_one,Nat.sub_mul,Nat.mul_sub,Nat.one_mul,Nat.mul_comm]
  have upper: a+1≤2*B:=by have:=Nat.sub_le B ((q₀-1)*Terminal.lucasMaximum p q₀ C);omega
  have lim:=Nat.mul_le_mul_right B (show 2≤q₀-1 by omega)
  exact singleton_double_small one hd A hp size hq R.power pc (by omega) (by omega) V ps R.even R.length sto
    (range.imp_right (fun h=>⟨h,upper⟩)) (by omega) lam nz wt per P

theorem singleton_exceptional_of_period (i j C a b : Nat) (pc : 0<C) (large : 2<q₀)
    (range : a+1≤q₀^(j+2)*p^i ∨ 3≤p) (lam : K) (nz : lam≠0) :
    let q:=q₀;let e:=q-1;let U:=[e*C];let W:=[e*(q^(j+1)*p^i),(q^(j+1+2)-1-e*q^(j+1))*p^i]
    a+1+e*C=b+1+W.sum →
    Analytic.Jets.PeriodLine q (a+1+e*C) (strictResidual A (a+1) (b+1) U W lam) →
    ∀P,¬Linked (zeta A) (P++(a+1)::U) (P++(b+1)::W) := by
  let q:=q₀;let e:=q-1;let D:=q^(j+1);let B:=q^(j+2);let g:=p^i
  have reg:=exceptional_regular one hd A hp size hq i j
  have jet:=exceptional_double_jet one hd A hp size hq i j
  have id : (q^(j+1+2)-1-e*D)*g=q*(B*g)-g-e*(D*g):=by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.pow_succ' (m:=q) (n:=j+2),Nat.mul_assoc,Nat.mul_assoc]
  change DoubleJet one hd A hq (B*g) (D*g) g [e*(D*g),q*(B*g)-g-e*(D*g)] true at jet
  rw [←id] at jet
  exact singleton_regular_exceptional one hd A hp size hq reg jet C a b pc large range lam nz

end MZV.ThakurGauss

