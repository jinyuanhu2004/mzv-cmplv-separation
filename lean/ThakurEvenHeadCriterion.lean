import ThakurRetainedFamilies
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (hq:1<A.elems.length)
local notation "q₀" => A.elems.length

/-- Sharp one-letter upper estimate for the rank-two chart. The two
natural numbers m,n are the costs of the minimizing digit packets, and
(q−1)T is the resulting unweighted index. -/
def SecondHeadLaw (p:Nat):Prop:=∀b c,q₀-1∣b+1→SecondHeadMultiplicity one hd A hq b c→
  ∃m n T,degreeOrder A one hd (b+1) 2=2*(b+1)+2*m+n ∧ (q₀-1)*T=b+1+m+n ∧ c+1≤Terminal.terminalOrder p q₀ T

/-- The interval bound suffices for the nondiagonal endpoint; no
closed formula for the last Lucas maximum is needed. -/
theorem packet_range_regular {p q T H:Nat} (hp:1<p) (hq:1<q) (dv:p∣q) (powers:∃i,H=p^i) (lt:T<H):
    Terminal.terminalOrder p q T≤(q-1)*H:=by
  obtain ⟨j,rfl⟩:=powers;apply Terminal.terminalOrder_interval hp (by omega) dv
  rw [Terminal.terminalOrder_power hp hq j]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.sub_le T _)) (Nat.mul_lt_mul_of_pos_left lt (by omega))
end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts CarlitzCanonical ThakurGauss
variable {K : Type u} [CutoffRing K] (C : Context K) {f : Nat} (hp : PrimeBase 2) (size : C.A.elems.length=2^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
local notation "q₀" => C.A.elems.length
omit hp h sp zr lr in
private theorem two_dvd (hq:1<q₀) : 2∣q₀:=by
  have nf:0<f:=by apply Nat.pos_of_ne_zero;intro ff;rw [ff,Nat.pow_zero] at size;omega
  obtain ⟨i,ff⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:f≠0)
  exact ⟨2^i,by rw [size,ff,Nat.pow_succ']⟩

/-- All common prefixes are covered for a singleton against any regular
double once the rank-two one-letter upper estimate is provided. -/
theorem even_regular_of_head_law (law:SecondHeadLaw C.one C.domain C.A C.large 2)
    {W:Word} {B g:Nat} (R:RegularTail C.one C.domain C.A (p:=2) C.large W B g 1)
    (factor:TerminalFactor C.one C.domain C.A C.large W (B*q₀^1))
    (C0 a b:Nat) (pc:0<C0) (large:2<q₀) (U:Word) (pu:Positive U) (lam:K) (nz:lam≠0) :
    let c:=(q₀-1)*C0
    a+1+[c].sum=b+1+W.sum →
    zeta C.A (U++[a+1,c])≠scale lam (zeta C.A (U++(b+1)::W)):=by
  dsimp only;intro wt rel;let q:=q₀;let e:=q-1;let c:=e*C0;let v:=degreeOrder C.A C.one C.domain
  have hq:=C.large
  have cp:0<c:=Nat.mul_pos (by dsimp[e,q];omega) pc
  have ps:Positive [c]:=fun x hx=>List.mem_singleton.mp hx ▸ cp
  have ss:=singleton_all_euler C.one C.domain C.A hp size hq pc
  have pr:=R.profile
  obtain ⟨_,_,_,_,pj,all⟩:=pr
  have ne:W≠[]:=by intro zz;have ln:=R.length;rw [zz] at ln;contradiction
  have per:=C.strict_residual_of_euler hp size h sp zr lr (by omega:0<a+1) (by omega:0<b+1) ps pj pu wt
    (ss [] [c] rfl (by simp)) (all [] W rfl ne) rel
  have wt':a+1+c=b+1+W.sum:=by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt
  have line:Analytic.Jets.PeriodLine q (a+1+c) (strictResidual C.A (a+1) (b+1) [c] W lam):=by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per
  have linked:=linked_prefixed C.A nz pu (by omega:0<a+1) (by omega:0<b+1) ps pj rel
  have E:=regular_even_collision C.one C.domain C.A hp size large R C0 a b pc lam nz wt' line U linked
  have sc:=(singleton_regular_cap C.one C.domain C.A hp size hq R C0 a b pc large lam nz wt' line).1
  change q*(C0-Terminal.lucasMaximum 2 q C0)=q*B at sc
  have Bc : B≤C0:=by have:=Nat.eq_of_mul_eq_mul_left (by dsimp[q];omega:0<q) sc;omega
  have st:=R.stair
  change minChainOrder v W=B*q^1-B+0 at st
  have sto : minChainOrder v W=e*B:=by rw [st];simp [e,Nat.sub_mul,Nat.mul_sub,Nat.mul_comm]
  have below:v (b+1) 2+minChainOrder v W<v (a+1) 1:=by rw [sto,show v (a+1) 1=2*(e*B) from E.first];have:=E.second;change v (b+1) 2<e*B at this;omega
  have hm:=C.double_head_multiplicity hp size h sp zr lr a b c C0 _ W U pc R.length rfl pu E.nonempty pj all R.even factor R.profile below lam nz wt rel
  have db:=(adjacent_heads_even C.one C.domain C.A hp size hq (by omega:0<a+1) (by omega:0<b+1) ps pj
    (fun x hx=>List.mem_singleton.mp hx ▸ Nat.dvd_mul_right (q₀-1) C0) R.even R.length wt nz per).2
  obtain ⟨m,n,T,cost,cs,last⟩:=law b c db hm
  have small:=E.second;change v (b+1) 2<e*B at small
  change v (b+1) 2=2*(b+1)+2*m+n at cost;change e*T=b+1+m+n at cs
  have et:e*T<e*B:=by omega
  have tb:T<B:=by apply Nat.lt_of_not_ge;intro ge;have:=Nat.mul_le_mul_left e ge;omega
  have cap:=packet_range_regular hp.1 hq (C.two_dvd size hq) R.power tb
  have cb : e*B≤c:=Nat.mul_le_mul_left e Bc
  change Terminal.terminalOrder 2 q T≤e*B at cap
  change c+1≤Terminal.terminalOrder 2 q T at last;omega

/-- The diagonal endpoint obeys the same one-letter upper estimate.
The terminal order and exceptional head force the stronger bound
(q−1)^2 J on the unweighted packet index. -/
theorem even_diagonal_of_head_law (law:SecondHeadLaw C.one C.domain C.A C.large 2)
    (i C0 a b:Nat) (pc:0<C0) (large:2<q₀) (U:Word) (pu:Positive U) (lam:K) (nz:lam≠0) :
    let e:=q₀-1;let J:=2^i;let c:=e*C0;let W:=[e*J,e*(e*J)]
    a+1+[c].sum=b+1+W.sum →
    zeta C.A (U++[a+1,c])≠scale lam (zeta C.A (U++(b+1)::W)):=by
  dsimp only;intro wt rel
  let q:=q₀;let e:=q-1;let J:=2^i;let H:=q*J;let c:=e*C0;let W:=[e*J,e*(e*J)]
  let v:=degreeOrder C.A C.one C.domain
  have hq:=C.large
  have ep:0<e:=by dsimp[e,q];omega
  have jp:0<J:=Nat.pow_pos (by decide)
  have cp:0<c:=Nat.mul_pos ep pc
  have ps:Positive [c]:=fun x hx=>List.mem_singleton.mp hx ▸ cp
  have ss:=singleton_all_euler C.one C.domain C.A hp size hq pc
  have prof:=diagonal_terminal_profile C.one C.domain C.A hp size hq i
  obtain ⟨_,_,_,_,pw,all⟩:=prof
  have per:=C.strict_residual_of_euler hp size h sp zr lr (by omega:0<a+1) (by omega:0<b+1) ps pw pu wt
    (ss [] [c] rfl (by simp)) (all [] W rfl (by simp[W])) rel
  have linked:=linked_prefixed C.A nz pu (by omega:0<a+1) (by omega:0<b+1) ps pw rel
  have wt':a+1+c=b+1+W.sum:=by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt
  have line:Analytic.Jets.PeriodLine q (a+1+c) (strictResidual C.A (a+1) (b+1) [c] W lam):=by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per
  have E:=diagonal_even_collision C.one C.domain C.A hp size large i C0 a b pc lam nz wt' line U linked
  have st:minChainOrder v W=e*H:=special_double_stair C.one C.domain C.A hp size hq ⟨i,rfl⟩ (Nat.mul_pos ep (Nat.mul_pos ep jp))
  have below:v (b+1) 2+minChainOrder v W<v (a+1) 1:=by rw [st,show v (a+1) 1=2*(e*H) from E.first];have:=E.second;change v (b+1) 2<e*H at this;omega
  have di:=diagonal_terminal_profile C.one C.domain C.A hp size hq i
  have ev:∀z∈W,e∣z:=by intro z hz;simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hz;rcases hz with rfl|rfl<;>exact Nat.dvd_mul_right .. 
  have hm:=C.double_head_multiplicity hp size h sp zr lr a b c C0 _ W U pc rfl rfl pu E.nonempty pw all ev
    (diagonal_terminal_factor C.one C.domain C.A hp size hq i) di below lam nz wt rel
  have db:=(adjacent_heads_even C.one C.domain C.A hp size hq (by omega:0<a+1) (by omega:0<b+1) ps pw
    (fun x hx=>List.mem_singleton.mp hx ▸ Nat.dvd_mul_right (q₀-1) C0) ev rfl wt nz per).2
  obtain ⟨m,n,T,cost,cs,last⟩:=law b c db hm
  have small:=E.second;change v (b+1) 2<e*H at small
  change v (b+1) 2=2*(b+1)+2*m+n at cost;change e*T=b+1+m+n at cs
  have pr:TerminalProfile C.A 2 [c] (Terminal.terminalOrder 2 q C0):=⟨[],C0,rfl,rfl,ps,ss⟩
  have matchv:=terminal_profiles_equal C.one C.domain C.A hp size hq pr di a b wt lam nz per
  change q*(C0-Terminal.lucasMaximum 2 q C0)=q*(e*J) at matchv
  have low:e*J≤C0:=by have:=Nat.eq_of_mul_eq_mul_left (by dsimp[q];omega:0<q) matchv;omega
  have lc:e*(e*J)≤c:=Nat.mul_le_mul_left e low
  have es:e.succ=q:=by dsimp[e,q];omega
  have hj:e*J+J=H:=by rw [←Nat.succ_mul,es]
  have wh:W.sum=e*H:=by change e*J+(e*(e*J)+0)=e*H;rw [Nat.add_zero,←Nat.mul_add,Nat.add_comm,hj]
  obtain ⟨j,k,pk,unit,ae⟩:=E.unit
  change 2*H=q^k*2^j at unit;change a+1=2*H-2^j at ae
  have kl:q≤q^k:=by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by dsimp[q];omega:0<q) (show 1≤k by omega)
  have u:2^j≤2*J:=by
    apply Nat.le_of_not_gt;intro bad;have high:=Nat.mul_lt_mul_of_pos_left bad (by dsimp[q];omega:0<q)
    have small:=Nat.mul_le_mul_right (2^j) kl;rw [←unit] at small
    have cmp:q*(2*J)=2*H:=by dsimp[H];ac_rfl
    omega
  have lb:2*(e*J)≤a+1:=by omega
  have fold:e*H=e*J+e*(e*J):=by rw [←hj,Nat.mul_add,Nat.add_comm]
  rw [wh,fold] at wt'
  have bb:e*J≤b+1:=by omega
  have lt:e*T<e*(e*J):=by rw [fold] at small;omega
  have tr:T<e*J:=by apply Nat.lt_of_not_ge;intro ge;have:=Nat.mul_le_mul_left e ge;omega
  have cap:=Terminal.terminalOrder_below_block hp.1 (by omega:0<q₀) (C.two_dvd size hq) i tr
  change Terminal.terminalOrder 2 q T≤e*(e*J) at cap
  change c+1≤Terminal.terminalOrder 2 q T at last;omega
end MZV.ValueAlgebra.Context
