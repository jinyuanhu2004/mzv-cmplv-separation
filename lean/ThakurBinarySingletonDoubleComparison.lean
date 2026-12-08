import ThakurBinaryUnequalStairs

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Joint CutoffRing WordCuts

/-- Binary staircase arithmetic for a residual double opposite a triple.
If the longer residual does not already have larger valuation, the shorter
head is dyadic and the two valuations are necessarily unequal. -/
theorem singleton_double_arithmetic {A a β i:Nat} (pA:0<A) (pa:0<a)
    (wt:A≤a+2^i) (beta:β=2^i ∨ β=2*2^i) (slope:cost a 2+β≤next A) :
    ∃k, A=2^k ∧ i≤k ∧ β=2^i ∧ cost a 2+β<next A ∧ next a+β<next A := by
  let N:=2^i;let D:=next a;let u:=2^lowExp D;let η:=2^lowExp A
  have pN:0<N:=Nat.pow_pos (by decide)
  have pd:a<D:=after_step a 0
  have pu:0<u:=Nat.pow_pos (by decide)
  have pe:0<η:=Nat.pow_pos (by decide)
  have na:next A=A+η:=rfl
  have c2:cost a 2=2*D+u:=by change 0+D+(D+u)=_;omega
  have nb:N≤β:=by rcases beta with e|e <;> dsimp[N] <;> omega
  have aa:next A≤2*A:=next_le_twice pA
  have un:u<N:=by change A≤a+N at wt;omega
  have ae:a<η:=by change A≤a+N at wt;omega
  have base:N≤A:=by
    apply Nat.le_of_not_gt;intro under
    have sm:=next_le_dyadic pA (show A<2^i from under);change next A≤N at sm;omega
  have ie:i≤lowExp A:=by
    apply Nat.le_of_not_gt;intro small
    have es:η<N:=Nat.pow_lt_pow_of_lt (by decide) small
    have dn:η∣N:=Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨z,_,ez⟩:=low_exp pA
    have da:η∣A:=⟨z,ez⟩
    have diff:=Nat.dvd_sub da dn
    have eq:A-N=0:=by
      by_cases zz:A-N=0
      · exact zz
      · have bound:=Nat.le_of_dvd (show 0<A-N by omega) diff
        change A≤a+N at wt;omega
    have same:A=N:=by omega
    have low:lowExp A=i:=low_exp_eq pA (by decide : ¬2∣1) (by rw [Nat.mul_one];exact same)
    omega
  have Nη:N≤η:=Nat.pow_le_pow_right (by decide) ie
  obtain ⟨v,_,ev⟩:=low_exp pA
  have rec:A=η*v:=ev
  have pure:A=η:=by
    by_cases z:v=0
    · rw [z,Nat.mul_zero] at rec;omega
    · by_cases o:v=1
      · rwa [o,Nat.mul_one] at rec
      · have h:=Nat.mul_le_mul_left η (show 2≤v by omega)
        change A≤a+N at wt;omega
  have bn:β=N:=by rcases beta with e|e;exact e;change β=2*N at e;change A≤a+N at wt;omega
  have bit:lowExp D<i:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp un
  have nu:2*u∣N:=by change 2*2^lowExp D∣2^i;rw [←Nat.pow_succ'];exact Nat.pow_dvd_pow 2 (by omega)
  have au:2*u∣A:=by rw [pure];change 2*2^lowExp D∣2^lowExp A;rw [←Nat.pow_succ'];exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨n,en⟩:=nu
  obtain ⟨s,es⟩:=au
  obtain ⟨x,_,ex⟩:=low_exp (show 0<D by omega)
  have die:D=u*x:=ex
  have ne:cost a 2+β≠next A:=by
    intro eq
    rw [c2,bn,na,←pure,en,es,die] at eq
    have same:u*(2*x+1+2*n)=u*(2*s+2*s):=by
      calc _=2*(u*x)+u+(2*u)*n:=by simp only [Nat.mul_add,Nat.mul_one];ac_rfl
           _=_:=eq
           _=_:=by simp only [Nat.mul_add];ac_rfl
    have odd:=Nat.eq_of_mul_eq_mul_left pu same;omega
  exact ⟨lowExp A,pure,ie,bn,by omega,by omega⟩

end MZV.ThakurVisibility.BinaryShape
namespace MZV.ValueAlgebra.Context
open Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzCanonical CutoffRing Joint WordCuts ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
local notation "q₀" => C.A.elems.length
include size

theorem binary_singleton_double_reduction {P J:Word} {a b c:Nat} (pc:0<c) (fam:DyadicFamily J)
    (len:J.length=2) (term:lastOrder [c]=lastOrder J) (col:FamilyCollision C P [c] J a b) :
    ∃i k,a+1=2^k ∧ i≤k ∧ stairs J=2^i ∧ level J=2^i ∧ lastOrder J=2*2^i ∧ 2^i≤c ∧
      P≠[] ∧ level ((b+1)::J)<level [a+1,c] := by
  obtain ⟨i,r,g,fill,tab⟩:=binary_tail_table fam (by omega)
  have ll:=tab.length
  have r0:r=0:=by omega
  subst r
  let N:=2^i
  have pN:0<N:=Nat.pow_pos (by decide)
  have tt:lastOrder J=2*N:=tab.terminal
  have cc:=singleton_below pc
  have nc:N≤c:=by omega
  have sizeJ:J.sum+g=2*N:=tab.mass
  have wt:=col.weight
  change a+1+(c+0)=b+1+J.sum at wt
  have head:a+1≤b+1+2^i:=by change a+1≤b+1+N;omega
  have pair:stairs J=N ∨ stairs J=2*N:=by
    have z:=tab.valuation
    cases fill with
    | false=>left;simpa only [Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_add] using z
    | true=>right;simpa only [if_true,Nat.zero_add,Nat.one_mul,Nat.pow_one] using z
  have lev:level J=stairs J:=by
    have q:=tab.first;have z:=tab.valuation
    cases fill with
    | false=>change level J+N=2*N at q;change stairs J=0*(2*N)+N at z;omega
    | true=>change level J+0=2*N at q;change stairs J=1*(2*N) at z;omega
  have bare:=binary_bare_order C.A C.one C.domain size (I:=[a+1,c]) (J:=(b+1)::J) (by simp [len]) col.link
  have ol:stairs ((b+1)::J)=cost (b+1) 2+stairs J:=by rw [stairs_cons,len]
  have os:stairs [a+1,c]=next (a+1):=by change 0+next (a+1)+(0+0)=_;omega
  rw [ol,os] at bare
  obtain ⟨k,pk,ik,β,ne,vl⟩:=singleton_double_arithmetic (by omega:0<a+1) (by omega:0<b+1) head pair bare.1
  have nj:J≠[]:=by intro z;rw [z] at len;contradiction
  refine ⟨i,k,pk,ik,β,lev.trans β,tt,nc,fun z=>Nat.ne_of_lt ne (bare.2.1 z).symm,?_⟩
  rw [level_cons nj,lev];change next (b+1)+stairs J<next (a+1)+0;omega

variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
include h sp zr lr

/-- A strict residual period transports Eulerianity between two genuine
binary words of equal weight, even when the prefixed words have different depths. -/
theorem binary_eulerian_transfer {P I J:Word} {a b:Nat} (pj:Positive ((b+1)::J))
    (col:FamilyCollision C P I J a b) (ei:Weak.Eulerian C.A ((a+1)::I)) : Weak.Eulerian C.A ((b+1)::J) := by
  obtain ⟨c,nz,per⟩:=col.forward
  have v:=fermat C.A C.one C.domain nz;rw [size] at v;change c*1=1 at v;rw [mul_one] at v
  rw [v] at per
  change Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (zeta C.A ((a+1)::I)-CarlitzInterpolation.Lift (1:K)*zeta C.A ((b+1)::J)) at per
  rw [show CarlitzInterpolation.Lift (1:K)=(1:Series K) from rfl,one_mul] at per
  have s:=line_sub C.one C.domain C.A prime_two (f:=1) size C.large ei.1 (Or.inr ei) per
  have subid (x y:Series K) : x-(x-y)=y:=by
    have n:-(x-y)=y-x:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    rw [sub_eq_add_neg x,n,add_comm,sub_plus]
  rw [subid,List.sum_cons,col.weight] at s
  rcases s with zero|ev
  · have grow:=SheatsExchange.degree_growth C.A prime_two (f:=1) size C.large C.one C.domain
    have nz':=zeta_order C.A C.one C.domain grow _ (by simp) pj
    exact False.elim (nz'.2 (congrArg (fun v:Series K=>v.coeff _) zero))
  · exact ev

/-- Binary Eulerian words with a common rounded last letter and different
depths at least two are separated after every common prefix. -/
theorem binary_eulerian_depths {P I J:Word} (two:2≤I.length) (ord:I.length<J.length)
    (ti:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (link:Linked (zeta C.A) (P++I) (P++J)) : False := by
  have ni : I≠[]:=by intro z;rw [z] at two;contradiction
  have nj : J≠[]:=by intro z;rw [z] at ord;contradiction
  obtain ⟨i,r,g,first,L⟩:=binary_tail_table (C.mzv_binary_family size h sp zr lr pi ni ei) two
  obtain ⟨j,s,b,second,R⟩:=binary_tail_table (C.mzv_binary_family size h sp zr lr pj nj ej) (by omega)
  let V:=2^(r+1)*2^i
  have vp:0<V:=Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have ir:=L.length;have js:=R.length
  have full:2^(s+1)*2^j=V:=R.terminal.symm.trans (ti.symm.trans L.terminal)
  have up:stairs I≤(r+1)*V:=by
    have n:=L.valuation
    change stairs I=(if first then (r+1)*V else r*V+2^i) at n
    have low:2^i≤V:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    cases first with
    | true=>exact Nat.le_of_eq n
    | false=>change stairs I=r*V+2^i at n;rw [n,Nat.succ_mul r];omega
  have dn:s*V<stairs J:=by
    have n:=R.valuation;rw [full] at n
    have p:=Nat.pow_pos (by decide:0<2) (n:=j)
    cases second with
    | false=>change stairs J=s*V+2^j at n;omega
    | true=>change stairs J=(s+1)*V at n;rw [Nat.succ_mul] at n;omega
  have h:=Nat.mul_le_mul_right V (show r+1≤s by omega)
  have lo:=(binary_bare_order C.A C.one C.domain size ord link).1
  omega

theorem binary_singleton_double_above {P J:Word} {a b c:Nat} (pc:0<c) (pj:Positive J) (fam:DyadicFamily J)
    (len:J.length=2) (term:lastOrder [c]=lastOrder J) (col:FamilyCollision C P [c] J a b) :
    lastOrder J<a+1+c := by
  apply Nat.lt_of_not_ge;intro low
  obtain ⟨i,k,ak,ik,_,_,t,cap,_,_⟩:=C.binary_singleton_double_reduction size pc fam len term col
  have hpow:=Nat.pow_le_pow_right (by decide:0<2) ik
  have ac:a+1=2^i:=by omega
  have cc:c=2^i:=by omega
  have p:0<2^i:=Nat.pow_pos (by decide)
  have qi:Positive [a+1,c]:=by intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl <;> omega
  have qj:Positive ((b+1)::J):=by intro x hx;rcases List.mem_cons.mp hx with rfl|hx;omega;exact pj x hx
  have ei:Weak.Eulerian C.A [a+1,c]:=by
    apply larger_family_eulerian C.one C.domain C.A prime_two (f:=1) size C.large qi
    rw [size,ac,cc];simpa only [Nat.reduceSub,Nat.one_mul] using (Thakur.FrobeniusDescent.LargerFamily.diagonal (p:=2) (q:=2) i)
  have ej:=C.binary_eulerian_transfer size h sp zr lr qj col ei
  have ord:lastOrder [a+1,c]=lastOrder ((b+1)::J):=by
    have nj:J≠[]:=by intro z;rw [z] at len;contradiction
    cases J with
    | nil=>contradiction
    | cons y U=>exact term
  exact C.binary_eulerian_depths size h sp zr lr (by simp) (by simp [len]) ord qi qj ei ej col.link

end MZV.ValueAlgebra.Context
