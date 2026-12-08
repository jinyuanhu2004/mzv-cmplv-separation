import ThakurBinaryCanonicalTrace
import ThakurBinaryFiniteErrors

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open ThakurVisibility.BinaryShape ThakurVisibility.BinaryPlace WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y : T=>x*y) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y : T=>x*y) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y : T=>x+y) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y : T=>x+y) := ⟨add_comm⟩
variable (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length

include size in
private theorem binary_trace (f : K→R) : trace A.elems f=f 0+f 1 := by
  have z:=A.complete (0:K);have u:=A.complete (1:K)
  rcases w:A.elems with _|⟨a,as⟩
  · simp [w] at size
  · cases as with
    | nil=>simp [w] at size
    | cons b bs=>
      cases bs with
      | cons c bs=>simp [w] at size
      | nil=>
        simp only [w,List.mem_cons,List.not_mem_nil,or_false] at z u
        rcases z with z|z <;> rcases u with u|u
        · exact False.elim (one (u.trans z.symm))
        · rw [←z,←u];simp [trace,add_zero]
        · rw [←z,←u];simp [trace,add_zero,add_comm]
        · exact False.elim (one (u.trans z.symm))

include one hd size hq
private theorem first_moments :
    ∃v₀ v₁:R, θ*v₀=1 ∧ (θ+1)*v₁=1 ∧ ∀s,
    (incl one hd).cast (powerSum A 1 s)=powK v₀ s+powK v₁ s := by
  let N:=nodes one hd hq
  let v:=fun s:K=>reciprocal N 1 (monic N (base one hd) 1 [s])
  obtain ⟨F,_⟩:=ambient_frobenius one hd A prime_two (f:=1) size hq
  have unit (s:K) : (θ+(base one hd).cast s)*v s=1:=by
    have hh:=(times_reciprocal F N 1 (monic N (base one hd) 1 [s])).trans
      (monic_one A one hd F N (base one hd) 1 (l:=[s]) rfl)
    simpa only [v,monic,coeffPoly,powK,mul_one,mul_zero,add_zero] using hh
  refine ⟨v 0,v 1,by simpa only [(base one hd).zero,add_zero] using unit 0,
    by simpa only [(base one hd).one] using unit 1,?_⟩
  intro s
  rw [←trace_reciprocals one hd A prime_two (f:=1) size hq,monics_front]
  rw [binary_trace one hd A size]
  simp only [monics,trace,List.foldr,add_zero];rfl

omit size hq in
private theorem pow_cancel {a v:R} (iv : a*v=1) (r s : Nat) :
    powK a (r+s)*powK v r=powK a s := by
  rw [FieldMoments.pow_add]
  calc _=(powK a r*powK v r)*powK a s:=by ac_rfl
       _=powK a s:=by rw [←pow_mul,iv,pow_one_base,one_mul]

omit size hq in
private theorem shifted_gap {B g H a b c t : Nat} (ga : a=t+g) (hb:b=t+H) (wa:B=c+H+a) (wb:B=c+g+b)
    {s v:R} (iv:s*v=1) (gB:powK s g-powK s B=powK θ g-powK θ B)
    (hB:powK s H-powK s B=powK θ H-powK θ B) (gH:powK s g-powK s H=powK θ g-powK θ H) :
    (powK θ g-powK θ B)*powK v a-(powK θ H-powK θ B)*powK v b=
      (powK θ g-powK θ H)*powK s c := by
  have part {x j d:Nat} (cs : x=t+j) (bs:B=d+x) :
      (powK s j-powK s B)*powK v x=powK v t-powK s d:=by
    rw [sub_mul,show powK s B*powK v x=powK s d by rw [bs,Nat.add_comm d,pow_cancel one hd iv]]
    rw [cs,FieldMoments.pow_add]
    have id:powK s j*powK v j=1:=by rw [←pow_mul,iv,pow_one_base]
    congr 1
    calc _=(powK s j*powK v j)*powK v t:=by ac_rfl
         _=_:=by rw [id,one_mul]
  rw [←gB,←hB,←gH,part ga wa,part hb wb]
  have subdiff (x y z:R) : (x-y)-(x-z)=z-y:=by
    have neg (a b:R) : -(a-b)=b-a:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    rw [sub_eq_add_neg (x-y),neg,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
    calc _=(x+(-x))+(z+(-y)):=by ac_rfl
         _=_:=by rw [add_neg,zero_add]
  rw [subdiff,FieldMoments.pow_add,FieldMoments.pow_add,sub_mul];ac_rfl

private theorem positive_trace_identity {B g H a b c t : Nat} (hg : ∃i,g=2^i) (hH : ∃i,H=2^i)
    (pB : ∃i,B=2^i) (ga:a=t+g) (hb:b=t+H) (wa:B=c+H+a) (wb:B=c+g+b) :
    (powK θ g-powK θ B)*(incl one hd).cast (powerSum A 1 a)-
    (powK θ H-powK θ B)*(incl one hd).cast (powerSum A 1 b)=
      (powK θ g-powK θ H)*(powK θ c+powK (θ+1) c) := by
  obtain ⟨u,v,ui,vi,term⟩:=first_moments one hd A size hq
  have addp {x:Nat} (px:∃j,x=2^j) : powK (θ+1) x=powK θ x+1:=by
    obtain ⟨j,rfl⟩:=px
    have f:=(frobMap (prime_frobenius one hd A prime_two (f:=1) size) j).add θ (1:R)
    change iterate 2 (θ+1) j=iterate 2 θ j+iterate 2 (1:R) j at f
    simpa only [iterate_power,pow_one_base] using f
  have gap {x y:Nat} (px:∃j,x=2^j) (py:∃j,y=2^j) : powK (θ+1) x-powK (θ+1) y=powK θ x-powK θ y := by
    rw [addp px,addp py];simp only [sub_eq_add_neg,neg_same one hd A size]
    calc _=(powK θ x+powK θ y)+(1+1):=by ac_rfl
         _=_:=by rw [char_two one hd A size,add_zero] 
  have z:=shifted_gap one hd ga hb wa wb ui rfl rfl rfl
  have o:=shifted_gap one hd ga hb wa wb vi (gap hg pB) (gap hH pB) (gap hg hH)
  rw [term,term,mul_add,mul_add,mul_add,←z,←o]
  simp only [sub_eq_add_neg,neg_same one hd A size];ac_rfl

omit hq in
theorem degree_one_trace_order {c:Nat} (pc:0<c) :
    ∃u,FractionOrder hd (powK θ c+powK (θ+1) c) (((2^u:Nat):Int)-(c:Int)) := by
  obtain ⟨u,m,odd,eq⟩:=Carlitz.Analytic.Leading.prime_part (p:=2) (by decide) pc
  have ch:=characteristic_of_prime_power A one hd prime_two (f:=1) size
  let I:=incl one hd
  have o:=Carlitz.Analytic.Jets.binomial_multiplicity (j:=u) (by decide) ch hd odd
  change HasXOrder (seriesPow (1+X 1 : Series K) (2^u*m)-1) (2^u) at o
  rw [←eq,series_pow] at o
  have t:=fracOrder_mul one hd (theta_power_order one hd c) (embed_order one hd o)
  have repr : powK θ c*I.cast (powK (1+X 1 : Series K) c-1)=powK θ c+powK (θ+1) c:=by
    rw [map_sub,I.one,I.pow,I.add,I.one,mul_sub,mul_one,←pow_mul,mul_add,mul_one,theta_x,
      sub_eq_add_neg,neg_same one hd A size,add_comm]
  change FractionOrder hd (powK θ c*I.cast _) _ at t
  rw [repr] at t;exact ⟨u,by simpa only [Int.sub_eq_add_neg,Int.add_comm] using t⟩


private theorem strictTerm_first {B g t : Nat} (hg:∃u,g=2^u) (k j:Nat) (bg:B=q₀^(k+1)*g)
    (gb:g≤B) (ax:j+1=t+g) :
    let N:=nodes one hd hq;let L:=ell N 1
    strictTerm N (powK θ q₀) k g j=powK L t*((powK θ g-powK θ B)*(incl one hd).cast (powerSum A 1 (j+1))) := by
  let N:=nodes one hd hq;let L:=ell N 1;let I:=incl one hd
  let y:=powK θ q₀
  have h1:=actual_interpolation one hd A prime_two (f:=1) size hq 1 j
  change interpolator N y j=powK L (j+1)*I.cast (powerSum A 1 (j+1)) at h1
  have h2:=normalized_polynomial one hd A prime_two (f:=1) size hq hg k 1
  rw [←bg] at h2
  change powK L (B-g)*I.cast (powerSum A 1 (B-g))=powK (specialPolynomial N k y) g at h2
  have all:=power_gap_product one hd A prime_two (f:=1) size hq hg ⟨k+1,bg⟩ gb 1
  change powK L B*I.cast (powerSum A 1 (B-g))=(powK θ g-powK θ B)*1 at all
  rw [mul_one] at all
  change strictTerm N y k g j=powK L t*((powK θ g-powK θ B)*_)
  rw [strictTerm,h1,←h2,←all]
  have pows:powK L (j+1)*powK L (B-g)=powK L t*powK L B:=by
    rw [←FieldMoments.pow_add,←FieldMoments.pow_add];congr 1;omega
  calc _=(powK L (j+1)*powK L (B-g))*(I.cast (powerSum A 1 (j+1))*I.cast (powerSum A 1 (B-g))):=by ac_rfl
       _=_:=by rw [pows];dsimp only [I];ac_rfl

omit hq in
private theorem sub_rearrange (z y T a b v w : R) (zi : (z-T)*v=1) (yi:(y-T)*w=1) :
    a-b=(z-T)*(v*a-w*b)+(z-y)*(w*b) := by
  rw [mul_sub,←mul_assoc (z-T) v,zi,one_mul]
  have id:(z-T)=(z-y)+(y-T):=by rw [sub_chain]
  rw [id,add_mul,←mul_assoc (y-T) w,yi,one_mul]
  simp only [sub_eq_add_neg,neg_same one hd A size]
  symm
  calc _=a+(b+((z+y)*(w*b)+(z+y)*(w*b))):=by ac_rfl
       _=_:=by rw [char_two one hd A size,add_zero]

private theorem node_digit {B g H t V:Nat} (hg:∃i,g=2^i) (hH:∃i,H=2^i) (pB:∃i,B=2^i)
    (gh:g<H) (hB:H<B) (BV:2*B≤V) (k l j i:Nat)
    (bg:B=q₀^(k+1)*g) (bh:B=q₀^(l+1)*H) (a:j+1=t+g) (b:i+1=t+H)
    (room:j+1<B-H) (v w:R) (vi:(powK θ g-powK θ V)*v=1) (wi:(powK θ H-powK θ V)*w=1)
    (ord:FractionOrder hd (v*strictTerm (nodes one hd hq) (powK θ q₀) k g j-
      w*strictTerm (nodes one hd hq) (powK θ q₀) l H i) ((V:Int)-(H:Int)-(q₀*t:Nat))) :
    ∃u,B-(j+1)-H=2^u := by
  let N:=nodes one hd hq
  let y:=powK θ q₀
  let T:=powK θ V;let z:=powK θ g;let Z:=powK θ H;let Y:=powK θ B
  let A₀:=(z-Y)*(incl one hd).cast (powerSum A 1 (j+1))
  let A₁:=(Z-Y)*(incl one hd).cast (powerSum A 1 (i+1))
  let L:=ell N 1
  have vB:B<V:=by omega
  have byy:FractionOrder hd (Z-Y) (-(B:Int)):=by
    exact sub_lower one hd (Or.inr ⟨_,theta_power_order one hd H,by omega⟩) (theta_power_order one hd B) (i:=-(B:Int)) (j:=-(H:Int)) (by omega)
  have zy:FractionOrder hd (z-Z) (-(H:Int)):=by
    exact sub_lower one hd (Or.inr ⟨_,theta_power_order one hd g,by omega⟩) (theta_power_order one hd H) (i:=-(H:Int)) (j:=-(g:Int)) (by omega)
  have zt:FractionOrder hd (z-T) (-(V:Int)):=by
    exact sub_lower one hd (Or.inr ⟨_,theta_power_order one hd g,by omega⟩) (theta_power_order one hd V) (i:=-(V:Int)) (j:=-(g:Int)) (by omega)
  have lo:FractionOrder hd L (-(q₀:Int)):=by
    have m:=fracOrder_neg one hd (bracket_order one hd hq 0)
    simpa only [show L=(-bracket q₀ θ 1)*1 from rfl,mul_one,Nat.zero_add,Nat.pow_one] using m
  have ord' : FractionOrder hd (powK L t*(v*A₀-w*A₁)) ((V:Int)-(H:Int)-(q₀*t:Nat)):=by
    rw [strictTerm_first one hd A size hq hg k j bg (by omega) a,strictTerm_first one hd A size hq hH l i bh (by omega) b] at ord
    have id:powK L t*(v*A₀-w*A₁)=v*(powK L t*A₀)-w*(powK L t*A₁):=by rw [mul_sub];congr 1 <;> ac_rfl
    rw [id];exact ord
  have nz : v*A₀-w*A₁≠0:=by intro eq;rw [eq,mul_zero] at ord';exact fracOrder_nonzero one hd ord' rfl
  obtain ⟨e,oe⟩:=fracOrder_exists one hd nz
  have ee:=order_unique ord' (fracOrder_mul one hd (fracOrder_pow one hd lo t) oe)
  have trueOrder : e=(V:Int)-(H:Int):=by rw [Int.neg_mul,←Int.natCast_mul] at ee;omega
  rw [trueOrder] at oe
  have base:=fracOrder_mul one hd zt oe
  have wb:=inverse_gap_order one hd (by omega:H<V) w wi
  have tail:=embed_order one hd (degreeOrder_spec A one hd (by omega:0<i+1) 1)
  have corr:=fracOrder_mul one hd zy (fracOrder_mul one hd wb (fracOrder_mul one hd byy tail))
  have bd : FractionOrder hd (A₀-A₁) (-(H:Int)) := by
    rw [sub_rearrange one hd A size z Z T A₀ A₁ v w vi wi]
    let U:=(z-T)*(v*A₀-w*A₁);let E:=(z-Z)*(w*A₁)
    change FractionOrder hd (U+E) (-(H:Int))
    have ordU:FractionOrder hd U (-(H:Int)):=by rw [show -(H:Int)= -(V:Int)+((V:Int)-(H:Int)) by omega];exact base
    have win:=fracOrder_sub one hd ordU (fracOrder_neg one hd corr) (by omega)
    simpa only [sub_eq_add_neg,negneg] using win
  let c:=B-(j+1)-H
  have ci:0<c:=by dsimp[c];omega
  have tr:=positive_trace_identity one hd A size hq hg hH pB a b (c:=c) (by dsimp[c];omega) (by dsimp[c];omega)
  change A₀-A₁=(z-Z)*(powK θ c+powK (θ+1) c) at tr
  obtain ⟨u,hc⟩:=degree_one_trace_order one hd A size ci
  rw [tr] at bd
  have e:=order_unique bd (fracOrder_mul one hd zy hc)
  exact ⟨u,by change c=2^u;omega⟩

/-- Equal-depth, positive-offset canonical residuals are separated in
characteristic two, including after any common prefix. -/
theorem binary_canonical_positive {B g H t:Nat} (hg:∃d,g=2^d) (hh:∃d,H=2^d)
    (k l:Nat) (bg:B=q₀^(k+1)*g) (bh:B=q₀^(l+1)*H) (gh:g<H) (hb:H<B)
    (r j i:Nat) (pr:0<r) (a:j+1=t+g) (b:i+1=t+H) (pt:0<t) (lam:K) (nz:lam≠0)
    (P:Word) (pp:Positive P)
    (per:Analytic.Jets.PeriodLine q₀ (B*q₀^r+t) (strictResidual A (j+1) (i+1) (word q₀ B g r) (word q₀ B H r) lam)) :
    zeta A (P++(j+1)::word q₀ B g r)≠scale lam (zeta A (P++(i+1)::word q₀ B H r)) := by
  obtain ⟨G,ge⟩:=hg
  obtain ⟨M,me⟩:=hh
  let κ:=k+G
  have eB:B=2^(κ+1):=by
    rw [bg,size,ge,←Nat.pow_add];congr 1;dsimp only [κ];omega
  have powB : ∃n,B=2^n:=⟨κ+1,eB⟩
  have bs:B=q₀*2^κ:=by rw [eB,size,Nat.pow_succ']
  have ps:0<2^κ:=Nat.pow_pos (by decide)
  obtain ⟨v,w,vi,wi,F,bd,eq⟩:=head_reduced_of_period one hd A prime_two (f:=1) size hq ⟨G,ge⟩ ⟨M,me⟩ gh hb k l r j i bg bh bs ps a b lam per
  have top : 2*B≤B*q₀^r:=by
    have h:q₀≤q₀^r:=by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega:0<q₀) (show 1≤r by omega)
    rw [Nat.mul_comm B];exact Nat.mul_le_mul_right B (by omega)
  have bud:(q₀-1)*((2^κ+t)/(q₀-1))≤2^κ+t:=by rw [Nat.mul_comm];exact Nat.div_mul_le_self ..
  have bounds:=strict_head_bounds one hd A prime_two (f:=1) size hq ⟨G,ge⟩ ⟨M,me⟩ bs top gh hb k l j i bg bh a b lam nz v w vi wi pt bud F bd eq
  have od:=first_difference one hd A prime_two (f:=1) size hq bs top gh hb k l j i bg bh a b lam nz v w vi wi pt bud F bd eq
  obtain ⟨u,uc⟩:=node_digit one hd A size hq ⟨G,ge⟩ ⟨M,me⟩ powB gh hb top k l j i bg bh a b bounds.2.1 v w vi wi od.2
  have below {n:Nat} (under:2^n<B) : n≤κ:=by
    apply Nat.le_of_not_gt;intro over
    have h:=Nat.pow_le_pow_right (by decide:0<2) (show κ+1≤n by omega)
    rw [←eB] at h;omega
  have ij:G<M:=by
    apply Nat.lt_of_not_ge;intro flip
    have h:=Nat.pow_le_pow_right (by decide:0<2) flip
    rw [←ge,←me] at h;omega
  have gap:2^u<B:=by omega
  have pos:0<2^(κ+1)-2^u-2^M:=by rw [←eB,←me];omega
  have res:=binary_canonical_dyadic_complement one hd A hq size κ G M u ij (below (me ▸ hb)) (below gap) r P pp pos
  dsimp only at res
  rw [←eB,←me,←ge,show B-2^u-H=j+1 by omega,show B-2^u-g=i+1 by omega] at res
  rw [bounds.1,show scale 1 (zeta A (P++(i+1)::word q₀ B H r))=zeta A (P++(i+1)::word q₀ B H r) by apply Series.ext;funext n;exact one_mul _]
  exact res

end MZV.ThakurGauss
