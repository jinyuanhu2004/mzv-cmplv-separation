import ThakurBinaryRankOneJet

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurVisibility ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
variable (A:Alphabet K) (size:A.elems.length=2)
local notation "q₀" => A.elems.length
omit [CutoffRing K] in
include size in
private theorem binary_large : 1<A.elems.length := by omega
local notation "hq" => binary_large A size
local notation "y₁" => iterate q₀ θ 1

noncomputable def binaryLevel (W:Word) : Int := (level W:Int)-(2*W.sum:Nat)

theorem binaryLevel_cons {T:Word} (ne:T≠[]) (a:Nat) :
    binaryLevel (a::T)=((next a:Int)-(2*a:Nat))+binaryLevel T := by
  rw [binaryLevel,level_cons ne,List.sum_cons,Nat.mul_add];simp only [binaryLevel,Int.natCast_add];omega

include size
theorem binary_strict_equation {T:Word} (a:Nat) {S G:Poly R}
    (rep:Represents one hd hq T.sum (fun n=>cutoff (powerSum A) n T) S)
    (rg:Represents one hd hq ((a+1)::T).sum (fun n=>cutoff (powerSum A) n ((a+1)::T)) G)
    (eul:Weak.Eulerian A ((a+1)::T)) :
    let w:=a+1+T.sum
    ∃g:Poly R,G=strictPolynomial one hd w g ∧ Analytic.Bounded g.val (w/(q₀-1)) ∧
      spread q₀ g.val=powK (nodeFactor 1 θ) w*g.val+(headPoly one hd hq a*S).val := by
  let w:=a+1+T.sum;let Xn:=fun n=>powerSum A n (a+1)*cutoff (powerSum A) n T
  have lim : Analytic.Weak.Limit (degreeSum Xn) (zeta A ((a+1)::T)):=by
    intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
    dsimp only [Xn];rw [strict_step];exact zeta_coefficient_stable A T (by omega) (by omega)
  obtain ⟨⟨g,gb,rat,eq⟩,nodes⟩:=head_gauge one hd A prime_two (f:=1) size hq a T.sum _ S rep.1 rep.2.1 rep.2.2 _ lim (Or.inr eul)
  let H:Poly R:=⟨g,w/(q₀-1),gb⟩
  refine ⟨H,?_,gb,eq⟩
  apply represents_unique one hd hq rg
  have v:=(finite_gauge_nodes one hd hq (by dsimp[w];omega:0<w) (headPoly one hd hq a*S) Xn g gb rat eq nodes).1
  simpa only [Xn,strict_step] using v

theorem binary_rank_one_head (a:Nat) :
    let H:=headPoly one hd hq a;let l:Int:=(next (a+1):Int)-(2*(a+1):Nat)
    ChartBound one hd ((dilate y₁).cast H.val) l ∧ FractionOrder hd ((Polynomial.evaluate y₁).cast H) l := by
  dsimp only;rw [head_val,chart_dilation,head_at]
  have v:=all_charts_attained one hd A prime_two (f:=1) size hq 1 a
  rw [binary_cost A one hd size (by omega),show cost (a+1) 1=next (a+1) by change 0+next (a+1)=next (a+1);omega,
    show ellDegree q₀ 1=2 by rw [size];rfl] at v
  exact v

theorem binary_rank_one_singleton (c:Nat) (pos:0<c) (eul:Weak.Eulerian A [c]) (P:Poly R)
    (rep:Represents one hd hq [c].sum (fun n=>cutoff (powerSum A) n [c]) P) :
    ∃δ,FractionOrder hd δ (binaryLevel [c]) ∧
      AgreeAt one hd ((dilate y₁).cast P.val) (monomial (2*c) δ) (binaryLevel [c]) :=by
  have ps:Positive [c]:=by intro z hz;simpa only [List.mem_singleton.mp hz] using pos
  have all (L T:Word) (spl:[c]=L++T) (nt:T≠[]) : Weak.Eulerian A T:=by
    cases L with
    | nil=>exact (List.nil_append T ▸ spl) ▸ eul
    | cons b L=>have v:=congrArg List.length spl;simp only [List.length_cons,List.length_nil,List.length_append] at v
                have z:0<T.length:=List.length_pos_iff.mpr nt;omega
  obtain ⟨G,rg,δ,ord,close⟩:=strict_monomial one hd A prime_two (f:=1) size hq [c] ps all 1 (by decide) (by simp)
  have eq:P=G:=represents_unique one hd hq rep rg
  have w:[c].sum=c:=by simp
  have v:minChainOrder (degreeOrder A one hd) [c]=0:=by rw [stairs_real A one hd size ps];rfl
  have num:q₀*([c].sum/(q₀-1))=2*c:=by rw [size,w];simp
  have ell:ellDegree q₀ 1=2:=by rw [size];rfl
  rw [num,v,ell] at close;rw [v,ell] at ord
  exact ⟨δ,ord,eq ▸ close⟩

private theorem zero_at_one {W:Word} (deep:1<W.length) (G:Poly R)
    (rep:Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) G) :
    (Polynomial.evaluate y₁).cast G=0 := by
  rw [rep.2.2 1];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 1 W deep,(incl one hd).zero,mul_zero]

/-- The positive-rank-one leading polynomial has the exact penultimate
multiplicity for any binary Eulerian word of depth at least two. -/
theorem binary_rank_one_profile (L:Word) (b c:Nat) (pos:Positive (L++[b,c]))
    (all:∀U T,L++[b,c]=U++T→T≠[]→Weak.Eulerian A T) (P:Poly R)
    (rep:Represents one hd hq (L++[b,c]).sum (fun n=>cutoff (powerSum A) n (L++[b,c])) P) :
    ∃m,2*m=Terminal.terminalOrder 2 2 (next b) ∧
      ChartBound one hd ((dilate y₁).cast P.val) (binaryLevel (L++[b,c])) ∧
      LayerJet one hd ((nodeTaylor one hd y₁).cast P) (binaryLevel (L++[b,c])) m := by
  induction L generalizing P with
  | nil=>
    dsimp only [List.nil_append] at *
    have pc:=pos c (by simp);have pb:=pos b (by simp)
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:b≠0)
    have ps:Positive [c]:=fun x hx=>pos x (List.mem_cons_of_mem _ hx)
    have sub (U T:Word) (z:[c]=U++T) (ne:T≠[]) : Weak.Eulerian A T:=all ((a+1)::U) T (by change (a+1)::[c]=(a+1)::(U++T);rw [z]) ne
    obtain ⟨S,rs⟩:=strict_cutoffs one hd A prime_two (f:=1) size hq [c] ps sub
    obtain ⟨δ,od,tail⟩:=binary_rank_one_singleton one hd A size c pc (sub [] _ rfl (by simp)) S rs
    obtain ⟨n,j,t,gap,last,ot,head⟩:=binary_first_head_monomial one hd A size a
    let F:=headPoly one hd hq a*S;let w:=a+1+[c].sum
    let v:=binaryLevel [a+1,c]
    have lev:((next (a+1):Int)-(2*(a+1):Nat))+binaryLevel [c]=v:=(binaryLevel_cons (by simp) (a+1)).symm
    let cd:R:=@HMul.hMul R R R inferInstance t δ
    have ord:FractionOrder hd cd v:=lev ▸ fracOrder_mul one hd ot od
    have prod:AgreeAt one hd ((dilate y₁).cast F.val) (monomial (n+2*c) cd) v:=by
      change AgreeAt one hd ((dilate y₁).cast ((headPoly one hd hq a).val*S.val)) _ _
      rw [(dilate y₁).mul,←lev];exact chart_mono_product one hd ot od head tail
    obtain ⟨g,pg,bg,eq⟩:=binary_strict_equation one hd A size a rs rep (all [] _ rfl (by simp))
    have at1: (Polynomial.evaluate y₁).cast P=0:=zero_at_one one hd A size (by simp) P rep
    have bound:=agree_bound one hd prod (chart_monomial one hd ord _)
    have base:=retained_level one hd (d:=1) hq g F bg eq v (Or.inl (pg ▸ at1)) bound
    rw [←pg] at base
    have cap:q₀*(w/(q₀-1))=n+2*c+2^j:=by dsimp[w];rw [size];simp only [Nat.reduceSub,Nat.div_one,List.sum_cons,List.sum_nil,Nat.add_zero];omega
    have ag:=agree_trans one hd base.2 (agree_correct one hd (G:=monomial _ _) prod)
    change AgreeAt one hd ((dilate y₁).cast P.val) (monomial (q₀*(w/(q₀-1))) _-monomial (n+2*c) cd) v at ag
    rw [cap] at ag
    have van:(Polynomial.evaluate (1:R)).cast ((scaleMap one hd y₁).cast P)=0:=(scaled_eval one hd y₁ P).trans at1
    have fr:Frobenius (Series R) 2:=size ▸ (ambient_frobenius one hd A prime_two (f:=1) size hq).2
    exact ⟨_,last,base.1,dyadic_boundary_jet one hd fr ((scaleMap one hd y₁).cast P) _ j _ _ _ ord ag (Or.inl van)⟩
  | cons x L ih=>
    let W:=L++[b,c]
    have px:=pos x (by simp)
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:x≠0)
    have pW:Positive W:=fun t ht=>pos t (List.mem_cons_of_mem _ ht)
    have sub (U T:Word) (z:W=U++T) (ne:T≠[]) : Weak.Eulerian A T:=
      all ((a+1)::U) T (by change (a+1)::W=(a+1)::(U++T);rw [z]) ne
    obtain ⟨S,rs⟩:=strict_cutoffs one hd A prime_two (f:=1) size hq W pW sub
    obtain ⟨m,tm,chart,jet⟩:=ih pW sub S rs
    let H:=headPoly one hd hq a;let F:=H*S;let w:=a+1+W.sum;let v:=binaryLevel ((a+1)::W)
    let h:Int:=(next (a+1):Int)-(2*(a+1):Nat)
    have wlen:1<W.length:=by simp [W]
    have lev:h+binaryLevel W=v:=(binaryLevel_cons (List.length_pos_iff.mp (by omega:0<W.length)) _).symm
    obtain ⟨g,pg,bg,eq⟩:=binary_strict_equation one hd A size a rs rep (all [] _ rfl (by simp))
    obtain ⟨hb,ho⟩:=binary_rank_one_head one hd A size a
    have fb:ChartBound one hd ((dilate y₁).cast F.val) v:=by
      change ChartBound one hd ((dilate y₁).cast (H.val*S.val)) _
      rw [(dilate y₁).mul,←lev];exact chart_mul one hd hb chart
    have p0:(Polynomial.evaluate y₁).cast P=0:=zero_at_one one hd A size (by simp) P rep
    have f0:(Polynomial.evaluate y₁).cast F=0:=by rw [ScalarMap.mul,zero_at_one one hd A size wlen S rs,mul_zero]
    have base:=retained_level one hd (d:=1) hq g F bg eq v (Or.inl (pg ▸ p0)) fb
    rw [←pg] at base
    let D:=scaleMap one hd y₁
    have ag:=drop_top_correction one hd (D.cast P) (D.cast F) _ _ v base.2 (Or.inl ((scaled_eval ..).trans p0)) (Or.inl ((scaled_eval ..).trans f0))
    have rf:=reflection_agrees one hd (D.cast P) (-(D.cast F)) ag
    rw [ScalarMap.neg] at rf
    change AgreeAt one hd ((nodeTaylor one hd y₁).cast P) (-((nodeTaylor one hd y₁).cast F)) v at rf
    have hj:FractionOrder hd (((nodeTaylor one hd y₁).cast H).coeff 0) h:=by rw [nodeTaylor_zero];exact ho
    have full:=LayerJet.mul_unit one hd (reflection_bound one hd (D.cast H) hb) hj jet
    rw [lev] at full
    refine ⟨m,tm,base.1,LayerJet.of_agree one hd rf ?_⟩
    rw [show (nodeTaylor one hd y₁).cast F=(nodeTaylor one hd y₁).cast H*(nodeTaylor one hd y₁).cast S from ScalarMap.mul ..]
    exact full.negate one hd

end MZV.ThakurGauss
