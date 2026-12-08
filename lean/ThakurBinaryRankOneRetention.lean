import ThakurBinaryRankOneProfile
import ThakurBinarySingletonDoubleComparison

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurVisibility ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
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
include size

private theorem origin_root_one {W:Word} (ne:W≠[]) (P:Poly R)
    (rep:Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) P) :
    HasRoot P θ 1 := by
  have ev: (Polynomial.evaluate (iterate q₀ θ 0)).cast P=0:=by
    rw [rep.2.2 0];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 0 W (List.length_pos_iff.mpr ne),(incl one hd).zero,mul_zero]
  obtain ⟨t,h⟩:=divide_root θ P ev
  exact ⟨t,by rw [powK,powK,mul_one];exact h⟩

theorem binary_rank_one_bound {W:Word} (ne:W≠[]) (pw:Positive W)
    (all:∀U T,W=U++T→T≠[]→Weak.Eulerian A T) (P:Poly R)
    (rep:Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) P) :
    ChartBound one hd ((dilate y₁).cast P.val) (binaryLevel W) := by
  obtain ⟨U,c,rfl⟩:=Thakur.FrobeniusDescent.snoc_of_nonempty ne
  by_cases e:U=[]
  · subst U;dsimp only [List.nil_append] at *
    obtain ⟨δ,od,close⟩:=binary_rank_one_singleton one hd A size c (pw c (by simp)) (all [] _ rfl (by simp)) P rep
    exact agree_bound one hd close (chart_monomial one hd od _)
  · obtain ⟨V,b,rfl⟩:=Thakur.FrobeniusDescent.snoc_of_nonempty e
    simp only [List.append_assoc,List.singleton_append] at *
    obtain ⟨_,_,bd,_⟩:=binary_rank_one_profile one hd A size V b c pw all P rep
    exact bd

/-- A retained common letter imposes at least ceil(w/2) zeros at the
first positive node on the leading forcing when its opposite lies strictly higher. -/
theorem binary_retained_rank_one {I J:Word} (a b k:Nat)
    (ni:1<I.length) (nj:J≠[]) (P Q:Poly R)
    (rp:Represents one hd hq I.sum (fun n=>cutoff (powerSum A) n I) P)
    (rq:Represents one hd hq J.sum (fun n=>cutoff (powerSum A) n J) Q)
    (wt:a+1+I.sum=b+1+J.sum)
    (first:Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J 1))
    (second:Analytic.Jets.PeriodLine q₀ (k+1+(a+1+I.sum)) (strictResidual A (k+1) (k+1) ((a+1)::I) ((b+1)::J) 1))
    {s:Int} {m:Nat}
    (win:ChartBound one hd ((dilate y₁).cast (headPoly one hd hq a*P).val) s)
    (jet:LayerJet one hd ((nodeTaylor one hd y₁).cast (headPoly one hd hq a*P)) s m)
    (other:ChartBound one hd ((dilate y₁).cast (headPoly one hd hq b*Q).val) (s+1)) :
    a+1+I.sum≤2*m := by
  let W:=a+1+I.sum;let u:=k+1+W;let h:=headPoly one hd hq
  let F:=h a*P-h b*Q;let D:=scaleMap one hd y₁;let T:=nodeTaylor one hd y₁
  let E:=Polynomial.evaluate y₁
  obtain ⟨g,z,bg,bz,eg,ez,rg,rz,_,_⟩:=retained_gauges one hd A prime_two (f:=1) size hq a b k 0 1 P Q rp rq wt (by omega)
    (origin_root_one one hd A size (List.length_pos_iff.mp (by omega)) P rp) (origin_root_one one hd A size nj Q rq) first second
  rw [(base one hd).one,Polynomial.consts.one,one_mul] at eg
  let G:=strictPolynomial one hd W g;let Z:=strictPolynomial one hd u z
  have ng:E.cast G=0:=by
    rw [rg.2.2 1];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 1 ((a+1)::I) (by simp;omega),
      cutoff_eq_zero_of_lt_length _ 1 ((b+1)::J) (by simp;exact List.length_pos_iff.mpr nj),mul_zero,sub_eq_add_neg,neg_zero,add_zero,(incl one hd).zero,mul_zero]
  have nz:E.cast Z=0:=by
    rw [rz.2.2 1];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 1 ((k+1)::(a+1)::I) (by simp),
      cutoff_eq_zero_of_lt_length _ 1 ((k+1)::(b+1)::J) (by simp),mul_zero,sub_eq_add_neg,neg_zero,add_zero,(incl one hd).zero,mul_zero]
  have fv:E.cast (h a*P)=0:=by
    rw [E.mul,rp.2.2 1];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 1 I ni,(incl one hd).zero,mul_zero,mul_zero]
  have ag:AgreeAt one hd (D.cast F).val (D.cast (h a*P)).val s:=by
    change AgreeAt one hd ((dilate y₁).cast ((h a*P).val-(h b*Q).val)) _ _;rw [map_sub]
    exact agree_sub one hd other
  have fbd:=agree_bound one hd ag win
  have ev:Lower one hd (E.cast F) (s+1):=by
    have z:=value_one_bound one hd (D.cast (h b*Q)) other
    rw [show (Polynomial.evaluate (1:R)).cast (D.cast (h b*Q))=E.cast (h b*Q) from scaled_eval ..] at z
    rw [show E.cast F=E.cast (h a*P)-E.cast (h b*Q) from map_sub ..,fv,sub_eq_add_neg,zero_add];exact z.neg one hd
  have bs:=retained_level one hd (d:=1) hq g F bg eg s (Or.inl ng) fbd
  have approx:=drop_top_correction one hd (D.cast G) (D.cast F) _ _ s bs.2
    (Or.inl ((scaled_eval ..).trans ng)) (by rw [show (Polynomial.evaluate (1:R)).cast (D.cast F)=E.cast F from scaled_eval ..];exact ev)
  have cmp:=reflection_agrees one hd (D.cast G) (-(D.cast (h a*P))) (agree_trans one hd approx (agree_neg one hd ag))
  rw [ScalarMap.neg] at cmp
  have gjet:LayerJet one hd (T.cast G) s m:=LayerJet.of_agree one hd cmp (jet.negate one hd)
  let t:Int:=(next (k+1):Int)-(2*(k+1):Nat)
  obtain ⟨hb,ho⟩:=binary_rank_one_head one hd A size k
  have bF:ChartBound one hd ((dilate y₁).cast (h k*G).val) (t+s):=by
    change ChartBound one hd ((dilate y₁).cast ((h k).val*G.val)) _;rw [(dilate y₁).mul];exact chart_mul one hd hb bs.1
  have bz':=retained_level one hd (d:=1) hq z (h k*G) bz ez (t+s) (Or.inl nz) bF
  have Wp:0<W:=by dsimp[W];omega
  have roots:RootsThrough q₀ θ (W-1) 1 (h k*G):=by
    intro i il;have z:i=0:=by omega
    subst i;refine ⟨W,by simp;omega,?_⟩
    exact root_product (show HasRoot G θ W from ⟨g,rfl⟩) _
  have full:=gauge_roots one hd (ambient_frobenius one hd A prime_two (f:=1) size hq).2
    (by dsimp [u];omega:W-1+1≤u) z (h k*G) ez roots
  obtain ⟨r,rb,root⟩:=full 1 (by decide)
  have jets:=retained_jet_transfer one hd y₁ (h k) G Z t s r _ _ hb bs.1 ho (Or.inl ng) (Or.inl nz) root bz'.2
  have mr:r≤m:=by
    apply Nat.le_of_not_gt;intro bad
    have lo:=exact_le_lower one hd gjet.leading (jets m bad);omega
  rw [size,Nat.pow_one] at rb
  change W≤2*m;omega

end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length
local notation "R" => Coefficient C.one C.domain
local notation "y₁" => iterate q₀ (theta C.one C.domain) 1
local instance : CutoffRing R := ambientRing C.one C.domain
include size h sp zr lr

/-- In a nonempty common prefix, unequal first-chart levels bound the
whole residual weight by the rounded successor of the winning penultimate letter. -/
theorem binary_retained_penultimate {P I J U:Word} {a b e c:Nat} (np:P≠[]) (split:I=U++[e,c])
    (pi:Positive I) (pj:Positive J) (nj:J≠[]) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (lower:level ((a+1)::I)<level ((b+1)::J)) (col:FamilyCollision C P I J a b) :
    a+1+I.sum≤Terminal.terminalOrder 2 2 (next e) := by
  let one:=C.one;let hd:=C.domain;let A:=C.A;let hq:=C.large
  letI : CutoffRing (Coefficient one hd):=ambientRing one hd
  let H:=headPoly one hd hq
  have ni:I≠[]:=by rw[split];simp
  have allI (L T:Word) (z:I=L++T) (_:T≠[]):Weak.Eulerian A T:=C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pi z ei
  have allJ (L T:Word) (z:J=L++T) (_:T≠[]):Weak.Eulerian A T:=C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pj z ej
  obtain ⟨S,rs⟩:=strict_cutoffs one hd A prime_two (f:=1) size hq I pi allI
  obtain ⟨T,rt⟩:=strict_cutoffs one hd A prime_two (f:=1) size hq J pj allJ
  have triv {x:K} (nz:x≠0):x=1:=by have f:=fermat A one hd nz;change powK x (q₀-1)=1 at f;rw [size] at f;change x*1=1 at f;simpa only [mul_one] using f
  obtain ⟨x,nx,first⟩:=col.forward;rw [triv nx] at first
  have scale1 (s:Series K):scale 1 s=s:=by apply Series.ext;funext j;exact one_mul _
  have direct:zeta A (P++(a+1)::I)=scale 1 (zeta A (P++(b+1)::J)):=by
    rw [scale1];rcases col.link.2.2.2.2 with ⟨x,nx,l⟩|⟨x,nx,l⟩ <;> rw [triv nx,scale1] at l
    · exact l
    · exact l.symm
  obtain ⟨F,t,z⟩:=Thakur.FrobeniusDescent.snoc_of_nonempty np
  have pt:=col.pref t (z ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:t≠0)
  have second:=C.strict_period_retained prime_two (f:=1) size h sp zr lr z (by omega:0<a+1) (by omega:0<b+1)
    pi pj col.pref col.weight ei ej direct
  change Analytic.Jets.PeriodLine q₀ ((k+1+0)+(a+1+I.sum)) (strictResidual A (k+1) (k+1) ((a+1)::I) ((b+1)::J) 1) at second
  rw [Nat.add_zero] at second
  have pjet:=binary_rank_one_profile one hd A size U e c (split ▸ pi) (split ▸ allI) S (split ▸ rs)
  rw [←split] at pjet
  obtain ⟨m,tm,bc,jc⟩:=pjet
  have bd:=binary_rank_one_bound one hd A size nj pj allJ T rt
  obtain ⟨ha,va⟩:=binary_rank_one_head one hd A size a
  obtain ⟨hb,_⟩:=binary_rank_one_head one hd A size b
  let s:=binaryLevel ((a+1)::I);let t:=binaryLevel ((b+1)::J)
  have st:s<t:=by
    change (level ((a+1)::I):Int)-(2*((a+1)::I).sum:Nat)<(level ((b+1)::J):Int)-(2*((b+1)::J).sum:Nat)
    simp only [List.sum_cons,col.weight];omega
  have win:ChartBound one hd ((dilate y₁).cast (H a*S).val) s:=by
    change ChartBound one hd ((dilate y₁).cast ((H a).val*S.val)) _
    rw [(dilate y₁).mul,show s=_ from binaryLevel_cons ni (a+1)];exact chart_mul one hd ha bc
  have lose:ChartBound one hd ((dilate y₁).cast (H b*T).val) (s+1):=by
    apply chart_mono one hd _ (show s+1≤t by omega)
    change ChartBound one hd ((dilate y₁).cast ((H b).val*T.val)) _
    rw [(dilate y₁).mul,show t=_ from binaryLevel_cons nj (b+1)];exact chart_mul one hd hb bd
  have jwin:LayerJet one hd ((nodeTaylor one hd y₁).cast (H a*S)) s m:=by
    rw [ScalarMap.mul,show s=_ from binaryLevel_cons ni (a+1)]
    apply LayerJet.mul_unit one hd (reflection_bound one hd ((scaleMap one hd y₁).cast (H a)) ha) _ jc
    change FractionOrder hd (((nodeTaylor one hd y₁).cast (H a)).coeff 0) _;rw [nodeTaylor_zero];exact va
  have cap:=binary_retained_rank_one one hd A size a b k (by rw[split];simp) nj S T rs rt col.weight first second win jwin lose
  exact tm ▸ cap

/-- A proper binary singleton tail cannot collide with a double proper tail. -/
theorem binary_singleton_double_impossible {P J:Word} {a b c:Nat} (pc:0<c) (pj:Positive J)
    (ej:Weak.Eulerian C.A J) (fam:DyadicFamily J) (len:J.length=2)
    (term:lastOrder [c]=lastOrder J) (col:FamilyCollision C P [c] J a b) : False := by
  obtain ⟨i,_,_,_,_,lev,tm,_,pref,low⟩:=C.binary_singleton_double_reduction size pc fam len term col
  have above:=C.binary_singleton_double_above size h sp zr lr pc pj fam len term col
  have ps:Positive [c]:=by intro x hx;exact (List.mem_singleton.mp hx).symm ▸ pc
  have ec:=EvenSingleton.singleton_eulerian C.one C.domain C.A prime_two (f:=1) size C.large pc (by rw [size];exact Nat.one_dvd _)
  cases J with
  | nil=>simp at len
  | cons u J=>cases J with
    | nil=>simp at len
    | cons v J=>
      have z:J=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
      subst J
      have bound:=C.binary_retained_penultimate size h sp zr lr pref (U:=[]) (e:=u) (c:=v) rfl pj ps (by simp) ej ec low col.swap
      have nx:next u=2^i:=by change next u+0=2^i at lev;omega
      change b+1+[u,v].sum≤_ at bound;rw [nx,order_power,← col.weight] at bound
      change a+1+(c+0)≤2*2^i at bound
      omega

end MZV.ValueAlgebra.Context
