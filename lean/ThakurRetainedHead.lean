import ThakurRetainedJets
import ThakurEvenCollision
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {L:Type v} [CutoffRing L] : Std.Associative (fun a b:L=>a*b):=⟨mul_assoc⟩
private local instance {L:Type v} [CutoffRing L] : Std.Commutative (fun a b:L=>a*b):=⟨mul_comm⟩
private theorem agree_self (P:Series R) (v:Int):AgreeAt one hd P P v:=by
  unfold AgreeAt;rw [sub_eq_add_neg,add_neg];exact fun _=>Or.inl rfl

variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size:A.elems.length=p^f) (hq:1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq
/-- The second-chart obstruction on the single real head polynomial. It
includes no hypotheses concerning the Gauss levels of the two forcings. -/
theorem retained_head_constraint (c a b k : Nat) (J : Word) (len:J.length=2)
    (pc:0<c) (dc:q₀-1∣c) (pos:Positive J)
    (all : ∀u T,J=u++T→T≠[]→Thakur.Weak.Eulerian A T)
    (lam:K) (nz:lam≠0)
    (root:∀Q,Represents one hd hq J.sum (fun n=>cutoff (powerSum A) n J) Q→HasRoot Q θ (c+1))
    (wt : a+1+[c].sum=b+1+J.sum)
    (first : Analytic.Jets.PeriodLine q₀ (a+1+[c].sum) (strictResidual A (a+1) (b+1) [c] J lam))
    (second : Analytic.Jets.PeriodLine q₀ (k+1+(a+1+[c].sum))
      (strictResidual A (k+1) (k+1) [a+1,c] ((b+1)::J) lam))
    (below : degreeOrder A one hd (b+1) 2+minChainOrder (degreeOrder A one hd) J<degreeOrder A one hd (a+1) 1) :
    let v:=degreeOrder A one hd;let w:=b+1+J.sum;let e:=ellDegree q₀ 2
    let s:=(v (b+1) 2+minChainOrder v J:Int)-(e*w:Nat)
    let t:=(minChainOrder v J:Int)-(e*J.sum:Nat)
    ∃m top fact, c+1≤q₀^2*m ∧ FractionOrder hd fact t ∧
      ∀i,i<m→Lower one hd (((reflectPoly one hd).cast
        (monoPoly one hd (q₀*(w/(q₀-1))) top+
          monoPoly one hd (q₀*(J.sum/(q₀-1))) fact*chartPolynomial one hd hq 2 b)).coeff i) (s+1) := by
  dsimp only
  let q:=q₀;let E:=ellDegree q 2;let v:=degreeOrder A one hd
  let st:=minChainOrder v J;let w:=b+1+J.sum;let level:=v (b+1) 2+st
  let s:Int:=(level:Int)-(E*w:Nat);let t:Int:=(st:Int)-(E*J.sum:Nat)
  let z:Int:=(v (b+1) 2:Int)-(E*(b+1):Nat)
  let y:=iterate q θ 2
  let D:=scaleMap one hd y
  let h (j:Nat):=headPoly one hd hq j
  let C:=Polynomial.consts.cast ((base one hd).cast lam)
  let m0:=q*(J.sum/(q-1));let m1:=q*(w/(q-1))
  have grow:=SheatsExchange.degree_growth A hp size hq one hd
  have rank: J.length≤2:=Nat.le_of_eq len
  obtain ⟨Q,rq,⟨u,ou,qu⟩⟩:=strict_monomial one hd A hp size hq J pos all 2 (by decide) rank
  obtain ⟨C',dc'⟩:=dc
  have pp:Positive [c]:=fun x hx=>List.mem_singleton.mp hx ▸ pc
  have sj:∀u T, [c]=u++T→T≠[]→Thakur.Weak.Eulerian A T:=by
    rw [dc'];exact singleton_all_euler one hd A hp size hq (by apply Nat.pos_of_ne_zero;intro zz;rw [zz,Nat.mul_zero] at dc';omega)
  obtain ⟨P,rp,mp⟩:=strict_monomial one hd A hp size hq [c] pp sj 2 (by decide) (by simp)
  have pzero:minChainOrder v [c]=0:=by change v c 0+0=0;rw [show v c 0=0 from degreeOrder_zero A one hd pc]
  have pr:=strict_singleton_root one hd A hp size hq pc ⟨C',dc'⟩ P (by simpa using rp)
  have ha (j:Nat): (D.cast (h j)).val=chart one hd hq 2 j:=by
    change (dilate y).cast (h j).val=_;rw [head_val,chart_dilation];rfl
  have L : FractionOrder hd ((base one hd).cast lam) 0 :=
    ⟨constants.cast lam,1,seriesOne one,0,0,(mono_initial nz 0).ord,one_order one,rfl,rfl⟩
  have oo : FractionOrder hd u t:=ou
  let fact:=(base one hd).cast lam*u
  have fo : FractionOrder hd fact t:=by simpa only [Int.zero_add] using fracOrder_mul one hd L oo
  have qa:AgreeAt one hd (D.cast Q).val (monomial m0 u) t:=qu
  have fscale : (D.cast C).val=Lift ((base one hd).cast lam):=dilate_lift y _
  have sr : AgreeAt one hd (Lift ((base one hd).cast lam)) (monomial 0 ((base one hd).cast lam)) 0:=
    agree_self one hd _ _
  have sc : AgreeAt one hd ((D.cast C).val*(D.cast Q).val) (monomial m0 fact) t:=by
    rw [fscale];simpa only [Nat.zero_add,Int.zero_add] using chart_mono_product one hd L oo sr qa
  have head : ChartBound one hd (chart one hd hq 2 b) z:=all_charts one hd A hp size hq 2 b
  have zs:z+t=s:=by dsimp only [z,t,s,level,w];rw [Nat.mul_add E (b+1) J.sum];simp only [Int.natCast_add];omega
  let H:=monoPoly one hd m0 fact*chartPolynomial one hd hq 2 b
  let short:=h a*P;let long:=C*(h b*Q);let F:=short-long
  have long_eq : (D.cast long).val=((D.cast C).val*(D.cast Q).val)*chart one hd hq 2 b:=by
    dsimp only [long];rw [D.mul,D.mul]
    change (D.cast C).val*((D.cast (h b)).val*(D.cast Q).val)=_;rw [ha];ac_rfl
  have lr : AgreeAt one hd (D.cast long).val H.val s:=by
    rw [long_eq];change AgreeAt one hd _ (monomial m0 fact*(chartPolynomial one hd hq 2 b).val) s
    rw [chartPolynomial_series,←zs,Int.add_comm];exact agree_mul one hd sc head
  have hb : ChartBound one hd H.val s:=by
    change ChartBound one hd (monomial m0 fact*(chartPolynomial one hd hq 2 b).val) s
    rw [chartPolynomial_series,←zs,Int.add_comm];exact chart_mul one hd (chart_monomial one hd fo _) head
  have sb : ChartBound one hd (D.cast short).val (s+1):=by
    change ChartBound one hd ((D.cast (h a*P)).val) _;rw [D.mul]
    change ChartBound one hd ((D.cast (h a)).val*(D.cast P).val) _;rw [ha]
    apply chart_mono one hd (chart_mul one hd (all_charts one hd A hp size hq 2 a) (monoAt_bound one hd mp))
    change s+1≤((v (a+1) 2:Int)-(E*(a+1):Nat))+((minChainOrder v [c]:Int)-(E*[c].sum:Nat))
    have growth:=grow (a+1) (by omega) 1 2 (by decide)
    rw [pzero,Int.natCast_zero,Int.zero_sub]
    dsimp only [s,level];rw [show w=a+1+[c].sum from wt.symm,Nat.mul_add E (a+1) [c].sum];change v (b+1) 2+st<v (a+1) 1 at below;change v (a+1) 1<v (a+1) 2 at growth;simp only [Int.natCast_add];omega
  have fa : AgreeAt one hd (D.cast F).val (-H.val) s:=by
    change AgreeAt one hd (D.cast (short-long)).val (-H.val) s;rw [map_sub]
    change AgreeAt one hd ((D.cast short).val-(D.cast long).val) _ s
    rw [sub_eq_add_neg,add_comm];exact agree_trans one hd (agree_add one hd sb) (agree_neg one hd lr)
  have fb : ChartBound one hd (D.cast F).val s:=agree_bound one hd fa (chart_neg one hd hb)
  have data:=retained_chart_constraint one hd A hp size hq c a b k J len pc lam P Q rp rq pr (root Q rq) wt first second level below
  rw [wt] at data
  obtain ⟨m,top,cmb,jets⟩:=data fb
  let T:=monoPoly one hd m1 top
  have eq : AgreeAt one hd (T.val-(D.cast F).val) (T.val+H.val) s:=by
    have e:=agree_correct one hd (G:=T.val) fa
    simpa only [sub_eq_add_neg _ (-H.val),negneg] using e
  have rr:=reflection_agrees one hd (T-D.cast F) (T+H) eq
  refine ⟨m,top,fact,cmb,fo,fun i hi=>?_⟩
  change Lower one hd (((reflectPoly one hd).cast (T+H)).coeff i) (s+1)
  rw [←sub_plus (((reflectPoly one hd).cast (T+H)).coeff i) (((reflectPoly one hd).cast (T-D.cast F)).coeff i)]
  exact ((agree_symm one hd rr) i).add one hd (jets i hi)

omit A hp size hq in
private theorem polynomial_mono_add (i:Nat) (a b:R) :
    monoPoly one hd i (a+b)=monoPoly one hd i a+monoPoly one hd i b:=by
  apply Subtype.ext;apply Series.ext;funext n
  change (if n=i then a+b else 0)=(if n=i then a else 0)+(if n=i then b else 0)
  split <;> simp_all only [if_true,if_false,add_zero]

omit A hp size hq in
private theorem polynomial_mono_lower (i:Nat) (a:R) {t:Int} (lo:Lower one hd a t) :
    ChartBound one hd (monoPoly one hd i a).val t:=by
  intro n;change Lower one hd (if n=i then a else 0) t;split
  · exact lo
  · exact Or.inl rfl

omit A hp size hq in
/-- Remove the common monomial and its coefficient from a two-term
initial model. Evaluation at one determines the correction scalar. -/
theorem remove_head_shift (P : Poly R) (j u m : Nat) (top fact : R) (z t:Int)
    (pm:0<m) (pv:ChartBound one hd P.val z)
    (ev:FractionOrder hd ((Polynomial.evaluate (1:R)).cast P) z)
    (ofact:FractionOrder hd fact t)
    (jets:∀i,i<m→Lower one hd (((reflectPoly one hd).cast (monoPoly one hd (j+u) top+monoPoly one hd j fact*P)).coeff i) (t+z+1)) :
    ∀i,i<m→Lower one hd (((reflectPoly one hd).cast
      (P-monoPoly one hd u ((Polynomial.evaluate (1:R)).cast P))).coeff i) (z+1) := by
  let v:=(Polynomial.evaluate (1:R)).cast P
  let E:=reflectPoly one hd
  let D:=P-monoPoly one hd u v
  let B:=monoPoly one hd j fact
  let A0:=monoPoly one hd (j+u) top+B*P
  let err:=monoPoly one hd (j+u) (top+fact*v)
  have small:Lower one hd (top+fact*v) (t+z+1):=by
    have a:=jets 0 pm
    rw [reflect_constant,(Polynomial.evaluate _).add,(Polynomial.evaluate _).mul,mono_eval_one,mono_eval_one] at a
    exact a
  have eb:=reflection_bound one hd err (polynomial_mono_lower one hd _ _ small)
  have mp:B*monoPoly one hd u v=monoPoly one hd (j+u) (fact*v):=Subtype.ext (Analytic.mono_mul ..)
  have split:A0=B*D+err:=by
    dsimp only [A0,D,err];rw [mul_sub,mp,polynomial_mono_add]
    let x:=B*P;let y:=monoPoly one hd (j+u) (fact*v);let b:=monoPoly one hd (j+u) top
    change b+x=x-y+(b+y)
    rw [add_comm b y,←add_assoc,sub_plus,add_comm]
  have vb:ChartBound one hd D.val z:=chart_add one hd pv (chart_neg one hd (chart_monomial one hd ev u))
  have ub:ChartBound one hd B.val t:=chart_monomial one hd ofact j
  have u0:FractionOrder hd ((E.cast B).coeff 0) t:=by rw [reflect_constant,mono_eval_one];exact ofact
  apply cancel_unit_jets one hd (E.cast B) (E.cast D) t z m (reflection_bound one hd _ ub) (reflection_bound one hd _ vb) u0
  intro i hi
  have jj:=jets i hi
  change Lower one hd ((E.cast A0).coeff i) _ at jj
  rw [split,E.add,E.mul] at jj
  have j':=jj.add one hd ((eb i).neg one hd)
  change Lower one hd (((E.cast B*E.cast D).coeff i+(E.cast err).coeff i)+ -(E.cast err).coeff i) _ at j'
  rwa [add_assoc,add_neg,add_zero] at j'

/-- The sharp surviving condition involves only the long scalar head
at rank two. Its monomial correction is its evaluation at one. -/
theorem retained_normalized_head (c a b k : Nat) (J : Word) (len:J.length=2)
    (pc:0<c) (dc:q₀-1∣c) (pos:Positive J)
    (all : ∀u T,J=u++T→T≠[]→Thakur.Weak.Eulerian A T)
    (lam:K) (nz:lam≠0)
    (root:∀Q,Represents one hd hq J.sum (fun n=>cutoff (powerSum A) n J) Q→HasRoot Q θ (c+1))
    (wt : a+1+[c].sum=b+1+J.sum)
    (first : Analytic.Jets.PeriodLine q₀ (a+1+[c].sum) (strictResidual A (a+1) (b+1) [c] J lam))
    (second : Analytic.Jets.PeriodLine q₀ (k+1+(a+1+[c].sum))
      (strictResidual A (k+1) (k+1) [a+1,c] ((b+1)::J) lam))
    (below : degreeOrder A one hd (b+1) 2+minChainOrder (degreeOrder A one hd) J<degreeOrder A one hd (a+1) 1)
    (db:q₀-1∣b+1) :
    let h:=chartPolynomial one hd hq 2 b
    let s:=(degreeOrder A one hd (b+1) 2:Int)-(ellDegree q₀ 2*(b+1):Nat)
    ∃m, c+1≤q₀^2*m ∧ ∀i,i<m→Lower one hd (((reflectPoly one hd).cast
      (h-monoPoly one hd (q₀*((b+1)/(q₀-1))) ((Polynomial.evaluate (1:R)).cast h))).coeff i) (s+1) := by
  dsimp only
  let q:=q₀;let e:=q-1;let v:=degreeOrder A one hd;let E:=ellDegree q 2;let st:=minChainOrder v J
  let t:Int:=(st:Int)-(E*J.sum:Nat);let z:Int:=(v (b+1) 2:Int)-(E*(b+1):Nat)
  let s:Int:=(v (b+1) 2+st:Int)-(E*(b+1+J.sum):Nat)
  have zs:t+z=s:=by dsimp only [z,t,s];rw [Nat.mul_add E (b+1) J.sum];simp only [Int.natCast_add];omega
  have n : J≠[]:=by intro eq;rw [eq] at len;contradiction
  have dj:e∣J.sum:=(all [] J rfl n).1
  have ep:0<e:=by dsimp[e,q];omega
  have D : (b+1+J.sum)/e=J.sum/e+(b+1)/e:=by
    apply Nat.eq_of_mul_eq_mul_left ep
    rw [Nat.mul_div_cancel' (Nat.dvd_add db dj),Nat.mul_add,Nat.mul_div_cancel' dj,Nat.mul_div_cancel' db,Nat.add_comm]
  obtain ⟨m,top,fact,mb,of,js⟩:=retained_head_constraint one hd A hp size hq c a b k J len pc dc pos all lam nz root wt first second below
  change ∀i,i<m→Lower one hd (((reflectPoly one hd).cast
    (monoPoly one hd (q*((b+1+J.sum)/e)) top+monoPoly one hd (q*(J.sum/e)) fact*chartPolynomial one hd hq 2 b)).coeff i) (s+1) at js
  rw [D,Nat.mul_add,←zs] at js
  have pair:=all_charts_attained one hd A hp size hq 2 b
  have bound:ChartBound one hd (chartPolynomial one hd hq 2 b).val z:=by rw [chartPolynomial_series];exact pair.1
  have eval0:FractionOrder hd ((Polynomial.evaluate (1:R)).cast (chartPolynomial one hd hq 2 b)) z:=by rw [chartPolynomial_one];exact pair.2
  have pm:0<m:=by apply Nat.pos_of_ne_zero;intro zz;rw [zz,Nat.mul_zero] at mb;omega
  exact ⟨m,mb,remove_head_shift one hd _ _ _ m top fact z t pm bound eval0 of js⟩
end MZV.ThakurGauss
