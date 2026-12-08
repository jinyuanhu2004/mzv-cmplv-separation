import ThakurRetainedGauges
import ThakurResidualTerminal
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- If both evaluations at one vanish in the leading layer, the isolated
top coefficient in the shifted equation vanishes in the same layer. -/
theorem drop_top_correction (P F : Poly R) (u : Nat) (a : R) (s : Int)
    (ap : AgreeAt one hd P.val (monomial u a-F.val) s)
    (po : Lower one hd ((Polynomial.evaluate (1:R)).cast P) (s+1))
    (fo : Lower one hd ((Polynomial.evaluate (1:R)).cast F) (s+1)) :
    AgreeAt one hd P.val (-F.val) s := by
  let M:=monoPoly one hd u a
  have h:=value_one_bound one hd (M-F-P) (agree_symm one hd ap)
  change Lower one hd ((Polynomial.evaluate (1:R)).cast (M-F-P)) (s+1) at h
  rw [map_sub,map_sub,show (Polynomial.evaluate (1:R)).cast M=a from mono_eval_one ..] at h
  have al:=((h.add one hd po).add one hd fo)
  rw [sub_plus,sub_plus] at al
  apply agree_trans one hd ap
  change ChartBound one hd ((monomial u a-F.val)- -F.val) (s+1)
  rw [sub_eq_add_neg _ (-F.val),negneg,sub_plus]
  intro i;change Lower one hd (if i=u then a else 0) (s+1);split
  · exact al
  · exact Or.inl rfl

private theorem finite_lower {t : Int} {m : Nat} (g : Fin m→R) (h : ∀i,Lower one hd (g i) t) :
    Lower one hd (sumBelow m g) t := by
  induction m with
  | zero=>exact Or.inl rfl
  | succ m ih=>exact (h 0).add one hd (ih _ (fun i=>h i.succ))

/-- Multiplying by a factor whose constant coefficient attains its
Gauss order preserves every vanishing Taylor coefficient in the initial layer. -/
theorem cancel_unit_jets (U F : Series R) (a b : Int) (m : Nat)
    (ub : ChartBound one hd U a) (fb : ChartBound one hd F b)
    (unit : FractionOrder hd (U.coeff 0) a)
    (jets : ∀i,i<m→Lower one hd ((U*F).coeff i) (a+b+1)) :
    ∀i,i<m→Lower one hd (F.coeff i) (b+1) := by
  intro i;induction i using Nat.strongRecOn with
  | ind i ih=>
    intro small
    rcases fb i with zero|⟨v,ord,le⟩
    · exact Or.inl zero
    · by_cases eq:v=b
      · subst v;exfalso
        let tail:=sumBelow i (fun j=>U.coeff (j.val+1)*F.coeff (i-(j.val+1)))
        have tl : Lower one hd tail (a+b+1):=by
          apply finite_lower one hd;intro j
          have hi : i-(j.val+1)<i:=by have:=j.isLt;omega
          have z:=(ub (j.val+1)).mul one hd (ih _ hi (by omega))
          simpa only [Int.add_assoc] using z
        have value:=exact_add one hd (fracOrder_mul one hd unit ord) tl
        change FractionOrder hd ((U*F).coeff i) (a+b) at value
        have bad:=exact_le_lower one hd value (jets _ small);omega
      · exact Or.inr ⟨v,ord,by omega⟩

noncomputable def nodeTaylor (y:R) : ScalarMap (Poly R) (Series R) :=
  comp (reflectPoly one hd) (scaleMap one hd y)

theorem nodeTaylor_zero (y:R) (P : Poly R) :
    ((nodeTaylor one hd y).cast P).coeff 0=(Polynomial.evaluate y).cast P :=
  (reflect_constant one hd _).trans (scaled_eval one hd _ _)

theorem nodeTaylor_root (y:R) {P : Poly R} {m : Nat} (root : HasRoot P y m) :
    ∀i,i<m→((nodeTaylor one hd y).cast P).coeff i=0 := by
  let V:=reflectPoly one hd
  let D:=scaleMap one hd y
  have eq : V.cast (D.cast (lin y))=Lift y*X 1:=by
    change V.cast (D.cast (Polynomial.consts.cast y-Polynomial.Z))=_
    rw [map_sub,scale_const,scale_Z,map_sub,V.mul]
    rw [show V.cast (Polynomial.consts.cast y)=Lift y from subst_const _ _ _,show V.cast Polynomial.Z=1-X 1 from subst_Z _ _]
    rw [mul_sub,mul_one]
    exact calc
      _=((Lift y-Lift y*X 1)+Lift y*X 1)-(Lift y-Lift y*X 1):=congrArg (·-(Lift y-Lift y*X 1)) (sub_plus _ _).symm
      _=_:=by rw [sub_eq_add_neg,add_comm (Lift y-Lift y*X 1),add_assoc,add_neg,add_zero]
  obtain ⟨T,ht⟩:=root;intro i il;rw [ht,(nodeTaylor one hd y).mul,(nodeTaylor one hd y).pow]
  change (powK (V.cast (D.cast (lin y))) m* _).coeff i=0
  rw [eq,pow_mul,Xpow,Nat.one_mul,mul_comm (powK (Lift y) m),mul_assoc,monomial_mul_coeff,if_neg (by omega)]

/-- At a retained node, derivative vanishing passes to the preceding
residual whenever the head attains its Gauss order at that node. -/
theorem retained_jet_transfer (y:R) (H G Z : Poly R) (h b : Int) (m u : Nat) (a : R)
    (hg : ChartBound one hd ((dilate y).cast H.val) h)
    (bg : ChartBound one hd ((dilate y).cast G.val) b)
    (head : FractionOrder hd ((Polynomial.evaluate y).cast H) h)
    (prev : Lower one hd ((Polynomial.evaluate y).cast G) (b+1))
    (node : Lower one hd ((Polynomial.evaluate y).cast Z) (h+b+1))
    (root : HasRoot Z y m)
    (close : AgreeAt one hd ((dilate y).cast Z.val)
      (monomial u a-(dilate y).cast (H*G).val) (h+b)) :
    ∀i,i<m→Lower one hd (((nodeTaylor one hd y).cast G).coeff i) (b+1) := by
  let D:=scaleMap one hd y
  let T:=nodeTaylor one hd y
  have hunit : FractionOrder hd ((T.cast H).coeff 0) h:=by rw [nodeTaylor_zero];exact head
  have headlo:Lower one hd ((Polynomial.evaluate y).cast H) h:=Or.inr ⟨h,head,Int.le_refl _⟩
  have z : Lower one hd ((Polynomial.evaluate (1:R)).cast (D.cast Z)) (h+b+1):=by change Lower one hd ((Polynomial.evaluate (1:R)).cast (scaledPoly one hd y Z)) _;rw [scaled_eval];exact node
  have f : Lower one hd ((Polynomial.evaluate (1:R)).cast (D.cast (H*G))) (h+b+1):=by
    change Lower one hd ((Polynomial.evaluate (1:R)).cast (scaledPoly one hd y (H*G))) _
    rw [scaled_eval,(Polynomial.evaluate y).mul];simpa only [Int.add_assoc] using headlo.mul one hd prev
  have ag:=drop_top_correction one hd (D.cast Z) (D.cast (H*G)) u a (h+b) close z f
  have refl:=reflection_agrees one hd (D.cast Z) (-(D.cast (H*G))) ag
  rw [(reflectPoly one hd).neg] at refl
  change AgreeAt one hd (T.cast Z) (-(T.cast (H*G))) (h+b) at refl
  rw [T.mul] at refl
  apply cancel_unit_jets one hd (T.cast H) (T.cast G) h b m (reflection_bound one hd _ hg) (reflection_bound one hd _ bg) hunit
  intro i hi
  have z0:=(nodeTaylor_root one hd y root) i hi
  have out:=refl i
  change Lower one hd ((T.cast Z).coeff i- -((T.cast H*T.cast G).coeff i)) _ at out
  change (T.cast Z).coeff i=0 at z0
  rwa [z0,sub_eq_add_neg,negneg,zero_add] at out

/-- Positive-chart bounds and leading correction for a gauge with the
standard degree cap, in Frobenius-node coordinates. -/
theorem retained_level {q d w : Nat} (hq : 1<q) (g F : Poly R)
    (bd : Analytic.Bounded g.val (w/(q-1)))
    (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val) (s : Int) :
    let y:=iterate q θ d;let G:=strictPolynomial one hd w g;let u:=q*(w/(q-1))
    Lower one hd ((Polynomial.evaluate y).cast G) s →
    ChartBound one hd ((dilate y).cast F.val) s →
    ChartBound one hd ((dilate y).cast G.val) s ∧ AgreeAt one hd ((dilate y).cast G.val)
      (monomial u (powK y u*g.val.coeff (w/(q-1)))-(dilate y).cast F.val) s := by
  dsimp only;rw [iterate_power]
  exact gauge_level_pos_le one hd hq (Nat.pow_pos (by omega)) (Nat.mul_div_le ..) g F bd eq s

variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size:A.elems.length=p^f) (hq:1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq

/-- Two actual ordinary strict-period lines impose an initial-layer
Taylor condition at the second chart on the unprefixed forcing itself. -/
theorem retained_chart_constraint (c a b k : Nat) (J : Word) (len:J.length=2)
    (pc:0<c) (lam:K) (P Q : Poly R)
    (rp : Represents one hd hq [c].sum (fun n=>cutoff (powerSum A) n [c]) P)
    (rq : Represents one hd hq J.sum (fun n=>cutoff (powerSum A) n J) Q)
    (pr:HasRoot P θ (c+1)) (qr:HasRoot Q θ (c+1))
    (wt : a+1+[c].sum=b+1+J.sum)
    (first : Analytic.Jets.PeriodLine q₀ (a+1+[c].sum) (strictResidual A (a+1) (b+1) [c] J lam))
    (second : Analytic.Jets.PeriodLine q₀ (k+1+(a+1+[c].sum))
      (strictResidual A (k+1) (k+1) [a+1,c] ((b+1)::J) lam))
    (v : Nat) (below:v<degreeOrder A one hd (a+1) 1) :
    let w:=a+1+[c].sum; let e:=ellDegree q₀ 2;let lv:=(v:Int)-(e*w:Nat);let y:=iterate q₀ θ 2
    let F:=headPoly one hd hq a*P-Polynomial.consts.cast ((base one hd).cast lam)*(headPoly one hd hq b*Q)
    ChartBound one hd ((dilate y).cast F.val) lv →
    ∃m t, c+1≤q₀^2*m ∧
      ∀i,i<m→Lower one hd (((reflectPoly one hd).cast
        (monoPoly one hd (q₀*(w/(q₀-1))) t-(scaleMap one hd y).cast F)).coeff i) (lv+1) := by
  dsimp only;intro fbound
  let vord:=degreeOrder A one hd
  let w:=a+1+[c].sum;let u:=k+1+w;let e:=ellDegree q₀ 2;let y:=iterate q₀ θ 2
  let h (j:Nat):=headPoly one hd hq j
  let F:=h a*P-Polynomial.consts.cast ((base one hd).cast lam)*(h b*Q)
  let S (n:Nat):=cutoff (powerSum A) n [a+1,c]-Lift lam*cutoff (powerSum A) n ((b+1)::J)
  let s:Int:=(v:Int)-(e*w:Nat)
  let t:Int:=(vord (k+1) 2:Int)-(e*(k+1):Nat)
  have wc:c+1≤w:=by dsimp[w];omega
  obtain ⟨g,g1,bg,b1,eq,eq1,rep,rep1,_,roots⟩:=retained_gauges one hd A hp size hq a b k c lam P Q rp rq wt wc pr qr first second
  let G:=strictPolynomial one hd w g
  let Z:=strictPolynomial one hd u g1
  have ps : Positive [a+1,c]:=by intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;omega
  have os:=cutoff_exact_order A vord one hd [a+1,c] (fun z hz=>degreeOrder_spec A one hd (ps z hz))
    (fun z hz=>SheatsExchange.degree_growth A hp size hq one hd z (ps z hz)) 2 (by simp)
  have small:HasXOrder (S 2) (vord (a+1) 1):=by
    dsimp only [S];rw [cutoff_eq_zero_of_lt_length _ 2 ((b+1)::J) (by simp[len]),mul_zero,sub_eq_add_neg,neg_zero,add_zero]
    change HasXOrder _ (vord (a+1) 1+(vord c 0+0)) at os
    simpa only [show vord c 0=0 from degreeOrder_zero A one hd pc,Nat.add_zero] using os
  have orde:=represented_order one hd A hp size hq rep small
  have higher:Lower one hd ((Polynomial.evaluate y).cast G) (s+1):=by
    apply Or.inr;refine ⟨_,orde,?_⟩;dsimp only [s,e,w];change v<vord (a+1) 1 at below;omega
  have g0:=retained_level one hd (d:=2) hq g F bg eq s (higher.mono one hd (by omega)) fbound
  have ze : (Polynomial.evaluate y).cast Z=0:=by
    change (Polynomial.evaluate (iterate q₀ θ 2)).cast Z=_
    rw [rep1.2.2 2];dsimp only
    rw [cutoff_eq_zero_of_lt_length _ 2 [k+1,a+1,c] (by simp),
      cutoff_eq_zero_of_lt_length _ 2 ((k+1)::(b+1)::J) (by simp[len]),mul_zero,sub_eq_add_neg,neg_zero,add_zero,(incl one hd).zero,mul_zero]
  have vh:=all_charts_attained one hd A hp size hq 2 k
  have act : (dilate y).cast (h k).val=chart one hd hq 2 k:=by rw [head_val,chart_dilation];rfl
  have head : ChartBound one hd ((dilate y).cast (h k).val) t:=act ▸ vh.1
  have value : FractionOrder hd ((Polynomial.evaluate y).cast (h k)) t:=by rw [head_at];exact vh.2
  have total : ChartBound one hd ((dilate y).cast (h k*G).val) (t+s):=by
    change ChartBound one hd ((dilate y).cast ((h k).val*G.val)) (t+s);rw [(dilate y).mul];exact chart_mul one hd head g0.1
  have gnext:=retained_level one hd (d:=2) hq g1 (h k*G) b1 eq1 (t+s) (Or.inl ze) total
  obtain ⟨m,mb,root⟩:=roots 2 (by decide)
  have jets:=retained_jet_transfer one hd y (h k) G Z t s m _ _ head g0.1 value higher (Or.inl ze) root gnext.2
  let top:=q₀*(w/(q₀-1));let coeff:=powK y top*g.val.coeff (w/(q₀-1))
  let D:=scaleMap one hd y
  let model:=monoPoly one hd top coeff-D.cast F
  have ag:=reflection_agrees one hd (D.cast G) model g0.2
  refine ⟨m,coeff,mb,fun i hi=>?_⟩
  change Lower one hd (((reflectPoly one hd).cast model).coeff i) (s+1)
  rw [←sub_plus (((reflectPoly one hd).cast model).coeff i) (((nodeTaylor one hd y).cast G).coeff i)]
  exact ((agree_symm one hd ag) i).add one hd (jets i hi)

end MZV.ThakurGauss
