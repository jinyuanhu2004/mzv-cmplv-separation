import ThakurRetainedJets
import ThakurBinaryCritical
import ThakurBinaryStairTable

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurVisibility ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- The initial polynomial of a Taylor expansion at Gauss level v has exact order m. -/
structure LayerJet (F:Series R) (v:Int) (m:Nat) : Prop where
  bound : ChartBound one hd F v
  before : ∀i,i<m→Lower one hd (F.coeff i) (v+1)
  leading : FractionOrder hd (F.coeff m) v

namespace LayerJet
variable {F G U:Series (Coefficient one hd)} {v h:Int} {m:Nat}
theorem of_agree (eq:AgreeAt one hd F G v) (j:LayerJet one hd G v m) : LayerJet one hd F v m := by
  refine ⟨agree_bound one hd eq j.bound,fun i hi=>?_,order_respects_layer one hd (agree_symm one hd eq) _ j.leading⟩
  rw [←sub_plus (F.coeff i) (G.coeff i)];exact (eq i).add one hd (j.before i hi)
theorem negate (j:LayerJet one hd F v m) : LayerJet one hd (-F) v m :=
  ⟨chart_neg one hd j.bound,fun i hi=>(j.before i hi).neg one hd,fracOrder_neg one hd j.leading⟩

private theorem finite_bound {t:Int} {n:Nat} (g:Fin n→R) (b:∀ i,Lower one hd (g i) t) :
    Lower one hd (sumBelow n g) t := by
  induction n with
  | zero=>exact Or.inl rfl
  | succ n ih=>exact (b 0).add one hd (ih _ (fun j=>b j.succ))

theorem mul_unit (ub:ChartBound one hd U h) (o:FractionOrder hd (U.coeff 0) h) (j:LayerJet one hd F v m) :
    LayerJet one hd (U*F) (h+v) m := by
  refine ⟨chart_mul one hd ub j.bound,?_,?_⟩
  · intro i hi;apply finite_bound one hd (fun t:Fin (i+1)=>U.coeff t.val*F.coeff (i-t.val))
    intro t;simpa only [←Int.add_assoc] using (ub t.val).mul one hd (j.before _ (by omega))
  · let tail:=sumBelow m (fun t=>U.coeff (t.val+1)*F.coeff (m-(t.val+1)))
    have tl : Lower one hd tail (h+v+1):=by
      apply finite_bound one hd;intro t
      simpa only [←Int.add_assoc] using (ub (t.val+1)).mul one hd (j.before _ (by have:=t.isLt;omega))
    exact exact_add one hd (fracOrder_mul one hd o j.leading) tl

theorem monomial {a:R} (ord:FractionOrder hd a v) : LayerJet one hd (monomial m a) v m := by
  refine ⟨chart_monomial one hd ord _,fun i hi=>?_,?_⟩
  · exact Or.inl (if_neg (by omega))
  · change FractionOrder hd (if m=m then a else (0:R)) v;simpa only [if_pos rfl] using ord

end LayerJet

/-- An isolated minimal coefficient gives the whole leading monomial. -/
theorem agree_isolated (F:Series R) (m:Nat) (v:Int) (b:ChartBound one hd F v)
    (only:∀i,FractionOrder hd (F.coeff i) v→i=m) :
    AgreeAt one hd F (monomial m (F.coeff m)) v := by
  intro i;change Lower one hd (F.coeff i-(if i=m then F.coeff m else 0)) (v+1)
  by_cases e:i=m
  · subst i;rw [if_pos rfl,sub_eq_add_neg,add_neg];exact Or.inl rfl
  · rw [if_neg e,sub_eq_add_neg,neg_zero,add_zero]
    rcases b i with z|⟨s,ord,lo⟩
    · exact Or.inl z
    · have ne:s≠v:=fun eq=>e (only i (eq ▸ ord))
      exact Or.inr ⟨s,ord,by omega⟩

theorem binary_first_head_monomial (A:Alphabet K) (size:A.elems.length=2) (a:Nat) :
    let q:=A.elems.length;let hq:1<q:=by change 1<A.elems.length;omega
    let y:=iterate q θ 1;let H:=headPoly one hd hq a
    let s:Int:=(next (a+1):Int)-(2*(a+1):Nat)
    ∃n j c,n+2^j=2*(a+1) ∧ 2*2^j=Terminal.terminalOrder 2 2 (next (a+1)) ∧
      FractionOrder hd c s ∧ AgreeAt one hd ((dilate y).cast H.val) (monomial n c) s := by
  dsimp only
  have hq:1<A.elems.length:=by omega
  obtain ⟨e,n,j,gap,term,red⟩:=BinaryChart.higher_monomial one hd A size 1 a (by decide)
  have red' : Reduction one hd (Lift (BinaryFactors.xpower one hd e)*chart one hd hq 1 a) (X n):=by
    simpa only [size] using red
  have se : FractionOrder hd (BinaryFactors.xpower one hd e) (e:Int):=
    ⟨X e,1,seriesOne one,e,0,(mono_initial one e).ord,one_order one,rfl,by omega⟩
  have ga:=(all_charts_exact one hd A prime_two (f:=1) size hq 1 a).1
  have nu:degreeOrder A one hd (a+1) 1=next (a+1):=by
    rw [binary_cost A one hd size (by omega)];change 0+next (a+1)=_;omega
  have ell:ellDegree A.elems.length 1=2:=by rw [size];rfl
  rw [nu,ell] at ga
  obtain ⟨oc,only⟩:=unique_of_monomial one hd ga se red'
  refine ⟨n,j,_,gap,term,oc,?_⟩
  rw [head_val,chart_dilation]
  exact agree_isolated one hd _ _ _ ga.bound only


private theorem reflection_monomial (n:Nat) (a:R) :
    (reflectPoly one hd).cast (monoPoly one hd n a)=Lift a*powK (nodeFactor 1 (1:R)) n := by
  have mon:monoPoly one hd n a=Polynomial.consts.cast a*powK Polynomial.Z n:=by
    apply Subtype.ext;change monomial n a=Polynomial.incl.cast (Polynomial.consts.cast a*powK Polynomial.Z n)
    rw [Polynomial.incl.mul,Polynomial.incl.pow]
    change monomial n a=monomial 0 a*powK (X 1) n
    rw [Xpow,Nat.one_mul,Analytic.mono_mul,Nat.zero_add,mul_one]
  rw [mon,ScalarMap.mul,ScalarMap.pow,reflectPoly,subst_Z,subst_const]

/-- When a two-term leading polynomial vanishes at one, its dyadic
degree gap is exactly the order of its reflected leading layer. -/
theorem dyadic_boundary_jet (fr:Frobenius (Series R) 2) (G:Poly R) (n j:Nat) (a b:R) (s:Int)
    (oa:FractionOrder hd a s)
    (approx:AgreeAt one hd G.val (monomial (n+2^j) b-monomial n a) s)
    (van:Lower one hd ((Polynomial.evaluate (1:R)).cast G) (s+1)) :
    LayerJet one hd ((reflectPoly one hd).cast G) s (2^j) := by
  let m:=2^j;let r:=n+m
  let M:=monoPoly one hd
  let E:=Polynomial.evaluate (1:R)
  have high:=value_one_bound one hd (M r b-M n a-G) (agree_symm one hd approx)
  change Lower one hd (E.cast (M r b-M n a-G)) (s+1) at high
  rw [map_sub,map_sub,show E.cast (M r b)=b from mono_eval_one ..,show E.cast (M n a)=a from mono_eval_one ..] at high
  have diff:Lower one hd (b-a) (s+1):=by have z:=high.add one hd van;rw [sub_plus] at z;exact z
  have replace:AgreeAt one hd (monomial r b-monomial n a) (monomial r a-monomial n a) s:=by
    intro i
    have subid (x y z:R) : (x-z)-(y-z)=x-y:=by
      have neg:-(y-z)=z-y:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
      rw [sub_eq_add_neg _ (y-z),neg,sub_chain]
    change Lower one hd (((monomial r b).coeff i-(monomial n a).coeff i)-((monomial r a).coeff i-(monomial n a).coeff i)) _
    rw [subid];change Lower one hd ((if i=r then b else 0)-(if i=r then a else 0)) _
    by_cases e:i=r
    · rwa [if_pos e,if_pos e]
    · rw [if_neg e,if_neg e,sub_eq_add_neg,add_neg];exact Or.inl rfl
  have ref:=reflection_agrees one hd G (M r a-M n a) (agree_trans one hd approx replace)
  apply LayerJet.of_agree one hd ref
  rw [map_sub,reflection_monomial,reflection_monomial]
  let V:=nodeFactor 1 (1:R)
  have fm:powK V (2^j)=1-X (2^j):=by
    suffices ∀k,powK V (2^k)=1-X (2^k) from this j
    intro k;induction k with
    | zero=>rw [Nat.pow_zero,show powK V 1=V by simp [powK,mul_one]];rfl
    | succ j ih=>
      rw [Nat.pow_succ,Nat.mul_two,FieldMoments.pow_add,ih]
      rw [show ∀x:Series R,x*x=powK x 2 from fun x=>by simp [powK,mul_one],pow_sub fr,pow_one_base,Xpow,Nat.mul_two]
  have fac:Lift a*powK V r-Lift a*powK V n=powK V n*monomial m (-a):=by
    rw [show r=n+m from rfl,FieldMoments.pow_add,mul_comm (powK V n) (powK V m),←mul_assoc,
      ←sub_mul,show powK V m=1-X m from fm,mul_comm _ (powK V n)]
    congr 1
    rw [mul_sub,mul_one,sub_eq_add_neg _ (Lift a),add_comm,sub_eq_add_neg,←add_assoc,add_comm (-(Lift a)),add_neg,zero_add]
    change -(monomial 0 a*X m)=monomial m (-a)
    rw [Analytic.mono_mul,Nat.zero_add,mul_one]
    apply Series.ext;funext i;change -(if i=m then a else 0)=(if i=m then -a else 0);split <;> simp [neg_zero]
  rw [fac]
  have vB:ChartBound one hd (powK V n) 0:=by
    have hb:ChartBound one hd V 0:=(Reduction.sub one hd (Reduction.oneR one hd) (Reduction.scaleX one hd 1)).integral
    suffices ∀k,ChartBound one hd (powK V k) 0 from this n
    intro k;induction k with
    | zero=>exact (Reduction.oneR one hd).integral
    | succ k ih=>simpa only [Int.add_zero] using chart_mul one hd hb ih
  have v0:(powK V n).coeff 0=1:=by
    suffices ∀k,(powK V k).coeff 0=1 from this n
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw [powK,mul_constant,ih,mul_one];change 1-(0:R)=1;rw [sub_eq_add_neg,neg_zero,add_zero]
  have j0:=LayerJet.mul_unit one hd vB (v0 ▸ fracOrder_one one hd) (LayerJet.monomial one hd (m:=m) (fracOrder_neg one hd oa))
  simpa only [Int.zero_add] using j0

end MZV.ThakurGauss
