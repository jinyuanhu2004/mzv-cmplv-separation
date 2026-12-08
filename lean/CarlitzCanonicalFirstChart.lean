import CarlitzCanonicalGauss

/-! Explicit first-chart bounds for the genuine strict canonical forcing. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzResidues CarlitzPellarin ValueAlgebra Joint ThakurGauss
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

theorem constant_order {c : K} (nz : c≠0) : FractionOrder dom ((base one dom).cast c) 0 :=
  ⟨Lift c,1,seriesOne one,0,0,(mono_initial nz 0).ord,one_order one,rfl,rfl⟩

theorem inverse_gap_order {g V : Nat} (lt : g<V) (c : Coefficient one dom)
    (inv : (powK (theta one dom) g-powK (theta one dom) V)*c=1) : FractionOrder dom c (V:Int) := by
  let θ := theta one dom
  have first := fracOrder_sub one dom (theta_power_order one dom V) (theta_power_order one dom g) (by omega)
  have neg : powK θ g-powK θ V= -(powK θ V-powK θ g) := by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  have ord : FractionOrder dom (powK θ g-powK θ V) (-(V:Int)) := neg ▸ fracOrder_neg one dom first
  have nz : c≠0 := by intro e;rw [e,mul_zero] at inv;exact fracOrder_nonzero one dom (fracOrder_one one dom) inv.symm
  obtain ⟨i,ci⟩ := fracOrder_exists one dom nz
  have prod := fracOrder_mul one dom ord ci
  rw [inv] at prod
  have id := order_unique prod (fracOrder_one one dom)
  exact (show i=(V:Int) by omega) ▸ ci

theorem invL_infty {q : Nat} (hq : 1<q) (k : Nat) :
    FractionOrder dom (invL (R:=Coefficient one dom) (nodes one dom hq) k) (ellDegree q k:Nat) := by
  induction k with
  | zero => exact fracOrder_one one dom
  | succ k ih => exact fracOrder_mul one dom (fracOrder_neg one dom (invnode_order one dom hq k)) ih

private theorem first_special {q : Nat} (hq : 1<q) (k : Nat) :
    let N := nodes one dom hq; let y := scaledNode one dom q 1;
    ChartBound one dom (specialPolynomial (mapNodes constants N) k y) (-((q-1)*ellDegree q k:Nat)) := by
  let N := nodes one dom hq
  let θ := theta one dom
  let y := scaledNode one dom q 1
  have yo : ChartBound one dom y (-(q:Int)) := by
    have ord := node_order one dom q 1
    simpa only [Nat.pow_one] using chart_monomial one dom ord 1
  have bc (i : Nat) : ChartBound one dom (product q (powK y q) (Lift θ) i) (-(q*ellDegree q i:Nat)) := by
    induction i with
    | zero => exact chart_monomial one dom (fracOrder_one one dom) 0
    | succ i ih =>
      let E := q*q^(i+1)
      have ord : ChartBound one dom (iterate q (powK y q) i) (-(E:Int)) := by
        rw [iterate_power,pow_iters,show q*q^i=q^(i+1) by rw [Nat.pow_succ']]
        have h := chart_pow one dom yo (q^(i+1))
        simpa only [Int.neg_mul,Int.natCast_mul] using h
      have enough : 1≤E := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have lo : ChartBound one dom (Lift θ) (-(E:Int)) := chart_mono one dom
        (chart_monomial one dom (theta_order one dom) 0) (by omega)
      have h := chart_mul one dom (chart_add one dom lo (chart_neg one dom ord)) ih
      rw [←sub_eq_add_neg] at h
      have e : -(E:Int)+ -(q*ellDegree q i:Nat)= -(q*ellDegree q (i+1):Nat) := by
        dsimp only [E];rw [ellDegree,Nat.mul_add];omega
      exact e ▸ h
  have d := chart_mul one dom (bc k) (chart_monomial one dom (invL_infty one dom hq k) 0)
  change ChartBound one dom (product q (powK y q) (Lift θ) k*invL (mapNodes constants N) k) _
  rw [←map_invL]
  have e : -((q*ellDegree q k:Nat):Int)+(ellDegree q k:Nat)= -(((q-1)*ellDegree q k:Nat):Int) := by
    have n : (q-1)*ellDegree q k+ellDegree q k=q*ellDegree q k := by rw [←Nat.succ_mul];congr 1;omega
    omega
  exact e ▸ d

theorem first_strict_part {q B g : Nat} (hq : 1<q) (k j : Nat) (bg : B=q^(k+1)*g) :
    let θ := theta one dom; let N := nodes one dom hq;
    ChartBound one dom ((dilate (powK θ q)).cast (strictTermPoly N k g j).val)
      (-((q-1)*j:Nat)-((B-q*g:Nat):Int)) := by
  let θ := theta one dom
  let N := nodes one dom hq
  let C := dilate (powK θ q)
  let y := scaledNode one dom q 1
  have nodes : mapNodes C (mapNodes constants N)=mapNodes constants N := by
    cases N with
    | mk t inv u => simp only [mapNodes,C,dilate_lift]
  have x : C.cast (X 1)=y := by
    rw [dilate_x]
    apply Series.ext;funext n
    rw [lift_coeff];change powK θ q*(if n=1 then 1 else 0)=if n=1 then iterate q θ 1 else 0
    by_cases e : n=1 <;> simp [e,mul_one,mul_zero,iterate,θ]
  have coeff : (strictTermPoly N k g j).val=strictTerm (mapNodes constants N) (X 1) k g j := by
    change (Polynomial.incl (R:=Coefficient one dom)).cast (strictTermPoly N k g j)=_
    rw [strictTermPoly,map_strictTerm];rfl
  have cost : ((q-1)*ellDegree q k)*g=B-q*g := by
    have e := congrArg (·*g) (CarlitzInterpolation.ell_cost hq k)
    change ((q-1)*ellDegree q k+q)*g = (q*q^k)*g at e
    rw [Nat.add_mul,←Nat.pow_succ',←bg] at e;omega
  have head := first_basic one dom hq j
  have tail := chart_pow one dom (first_special one dom hq k) g
  have prod := chart_mul one dom head tail
  change ChartBound one dom (C.cast (strictTermPoly N k g j).val) _
  rw [coeff,map_strictTerm,nodes,x]
  change ChartBound one dom (interpolator (mapNodes constants N) y j*powK (specialPolynomial (mapNodes constants N) k y) g) _
  change ChartBound one dom (_*_) (-(↑((q-1)*j):Int)+(-(↑((q-1)*ellDegree q k):Int))*(g:Int)) at prod
  rw [Int.neg_mul,←Int.natCast_mul,cost] at prod
  exact prod

private theorem forcing_term_bound {q B g V t : Nat} (hq : 1<q) (k j : Nat) (bg : B=q^(k+1)*g)
    (head : j+1=t+g) (c : Coefficient one dom) (cv : FractionOrder dom c (V:Int)) :
    let θ := theta one dom;let N := nodes one dom hq;
    ChartBound one dom ((dilate (powK θ q)).cast (Lift c*(strictTermPoly N k g j).val)) ((V:Int)-(q*t:Nat)-(B:Int)) := by
  let θ := theta one dom;let N := nodes one dom hq;let C := dilate (powK θ q)
  change ChartBound one dom (C.cast _) _
  rw [C.mul,dilate_lift]
  apply chart_mono one dom (chart_mul one dom (chart_monomial one dom cv 0) (first_strict_part one dom hq k j bg))
  have grow : q*g≤B := by rw [bg,Nat.pow_succ'];exact Nat.mul_le_mul_right g (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have lo : (q-1)*j≤q*(j+1) := Nat.le_trans (Nat.mul_le_mul_right j (by omega)) (Nat.mul_le_mul_left _ (by omega))
  rw [head,Nat.mul_add] at lo
  omega

theorem actual_solution_bound (A : Alphabet K)
    (hq : 1<A.elems.length) {B g h s V m t : Nat} (bs : B=A.elems.length*s) (BV : B<V)
    (gh : g<h) (hb : h<B) (k l j i : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h)
    (head : j+1=t+g) (head' : i+1=t+h) (lam : K) (nz : lam≠0) (c e : Coefficient one dom)
    (cinv : (powK (theta one dom) g-powK (theta one dom) V)*c=1)
    (einv : (powK (theta one dom) h-powK (theta one dom) V)*e=1)
    (budget : (A.elems.length-1)*m≤s+t) (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      spread q F=nodeFactor s (powK θ V)*(powK (nodeFactor 1 θ) t*F)+
        (strictForcing N c ((base one dom).cast lam*e) k l g h j i).val) :
    ChartBound one dom ((dilate (powK (theta one dom) A.elems.length)).cast F) (2*(V:Int)-(B:Int)) := by
  let q := A.elems.length
  let N := nodes one dom hq
  let lamc := (base one dom).cast lam
  let θ := theta one dom
  let C := dilate (powK θ q)
  have ce := inverse_gap_order one dom (by omega : g<V) c cinv
  have ee := inverse_gap_order one dom (by omega : h<V) e einv
  have le : FractionOrder dom (lamc*e) (V:Int) := by
    simpa only [Int.zero_add] using fracOrder_mul one dom (constant_order one dom nz) ee
  apply strict_solution_bound one dom hq bs BV budget F _ bd gauge
  change ChartBound one dom (C.cast (Lift c*(strictTermPoly N k g j).val+ -(Lift (lamc*e)*(strictTermPoly N l h i).val))) _
  rw [C.add,C.neg]
  exact chart_add one dom (forcing_term_bound one dom hq k j bg head c ce)
    (chart_neg one dom (forcing_term_bound one dom hq l i bh head' (lamc*e) le))

theorem chart_value {F : Series (Coefficient one dom)} {v : Int} (y : Coefficient one dom) (m : Nat)
    (bs : ChartBound one dom ((dilate y).cast F) v) : Lower one dom (valueAt y F m) v := by
  have go (n : Nat) : Lower one dom (degreeSum (fun i => F.coeff i*powK y i) n) v := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      have atn := bs n
      change Lower one dom (powK y n*F.coeff n) v at atn
      rw [mul_comm] at atn;exact ih.add one dom atn
  exact go _

private theorem eval_spread_poly {q : Nat} (hq : 0<q) (y : Coefficient one dom) (P : Polynomial.Poly (Coefficient one dom))
    (m : Nat) (bd : Bounded P.val m) :
    let S : Polynomial.Poly (Coefficient one dom) := ⟨spread q P.val,q*m,spread_bound P.val bd⟩;
    (Polynomial.evaluate y).cast S=valueAt (powK y q) P.val m := by
  let S : Polynomial.Poly (Coefficient one dom) := ⟨spread q P.val,q*m,spread_bound P.val bd⟩
  change Polynomial.chosenValue y S=_
  rw [Polynomial.value_eq y S (m:=q*m) (spread_bound P.val bd)]
  change valueAt y (spread q P.val) (q*m)=_
  rw [value_spread,Nat.mul_div_cancel_left _ hq]
  apply same_sum;intro i _;rw [pow_iters]

theorem evaluate_strict_gauge {q : Nat} (hq : 1<q) (s V m t : Nat) (c e : Coefficient one dom) (k l g h j i : Nat)
    (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : let θ := theta one dom;let N := nodes one dom hq;
      spread q F=nodeFactor s (powK θ V)*(powK (nodeFactor 1 θ) t*F)+(strictForcing N c e k l g h j i).val)
    (y : Coefficient one dom) :
    let θ := theta one dom;let N := nodes one dom hq;
    valueAt (powK y q) F m=(powK θ V-powK y s)*(powK (θ-y) t*valueAt y F m)+
      (c*strictTerm N y k g j-e*strictTerm N y l h i) := by
  let θ := theta one dom;let N := nodes one dom hq
  let P : Polynomial.Poly (Coefficient one dom) := ⟨F,m,bd⟩
  let S : Polynomial.Poly (Coefficient one dom) := ⟨spread q F,q*m,spread_bound F bd⟩
  let X : Polynomial.Poly (Coefficient one dom) := Polynomial.Z
  let I := Polynomial.consts (R:=Coefficient one dom)
  let E := Polynomial.evaluate y
  have eq : S=(I.cast (powK θ V)-powK X s)*(powK (I.cast θ-X) t*P)+strictForcing N c e k l g h j i := by
    apply Subtype.ext
    change spread q F=_+(strictForcing N c e k l g h j i).val
    rw [gauge];congr 2
    · change Lift (powK θ V)-CarlitzSubspace.X s=Lift (powK θ V)+ -((powK X s).val)
      change _=Lift (powK θ V)+ -((Polynomial.incl (R:=Coefficient one dom)).cast (powK X s))
      rw [Polynomial.incl.pow,show Polynomial.incl.cast X=CarlitzSubspace.X 1 from rfl,Xpow,Nat.one_mul,sub_eq_add_neg]
    · change powK (nodeFactor 1 θ) t*F=(Polynomial.incl (R:=Coefficient one dom)).cast (powK (I.cast θ-X) t)*F
      rw [Polynomial.incl.pow];rfl
  have he := congrArg E.cast eq
  rw [E.add,E.mul,E.mul,E.pow,map_sub,map_sub,E.pow,show E.cast X=y from Polynomial.eval_Z y,
    show E.cast (I.cast θ)=θ from Polynomial.eval_const y θ,show E.cast (I.cast (powK θ V))=powK θ V from Polynomial.eval_const y _] at he
  change E.cast S=(_-_)*(_*E.cast P)+E.cast (_-_) at he
  rw [map_sub,E.mul,E.mul,strictTerm_eval,strictTerm_eval,Polynomial.eval_const,Polynomial.eval_const] at he
  rw [show E.cast S=valueAt (powK y q) F m from eval_spread_poly one dom (by omega) y P m bd,
    show E.cast P=valueAt y F m from Polynomial.value_eq y P bd] at he
  exact he

end MZV.CarlitzCanonical
