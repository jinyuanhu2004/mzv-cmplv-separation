import CarlitzCanonicalScalar

/-! Exact first-node forcing and head bounds for positive canonical offsets. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzResidues CarlitzPellarin ValueAlgebra Joint ThakurGauss GeneralGrowth
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

theorem strict_term_node_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g t V : Nat} (gb : g<B) (hg : ∃ d,g=p^d) (k j : Nat)
    (bg : B=A.elems.length^(k+1)*g) (head : j+1=t+g) (c : Coefficient one dom) (cv : FractionOrder dom c (V:Int)) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
    FractionOrder dom (c*strictTerm N (powK θ q) k g j)
      ((V:Int)+(degreeOrder A one dom (j+1) 1:Nat)-(q*t:Nat)-(B:Int)) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let y := powK θ q
  have L : ellDegree q 1=q := by simp [ellDegree]
  have zero : B-g-1+1=B-g := by omega
  have r1 := evaluation_order one dom A hp size hq 1 j
  change FractionOrder dom (interpolator (R:=Coefficient one dom) N y j) ((degreeOrder A one dom (j+1) 1:Int)-(ellDegree q 1*(j+1):Nat)) at r1
  rw [L] at r1
  have r2 := evaluation_order one dom A hp size hq 1 (B-g-1)
  change FractionOrder dom (interpolator (R:=Coefficient one dom) N y (B-g-1)) ((degreeOrder A one dom (B-g-1+1) 1:Int)-(ellDegree q 1*(B-g-1+1):Nat)) at r2
  rw [zero,L,canonical_order one dom A hp size hq hg ⟨k+1,bg⟩ gb,Nat.pow_one] at r2
  have cal := actual_interpolation one dom A hp size hq 1 (B-g-1)
  change interpolator N y (B-g-1)=_ at cal
  rw [zero] at cal
  have spec := normalized_polynomial one dom A hp size hq hg k 1
  rw [←bg] at spec
  change powK (ell N 1) (B-g)*(incl one dom).cast (powerSum A 1 (B-g))=powK (specialPolynomial N k y) g at spec
  rw [cal,spec] at r2
  have exactv := fracOrder_mul one dom cv (fracOrder_mul one dom r1 r2)
  have bigger : B≤q*B := Nat.le_mul_of_pos_left _ (by dsimp [q];omega)
  have gB := Nat.mul_le_mul_left q (Nat.le_of_lt gb)
  have e : (V:Int)+((degreeOrder A one dom (j+1) 1:Nat)-(q*(j+1):Nat)+
       (((q*B-B:Nat):Int)-(q*(B-g):Nat)))=(V:Int)+(degreeOrder A one dom (j+1) 1:Nat)-(q*t:Nat)-(B:Int) := by
    rw [Nat.mul_sub,head,Nat.mul_add];omega
  change FractionOrder dom (c*strictTerm N y k g j) ((V:Int)+(degreeOrder A one dom (j+1) 1:Nat)-(q*t:Nat)-(B:Int))
  rw [←e];exact exactv

theorem degree_one_gt (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (a : Nat) (pa : 0<a) : a<degreeOrder A one dom a 1 := by
  have ch := characteristic_of_prime_power A one dom hp size
  obtain ⟨ks,least⟩ := least_from_finite hp.1 pa (field_minimum A hp size hq) (has_admissible A hp.1 hq ch one dom a 1 pa)
  have eq := unique_order (degreeOrder_spec A one dom pa 1) (order_from_least A hp.1 hq ch one dom pa least)
  have len := least.len
  cases ks with
  | nil => simp at len
  | cons k ts =>
    cases ts with
    | cons _ _ => simp at len
    | nil =>
      have p := least.good.1.1
      simp [offsetCost] at eq
      omega

/-- Values and orders of both strict summands at the first positive
Frobenius node. -/
theorem first_difference (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h s V m t : Nat} (bs : B=A.elems.length*s) (BV : 2*B≤V)
    (gh : g<h) (hb : h<B) (k l j i : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h)
    (head : j+1=t+g) (head' : i+1=t+h) (lam : K) (nz : lam≠0) (c e : Coefficient one dom)
    (cinv : (powK (theta one dom) g-powK (theta one dom) V)*c=1)
    (einv : (powK (theta one dom) h-powK (theta one dom) V)*e=1) (pt : 0<t)
    (budget : (A.elems.length-1)*m≤s+t) (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      spread q F=nodeFactor s (powK θ V)*(powK (nodeFactor 1 θ) t*F)+
        (strictForcing N c ((base one dom).cast lam*e) k l g h j i).val) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;let y := powK θ q;
    lam=1 ∧ FractionOrder dom
      (c*strictTerm N y k g j-e*strictTerm N y l h i) ((V:Int)-(h:Int)-(q*t:Nat)) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let y := powK θ q
  let T := powK θ V
  have bv : B<V := by omega
  obtain ⟨scalar,pval⟩ := strict_scalar_and_value one dom A hp size hq bs bv gh hb k l j i bg bh head head' lam nz c e cinv einv pt budget F bd gauge
  have high := actual_solution_bound one dom A hq bs bv gh hb k l j i bg bh head head' lam nz c e cinv einv budget F bd gauge
  let a := (2*(V:Int)-(B:Int))-(q*(q-1)*m:Nat)
  have bound := dilated_spread_bound one dom hq F bd high
  have bound2 := chart_value one dom y (q*m) bound
  change Lower one dom (valueAt y (spread q F) (q*m)) a at bound2
  rw [value_spread,Nat.mul_div_cancel_left _ (by dsimp [q];omega)] at bound2
  have ev : valueAt (powK y q) F m=degreeSum (fun i => F.coeff i*powK y (q*i)) (m+1) := by
    apply same_sum;intro n _;rw [pow_iters]
  rw [←ev] at bound2
  have highB : FractionOrder dom (T-powK y s) (-(V:Int)) := by
    change FractionOrder dom (T-powK (powK θ q) s) _
    rw [pow_iters,←bs]
    exact fracOrder_sub one dom (theta_power_order one dom V) (theta_power_order one dom B) (by omega)
  have tq : FractionOrder dom (θ-y) (-(q:Int)) := by
    have exact := fracOrder_sub one dom (theta_power_order one dom q) (theta_order one dom) (by dsimp only [q];omega)
    have neg : θ-y= -(y-θ) := by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    rw [neg];exact fracOrder_neg one dom exact
  have M := fracOrder_mul one dom highB (fracOrder_mul one dom (fracOrder_pow one dom tq t) pval)
  let v := (V:Int)-(h:Int)-(q*t:Nat)
  let product := (T-powK y s)*(powK (θ-y) t*valueAt y F m)
  have vM : FractionOrder dom product v := by
    apply (show -(V:Int)+(-(q:Int)*(t:Int)+(2*(V:Int)-(h:Int)))=v by
      rw [Int.neg_mul,←Int.natCast_mul];dsimp [v];omega) ▸ M
  have room : v<a := by
    change (q-1)*m≤s+t at budget
    have le := Nat.mul_le_mul_left q budget
    rw [Nat.mul_add,←bs,←Nat.mul_assoc] at le
    dsimp [v,a];omega
  have exact := sub_lower one dom bound2 vM room
  have spec := evaluate_strict_gauge one dom hq s V m t c ((base one dom).cast lam*e) k l g h j i F bd gauge y
  have eg : (base one dom).cast lam*e=e := by rw [scalar,(base one dom).one,one_mul]
  change valueAt (powK y q) F m=product+(c*strictTerm N y k g j-(_*e)*strictTerm N y l h i) at spec
  rw [eg] at spec
  have diff : valueAt (powK y q) F m-product=c*strictTerm N y k g j-e*strictTerm N y l h i := by
    rw [spec,add_comm product,sub_eq_add_neg,add_assoc,add_neg,add_zero]
  exact ⟨scalar,diff ▸ exact⟩

theorem strict_head_bounds (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h s V m t : Nat} (hg : ∃ d,g=p^d) (hh : ∃ d,h=p^d) (bs : B=A.elems.length*s) (BV : 2*B≤V)
    (gh : g<h) (hb : h<B) (k l j i : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h)
    (head : j+1=t+g) (head' : i+1=t+h) (lam : K) (nz : lam≠0) (c e : Coefficient one dom)
    (cinv : (powK (theta one dom) g-powK (theta one dom) V)*c=1)
    (einv : (powK (theta one dom) h-powK (theta one dom) V)*e=1) (pt : 0<t)
    (budget : (A.elems.length-1)*m≤s+t) (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      spread q F=nodeFactor s (powK θ V)*(powK (nodeFactor 1 θ) t*F)+
        (strictForcing N c ((base one dom).cast lam*e) k l g h j i).val) :
    lam=1 ∧ j+1<B-h ∧ i+1<B ∧ t<B := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let y := powK θ q
  obtain ⟨scalar,ord⟩ := first_difference one dom A hp size hq bs BV gh hb k l j i bg bh head head' lam nz c e cinv einv pt budget F bd gauge
  have ordL := strict_term_node_order one dom A hp size hq (by omega : g<B) hg k j bg head c
    (inverse_gap_order one dom (by omega) c cinv)
  have ordR := strict_term_node_order one dom A hp size hq hb hh l i bh head' e
    (inverse_gap_order one dom (by omega) e einv)
  let v := (V:Int)-(h:Int)-(q*t:Nat)
  have either : degreeOrder A one dom (j+1) 1≤B-h ∨ degreeOrder A one dom (i+1) 1≤B-h := by
    apply Classical.byContradiction;intro no
    have lo : B-h<degreeOrder A one dom (j+1) 1 := Nat.lt_of_not_ge (fun le => no (Or.inl le))
    have hi : B-h<degreeOrder A one dom (i+1) 1 := Nat.lt_of_not_ge (fun le => no (Or.inr le))
    have left : Lower one dom (c*strictTerm N y k g j) (v+1) := Or.inr ⟨_,ordL,by dsimp [v,q];omega⟩
    have right : Lower one dom (e*strictTerm N y l h i) (v+1) := Or.inr ⟨_,ordR,by dsimp [v,q];omega⟩
    rw [sub_eq_add_neg] at ord
    have absurd := exact_le_lower one dom ord (Lower.add one dom left (Lower.neg one dom right))
    change v+1≤v at absurd;omega
  have leL := degree_one_gt one dom A hp size hq (j+1) (by omega)
  have leR := degree_one_gt one dom A hp size hq (i+1) (by omega)
  rcases either with smaller|smaller <;> exact ⟨scalar,by omega,by omega,by omega⟩

end MZV.CarlitzCanonical
