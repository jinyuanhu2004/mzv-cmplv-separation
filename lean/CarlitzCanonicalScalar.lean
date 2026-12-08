import CarlitzCanonicalFirstChart

/-! Scalar rigidity and the first Frobenius value of a strict canonical gauge. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzResidues CarlitzPellarin ValueAlgebra Joint ThakurGauss
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

private theorem scalar_cross {R : Type v} [CutoffRing R] (z y T c d lam : R)
    (ic : (z-T)*c=1) (id : (y-T)*d=1) :
    ((z-T)*(y-T))*(c-lam*d)=(lam-1)*T+(y-lam*z) := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
  rw [mul_sub,show (z-T)*(y-T)*c=((z-T)*c)*(y-T) by ac_rfl,
    show (z-T)*(y-T)*(lam*d)=((y-T)*d)*(lam*(z-T)) by ac_rfl,ic,id,one_mul,one_mul,
    mul_sub,sub_mul,one_mul]
  apply add_cancel (c:=lam*z)
  rw [add_assoc (_-_) (y-lam*z),sub_plus]
  simp only [sub_eq_add_neg]
  have negdiff : -(lam*z+ -(lam*T))= -(lam*z)+lam*T := by
    symm;apply neg_unique
    calc
      _ = (-(lam*z)+lam*z)+(lam*T+ -(lam*T)) := by ac_rfl
      _ = _ := by rw [left_neg,add_neg,add_zero]
  rw [negdiff]
  calc
    _ = ((-(lam*z))+(lam*z))+((lam*T+ -T)+y) := by ac_rfl
    _ = _ := by rw [left_neg,zero_add]

theorem scalar_gap {g h B V : Nat} (gh : g<h) (hb : h<B) (bv : B<V) (lam : K) (nz : lam≠0)
    (c d : Coefficient one dom) (ic : (powK (theta one dom) g-powK (theta one dom) V)*c=1)
    (id : (powK (theta one dom) h-powK (theta one dom) V)*d=1)
    (lower : Lower one dom (c-(base one dom).cast lam*d) (2*(V:Int)-(B:Int))) :
    lam=1 ∧ FractionOrder dom (c-(base one dom).cast lam*d) (2*(V:Int)-(h:Int)) := by
  let θ := theta one dom
  let z := powK θ g
  let y := powK θ h
  let T := powK θ V
  let L := (base one dom).cast lam
  let om := c-L*d
  have cross := scalar_cross z y T c d L ic id
  have diff (j : Nat) (jv : j<V) : FractionOrder dom (powK θ j-T) (-(V:Int)) := by
    have f := fracOrder_sub one dom (theta_power_order one dom V) (theta_power_order one dom j) (by omega)
    have e : powK θ j-T= -(T-powK θ j) := by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    exact e ▸ fracOrder_neg one dom f
  have den := fracOrder_mul one dom (diff g (by omega)) (diff h (by omega))
  have lift : Lower one dom (((z-T)*(y-T))*om) (-(B:Int)) := by
    have d0 : Lower one dom ((z-T)*(y-T)) (-(V:Int)+ -(V:Int)) := Or.inr ⟨_,den,Int.le_refl _⟩
    exact (d0.mul one dom lower).mono one dom (by omega)
  have lty := theta_power_order one dom h
  have ltz : FractionOrder dom (L*z) (-(g:Int)) := by
    simpa only [Int.zero_add] using fracOrder_mul one dom (constant_order one dom nz) (theta_power_order one dom g)
  have lo := fracOrder_sub one dom lty ltz (by omega)
  have scalar : lam=1 := by
    apply Classical.byContradiction;intro ne
    have nn : lam-1≠0 := by intro eq;rw [←sub_plus lam 1,eq,zero_add] at ne;exact ne rfl
    have l1 : FractionOrder dom (L-1) 0 := by
      have scaled := constant_order one dom nn
      rw [map_sub,(base one dom).one] at scaled;exact scaled
    have largest : FractionOrder dom ((L-1)*T) (-(V:Int)) := by
      simpa only [Int.zero_add] using fracOrder_mul one dom l1 (theta_power_order one dom V)
    have psi : Lower one dom (y-L*z) (-(B:Int)) := Or.inr ⟨_,lo,by omega⟩
    have eq : (((z-T)*(y-T))*om)+ -(y-L*z)=(L-1)*T := by
      change (((z-T)*(y-T))*(c-L*d))+_=_
      rw [cross,add_assoc,add_neg,add_zero]
    have low := lift.add one dom (psi.neg one dom)
    rw [eq] at low
    have bad := exact_le_lower one dom largest low;omega
  have exactnum : FractionOrder dom (((z-T)*(y-T))*om) (-(h:Int)) := by
    have el : L=1 := by dsimp only [L];rw [scalar,(base one dom).one]
    change FractionOrder dom (((z-T)*(y-T))*(c-L*d)) _
    rw [cross,el,sub_eq_add_neg (1:Coefficient one dom) 1,add_neg,zero_mul,zero_add,one_mul]
    exact fracOrder_sub one dom (theta_power_order one dom h) (theta_power_order one dom g) (by omega)
  have nonzero : om≠0 := by
    intro e;apply fracOrder_nonzero one dom exactnum;rw [e,mul_zero]
  obtain ⟨u,uo⟩ := fracOrder_exists one dom nonzero
  have result := order_unique (fracOrder_mul one dom den uo) exactnum
  exact ⟨scalar,(show u=2*(V:Int)-(h:Int) by omega) ▸ uo⟩

theorem strict_center (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k g j : Nat) :
    let N := nodes one dom hq; strictTerm N N.t k g j=1 := by
  let N := nodes one dom hq
  obtain ⟨F,FS⟩ := ambient_frobenius one dom A hp size hq
  have e : specialPolynomial N k N.t=1 := (specialPolynomial_node N k 0).trans (by change 1*1=1;rw [mul_one])
  change interpolator N N.t j*powK (specialPolynomial N k N.t) g=1
  rw [at_theta A one dom F FS N (base one dom),e,pow_one_base,mul_one]

theorem strict_scalar_and_value (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h s V m t : Nat} (bs : B=A.elems.length*s) (BV : B<V)
    (gh : g<h) (hb : h<B) (k l j i : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h)
    (head : j+1=t+g) (head' : i+1=t+h) (lam : K) (nz : lam≠0) (c e : Coefficient one dom)
    (cinv : (powK (theta one dom) g-powK (theta one dom) V)*c=1)
    (einv : (powK (theta one dom) h-powK (theta one dom) V)*e=1) (pt : 0<t)
    (budget : (A.elems.length-1)*m≤s+t) (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      spread q F=nodeFactor s (powK θ V)*(powK (nodeFactor 1 θ) t*F)+
        (strictForcing N c ((base one dom).cast lam*e) k l g h j i).val) :
    lam=1 ∧ FractionOrder dom (valueAt (R:=Coefficient one dom) (powK (theta one dom) A.elems.length) F m) (2*(V:Int)-(h:Int)) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let L := (base one dom).cast lam
  have high := actual_solution_bound one dom A hq bs BV gh hb k l j i bg bh head head' lam nz c e cinv einv budget F bd gauge
  have lower := chart_value one dom (powK θ q) m high
  have eval := evaluate_strict_gauge one dom hq s V m t c (L*e) k l g h j i F bd gauge θ
  change valueAt (powK θ q) F m=(_-_)*(powK (θ-θ) t*_)+(c*strictTerm N θ k g j-(L*e)*strictTerm N θ l h i) at eval
  rw [sub_eq_add_neg θ θ,add_neg,pow_zero_base pt,zero_mul,mul_zero,zero_add,
    show strictTerm N θ k g j=1 from strict_center one dom A hp size hq k g j,
    show strictTerm N θ l h i=1 from strict_center one dom A hp size hq l h i,mul_one,mul_one] at eval
  rw [eval] at lower
  rw [eval]
  exact scalar_gap one dom gh hb BV lam nz c e cinv einv lower

end MZV.CarlitzCanonical
