import ThakurBinaryPlaceGauge

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
open OrdinaryGauge
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

theorem exact_lower {z : R} {v : Int} (e : FractionOrder dom z v) : Lower one dom z v :=
  Or.inr ⟨v,e,Int.le_refl _⟩

theorem poly_bound (Q : Poly R) : ∃v,ChartBound one dom Q.val v := by
  by_cases z:Q.val=0
  · exact ⟨0,fun i=>Or.inl (congrArg (fun s:Series R=>s.coeff i) z)⟩
  obtain ⟨d,bd⟩:=Q.property
  obtain ⟨v,h⟩:=least_chart_exists one dom bd z
  exact ⟨v,h.bound⟩

theorem near_zero (Q : Poly R) {v : Int} (h : ChartBound one dom Q.val v) (q : Nat) :
    Lower one dom ((Polynomial.evaluate (xp q)).cast Q-Q.val.coeff 0) (v+(q:Int)) ∧
    Lower one dom ((Polynomial.evaluate (xp q)).cast Q) v := by
  obtain ⟨d,bd⟩:=Q.property
  change Lower one dom (Polynomial.chosenValue (xp q) Q-Q.val.coeff 0) _ ∧ Lower one dom (Polynomial.chosenValue (xp q) Q) _
  rw [Polynomial.value_eq (xp q) Q bd]
  let z:=Q.val.coeff 0
  let f:=fun i=>Q.val.coeff i*powK (xp q) i
  have first (d : Nat) : Lower one dom (valueAt (xp q) Q.val d-z) (v+q) := by
    induction d with
    | zero=>
      change Lower one dom ((0+z*1)-z) _;rw [mul_one,zero_add,sub_eq_add_neg,add_neg];exact Or.inl rfl
    | succ d ih=>
      have t:= (h (d+1)).mul one dom (exact_lower one dom (fracOrder_pow one dom (xp_order one dom q) (d+1)))
      have le:=Nat.le_mul_of_pos_right q (Nat.succ_pos d)
      have add : Lower one dom (f (d+1)) (v+q):=t.mono one dom (by rw [←Int.natCast_mul];exact Int.add_le_add_left (Int.ofNat_le.mpr le) v)
      change Lower one dom ((valueAt (xp q) Q.val d+f (d+1))-z) _
      have e (a b c:R) : (a+b)-c=(a-c)+b:=by simp only [sub_eq_add_neg];ac_rfl
      rw [e];exact ih.add one dom add
  have fs:=first d
  refine ⟨fs,?_⟩
  rw [←sub_plus (valueAt (xp q) Q.val d) z]
  exact (fs.mono one dom (by omega : v≤v+(q:Int))).add one dom (h 0)

theorem unit_power_near (n w : Nat) :
    Lower one dom (powK (unitFactor one dom n) w-1) ((2^(n+1)-1:Nat):Int) := by
  let D:=2^(n+1)-1
  have ord (w : Nat) : FractionOrder dom (@powK R _ (unitFactor one dom n) w) 0:=by simpa using fracOrder_pow one dom (unitFactor_order one dom n) w
  induction w with
  | zero=>change Lower one dom (1-1:R) _;rw [sub_eq_add_neg,add_neg];exact Or.inl rfl
  | succ w ih=>
    let u:=powK (unitFactor one dom n) w
    have err:= (exact_lower one dom (xp_order one dom D)).mul one dom (exact_lower one dom (ord w))
    rw [Int.add_zero] at err
    change Lower one dom ((1+xp D)*u-1) _
    have e:(1+xp D)*u-1=(u-1)+xp D*u:=by rw [add_mul,one_mul];simp only [sub_eq_add_neg];ac_rfl
    rw [e];exact ih.add one dom err

/-- The reversed cutoffs of a rational polynomial numerator have geometrically
decaying first differences, in every positive depth and for weak cutoffs as well. -/
theorem numerator_decay (A : Alphabet K) (size : A.elems.length=2) (w : Nat) (D : Nat→R)
    (Q : Poly R) (qval : ∀n, (Polynomial.evaluate (xp (2^n))).cast Q=
      (xp (n*w)*powK (units one dom n) w)*D n) :
    ∃v:Int,∀n,Lower one dom (D (n+1)+powK θ w*D n) (v+(2^n:Nat)-((n+1)*w:Nat)) := by
  obtain ⟨v,bnd⟩:=poly_bound one dom Q
  let val:=fun j=>(Polynomial.evaluate (xp (2^j))).cast Q
  let U:=fun j=>powK (units one dom j) w
  let e:=fun n=>xp (n*w)*U n
  have orig (n : Nat) : val n=e n*D n:=qval n
  refine ⟨v,fun n=>?_⟩
  let T:=powK (unitFactor one dom n) w
  have qpow:2^n≤2^(n+1)-1:=by rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=n);omega
  have first:=near_zero one dom Q bnd (2^n)
  have second:=near_zero one dom Q bnd (2^(n+1))
  have powle : 2^n≤2^(n+1):=Nat.pow_le_pow_right (by decide) (by omega)
  have both:=((second.1.mono one dom (Int.add_le_add_left (Int.ofNat_le.mpr powle) v : v+(2^n:Nat)≤v+(2^(n+1):Nat))).add one dom first.1)
  have tail:= (unit_power_near one dom n w).mul one dom first.2
  have low : Lower one dom (val (n+1)+T*val n) (v+(2^n:Nat)) := by
    have eq : val (n+1)+T*val n=((val (n+1)-Q.val.coeff 0)+(val n-Q.val.coeff 0))+(T-1)*val n := by
      rw [sub_mul,one_mul];simp only [sub_eq_add_neg,neg_same one dom A size]
      have a:=char_two one dom A size (Q.val.coeff 0)
      have b:=char_two one dom A size (val n)
      calc _ = (val (n+1)+T*val n)+((Q.val.coeff 0+Q.val.coeff 0)+(val n+val n)) := by rw [a,b,add_zero,add_zero]
           _ = _ := by ac_rfl
    rw [eq];exact both.add one dom (tail.mono one dom (by omega))
  have scale:e (n+1)*powK θ w=T*e n:=by
    dsimp only [e,U,units,T];rw [Nat.succ_mul,BinaryFactors.x_add,pow_mul]
    have unit: xp w*powK θ w=1:=by rw [mul_comm];exact theta_exponents one dom w
    calc _=(xp w*powK θ w)*(powK (unitFactor one dom n) w*(xp (n*w)*powK (units one dom n) w)) := by ac_rfl
         _=_ := by rw [unit,one_mul]
  have eq : val (n+1)+T*val n=e (n+1)*(D (n+1)+powK θ w*D n):=by rw [orig,orig,mul_add,←mul_assoc _ (powK θ _),scale];simp only [mul_assoc]
  rw [eq] at low
  let k:=(n+1)*w
  have lev : FractionOrder dom (e (n+1)) (k:Int) := by
    have a:=fracOrder_mul one dom (xp_order one dom k) (fracOrder_pow one dom (units_order one dom (n+1)) w)
    simpa only [Int.zero_mul,Int.add_zero] using a
  by_cases z:D (n+1)+powK θ w*D n=0
  · exact Or.inl z
  obtain ⟨t,ord⟩:=fracOrder_exists one dom z
  have cut:=exact_le_lower one dom (fracOrder_mul one dom lev ord) low
  exact Or.inr ⟨t,ord,by change v+(2^n:Nat)-(k:Int)≤t;omega⟩

/-- If the double is Eulerian its reversed finite cutoffs have a geometrically
decaying first difference after subtracting θ^w times the preceding cutoff. -/
theorem double_decay (A : Alphabet K) (size : A.elems.length=2) (b c : Nat) (bp : 0<b) (cp : 0<c)
    (eu : Weak.Eulerian A [b,c]) :
    let w:=b+c;let D:=fun n=>degreeSum (correction one dom A b c) n
    ∃v:Int,∀n,Lower one dom (D (n+1)+powK θ w*D n) (v+(2^n:Nat)-((n+1)*w:Nat)) := by
  obtain ⟨Q,qval⟩:=reversed_numerator one dom A size b c bp cp eu
  exact numerator_decay one dom A size _ _ Q qval

end MZV.ThakurVisibility.BinaryPlace
