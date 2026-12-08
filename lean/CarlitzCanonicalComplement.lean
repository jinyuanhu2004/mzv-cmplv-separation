import CarlitzPolynomialEvaluation
import CarlitzCutoffInterpolation

/-! The reduced complementary gauge implies separation of the actual
positive-offset canonical Thakur words. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace
  CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCutoffInterpolation CarlitzPellarin ValueAlgebra Joint WordCuts
open MZV.Carlitz.Analytic (Bounded bounded_add bounded_mul bounded_pow bounded_X)

variable {R : Type u} [CutoffRing R]

theorem map_cutoffCoeff {S : Type v} [CutoffRing S] (I : ScalarMap R S) {q : Nat} (N : Nodes R q) (y : R) (k : Nat) :
    I.cast (cutoffCoeff N y k)=cutoffCoeff (mapNodes I N) (I.cast y) k := by
  have sm (a : Nat → R) (r : Nat) : I.cast (degreeSum a r)=degreeSum (fun i => I.cast (a i)) r := by
    induction r with
    | zero => exact I.zero
    | succ r ih => rw [degreeSum,degreeSum,I.add,ih]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [cutoffCoeff.eq_1 N y k,cutoffCoeff.eq_1 (mapNodes I N) (I.cast y) k]
    by_cases z : k=0
    · rw [if_pos z,if_pos z,I.one]
    · rw [if_neg z,if_neg z,I.neg,sm];congr 1
      apply same_sum;intro i _
      by_cases e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k
      · rw [dif_pos e,dif_pos e,I.mul,map_g,ih _ (by omega)]
      · rw [dif_neg e,dif_neg e,I.zero]

def weakHead {q : Nat} (N : Nodes R q) (y : R) (k : Nat) := cutoffCoeff N y (k+1)+interpolator N y k

def companion {q : Nat} (N : Nodes R q) (y : R) (k g j : Nat) :=
  powK (specialPolynomial N k y) g*weakHead N y j

def companionPoly {q : Nat} (N : Nodes R q) (k g j : Nat) : Polynomial.Poly R :=
  companion (mapNodes Polynomial.consts N) Polynomial.Z k g j

theorem map_companion {S : Type v} [CutoffRing S] (I : ScalarMap R S) {q : Nat} (N : Nodes R q)
    (y : R) (k g j : Nat) :
    I.cast (companion N y k g j)=companion (mapNodes I N) (I.cast y) k g j := by
  rw [companion,I.mul,I.pow,map_special,weakHead,I.add,map_cutoffCoeff,map_interpolator];rfl

theorem companion_eval {q : Nat} (N : Nodes R q) (k g j : Nat) (y : R) :
    (Polynomial.evaluate y).cast (companionPoly N k g j)=companion N y k g j := by
  rw [companionPoly,map_companion,Polynomial.eval_Z]
  have nodes : mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N := by
    cases N with
    | mk t inv unit =>
      simp only [mapNodes,Polynomial.eval_const]
  rw [nodes]

theorem companion_coeffs {q : Nat} (N : Nodes R q) (k g j : Nat) :
    (companionPoly N k g j).val=companion (mapNodes constants N) (X 1) k g j := by
  change (Polynomial.incl (R:=R)).cast (companionPoly N k g j)=_
  rw [companionPoly,map_companion];rfl

private theorem boundedUp {m n : Nat} {F : Series R} (bd : Bounded F m) (le : m≤n) : Bounded F n :=
  fun i h => bd i (by omega)

private theorem diffBound {F G : Series R} {m : Nat} (bF : Bounded F m) (bG : Bounded G m) : Bounded (F-G) m := by
  intro i hi;change F.coeff i-G.coeff i=0;rw [bF i hi,bG i hi,sub_eq_add_neg,add_neg]

private theorem constBound (c : R) (d : Nat) : Bounded (Lift c) d := fun _ hi => if_neg (by omega)

theorem special_bound {q : Nat} (N : Nodes R q) (k : Nat) :
    Bounded (specialPolynomial (mapNodes constants N) k (X 1)) (ellDegree q k) := by
  have bp (n : Nat) : Bounded (product q (powK (X (K:=R) 1) q) (Lift N.t) n) (ellDegree q n) := by
    induction n with
    | zero => exact bounded_X 0
    | succ n ih =>
      rw [product,ellDegree,iterate_power,pow_iters,Xpow,Nat.one_mul,show q*q^n=q^(n+1) by rw [Nat.pow_succ']]
      exact bounded_mul (diffBound (constBound _ _) (bounded_X _)) ih
  have inv : Bounded (invL (mapNodes constants N) k) 0 := by rw [←map_invL];exact constBound _ _
  simpa only [specialPolynomial,Nat.add_zero] using bounded_mul (bp k) inv

theorem companion_bounded {q : Nat} (hq : 1<q) (N : Nodes R q) (k g j : Nat) :
    Bounded (companionPoly N k g j).val (g*ellDegree q k+q*(j+1)/(q-1)) := by
  rw [companion_coeffs]
  have weak : Bounded (weakHead (mapNodes constants N) (X 1) j) (q*(j+1)/(q-1)) :=
    bounded_add (cutoff_bounded hq N (j+1)) (boundedUp (interpolator_bounded hq N j)
      ((Nat.le_div_iff_mul_le (by omega : 0<q-1)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.mul_le_mul_left q (by omega)))))
  change Bounded (powK _ g*_) _
  rw [←series_pow];exact bounded_mul (bounded_pow (special_bound N k) g) weak

theorem companion_degree {q B m t g : Nat} (hq : 1<q) (balance : q*m=m+t+B)
    (k : Nat) (scale : B=q^(k+1)*g) (j : Nat) (head : j+1=t+g) :
    g*ellDegree q k+q*(j+1)/(q-1)≤m+t := by
  let e := q-1
  have pos : 0<e := by dsimp [e];omega
  have eq : e*(g*ellDegree q k)+q*g=B := by
    rw [scale,Nat.pow_succ',show e*(g*ellDegree q k)=e*ellDegree q k*g by ac_rfl,
      ←Nat.add_mul,CarlitzInterpolation.ell_cost hq]
  have extra : e*(q*(j+1)/e)≤q*t+q*g := by
    rw [←Nat.mul_add,←head,Nat.mul_comm e];exact Nat.div_mul_le_self ..
  have deg : e*(m+t)=B+q*t := by
    have step (s : Nat) : e*s+s=q*s := by rw [←Nat.succ_mul];congr 1;dsimp [e];omega
    rw [Nat.mul_add];have := step m;have := step t;omega
  have up : e*(g*ellDegree q k+q*(j+1)/e)≤e*(m+t) := by rw [Nat.mul_add,deg];omega
  by_cases le : g*ellDegree q k+q*(j+1)/e≤m+t
  · exact le
  · have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le le) pos;omega

def complementaryPolynomial {q : Nat} (N : Nodes R q) (k l g h j i : Nat) : Polynomial.Poly R :=
  companionPoly N k g j-companionPoly N l h i

private theorem eval_sub (y : R) (P Q : Polynomial.Poly R) :
    (Polynomial.evaluate y).cast (P-Q)=(Polynomial.evaluate y).cast P-(Polynomial.evaluate y).cast Q :=
  map_sub .. 

private theorem constant_gap {x y : R} (e : x-y=0) : x=y := by
  rw [←sub_plus x y,e,zero_add]

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

private theorem companion_center (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k g j : Nat) :
    let N := nodes one dom hq; companion N N.t k g j=1 := by
  let N := nodes one dom hq
  obtain ⟨F,FS⟩ := ambient_frobenius one dom A hp size hq
  have hc : specialPolynomial N k N.t=1 :=
    (specialPolynomial_node N k 0).trans (by change 1*1=1;rw [mul_one])
  change powK (specialPolynomial N k N.t) g*(cutoffCoeff N N.t (j+1)+interpolator N N.t j)=_
  rw [hc,pow_one_base,initial F N,at_theta A one dom F FS N (base one dom) j,zero_add,mul_one]

theorem actual_companion_node (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k g j n : Nat) (hg : ∃ s,g=p^s) (div : A.elems.length-1∣j+1) :
    let q := A.elems.length;let N := nodes one dom hq;let B := q^(k+1)*g;
    companion N (iterate q N.t n) k g j=
      powK (ell N n) ((B-g)+(j+1))*(incl one dom).cast
      (powerSum A n (B-g)*cutoff (powerSum A) (n+1) [j+1]) := by
  let q := A.elems.length
  let N := nodes one dom hq
  let I := incl one dom
  let y := iterate q N.t n
  let L := ell N n
  let b := q^(k+1)*g-g
  letI : Std.Associative (fun a b : Coefficient one dom => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Coefficient one dom => a*b) := ⟨mul_comm⟩
  have h := normalized_polynomial one dom A hp size hq hg k n
  change powK L b*I.cast (powerSum A n b)=powK (specialPolynomial N k y) g at h
  have w : weakHead N y j=powK L (j+1)*I.cast (cutoff (powerSum A) (n+1) [j+1]) := by
    have cut : cutoffCoeff N y (j+1)=powK L (j+1)*I.cast (cutoff (powerSum A) n [j+1]) := actual_cutoff one dom A hp size hq n j div
    have fact : interpolator N y j=powK L (j+1)*I.cast (powerSum A n (j+1)) := actual_interpolation one dom A hp size hq n j
    rw [weakHead,cut,fact,
      cutoff_succ_cons,show cutoff (powerSum A) n []=1 from rfl,mul_one,I.add,mul_add]
  change powK (specialPolynomial N k y) g*weakHead N y j=powK L (b+(j+1))*I.cast (powerSum A n b*cutoff (powerSum A) (n+1) [j+1])
  rw [←h,w,FieldMoments.pow_add L b (j+1),I.mul];ac_rfl

/-- The concrete reduction for equal-depth canonical Thakur words with positive
offset. Existence of the reduced complementary mixed gauge suffices; its
forcing polynomial, coefficient bounds, first-node evaluation, all finite
cutoff identities and passage to arbitrary prefixes are derived internally. -/
theorem separated_of_mixed_gauge (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h m t : Nat} (hg : ∃ s,g=p^s) (hh : ∃ s,h=p^s)
    (k l : Nat) (sg : B=A.elems.length^(k+1)*g) (sh : B=A.elems.length^(l+1)*h) (gh : g<h) (hb : h<B)
    (r j i : Nat) (headG : j+1=t+g) (headH : i+1=t+h) (evenG : A.elems.length-1∣j+1)
    (evenH : A.elems.length-1∣i+1) (pt : 0<t) (mB : m<B) (balance : A.elems.length*m=m+t+B)
    (u : Word) (pu : Positive u)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      ∃ F : Series (Coefficient one dom),Bounded F m ∧
        spread q F=nodeFactor B (powK θ (B*q^r))*(powK (nodeFactor 1 θ) t*F)+
        (complementaryPolynomial N k l g h j i).val) :
    zeta A (u++(j+1)::word A.elems.length B g r)≠zeta A (u++(i+1)::word A.elems.length B h r) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let D := complementaryPolynomial N k l g h j i
  let I := incl one dom
  have dd : Bounded D.val (m+t) := by
    change Bounded ((companionPoly N k g j).val+ -(companionPoly N l h i).val) (m+t)
    rw [←sub_eq_add_neg]
    exact diffBound (boundedUp (companion_bounded hq N k g j) (companion_degree hq balance k sg j headG))
      (boundedUp (companion_bounded hq N l h i) (companion_degree hq balance l sh i headH))
  have cd : valueAt θ D.val (m+t)=0 := by
    rw [←Polynomial.value_eq θ D dd]
    change (Polynomial.evaluate θ).cast (companionPoly N k g j-companionPoly N l h i)=0
    rw [eval_sub,companion_eval,companion_eval,
      show companion N θ k g j=1 from companion_center one dom A hp size hq k g j,
      show companion N θ l h i=1 from companion_center one dom A hp size hq l h i,sub_eq_add_neg,add_neg]
  obtain ⟨F,bF,eq⟩ := gauge
  have dZero := (complementary_gauge_zero one dom hq mB pt balance (powK θ (B*q^r)) F D.val bF dd eq cd).2
  have d0 : D=0 := Subtype.ext dZero
  apply separated_of_complement one dom A hp size hq hg hh ⟨k+1,sg⟩ ⟨l+1,sh⟩ gh hb r u pu (by omega) (by omega)
  intro n
  let y := iterate q N.t n
  have eval := congrArg (Polynomial.evaluate y).cast d0
  change (Polynomial.evaluate y).cast (companionPoly N k g j-companionPoly N l h i)=(Polynomial.evaluate y).cast 0 at eval
  rw [(Polynomial.evaluate y).zero,eval_sub,companion_eval,companion_eval] at eval
  have eq := constant_gap eval
  have ng := actual_companion_node one dom A hp size hq k g j n hg evenG
  have nh := actual_companion_node one dom A hp size hq l h i n hh evenH
  change companion N y k g j=_ at ng
  change companion N y l h i=_ at nh
  rw [←sg] at ng;rw [←sh] at nh
  rw [ng,nh,show B-g+(j+1)=B+t by omega,show B-h+(i+1)=B+t by omega] at eq
  let L := ell N n
  let U := invL N n
  have inv : powK U (B+t)*powK L (B+t)=1 := by rw [←pow_mul,mul_comm U,unit_ell,pow_one_base]
  have canceled := congrArg (powK U (B+t)*·) eq
  change powK U (B+t)*(powK L (B+t)*I.cast _)=powK U (B+t)*(powK L (B+t)*I.cast _) at canceled
  rw [←mul_assoc,inv,one_mul,←mul_assoc,inv,one_mul] at canceled
  exact embed_injective one dom canceled

end MZV.CarlitzCanonical
