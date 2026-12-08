import CarlitzCanonicalGaugeDescent

/-! Reduction of the strict summand, including its interpolation normalization. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzPellarin ValueAlgebra Joint
open MZV.Carlitz.Analytic (Bounded bounded_mul bounded_add)

variable {R : Type u} [CutoffRing R]

def strictTerm {q : Nat} (N : Nodes R q) (y : R) (k g j : Nat) :=
  interpolator N y j*powK (specialPolynomial N k y) g

def strictTermPoly {q : Nat} (N : Nodes R q) (k g j : Nat) : Polynomial.Poly R :=
  strictTerm (mapNodes Polynomial.consts N) Polynomial.Z k g j

theorem map_strictTerm {S : Type v} [CutoffRing S] (I : ScalarMap R S) {q : Nat} (N : Nodes R q)
    (y : R) (k g j : Nat) : I.cast (strictTerm N y k g j)=strictTerm (mapNodes I N) (I.cast y) k g j := by
  rw [strictTerm,I.mul,I.pow,map_interpolator,map_special];rfl

theorem strictTerm_eval {q : Nat} (N : Nodes R q) (k g j : Nat) (y : R) :
    (Polynomial.evaluate y).cast (strictTermPoly N k g j)=strictTerm N y k g j := by
  rw [strictTermPoly,map_strictTerm,Polynomial.eval_Z]
  have nodes : mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N := by
    cases N with
    | mk t inv unit => simp only [mapNodes,Polynomial.eval_const]
  rw [nodes]

def strictForcing {q : Nat} (N : Nodes R q) (c e : R) (k l g h j i : Nat) : Polynomial.Poly R :=
  Polynomial.consts.cast c*strictTermPoly N k g j-Polynomial.consts.cast e*strictTermPoly N l h i

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- The degree-normalized strict summand at every node is the canonical
window times an explicit polynomial, with a fixed constant c. -/
theorem actual_strict_term (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ s,g=p^s) (k : Nat) (scaleB : B=A.elems.length^(k+1)*g)
    (r j : Nat) :
    let q := A.elems.length; let N := nodes one dom hq; let V := B*q^r; let T := powK N.t V;
    ∃ c, ((powK N.t g-T)*fixedProduct q B T N.t r)*c=1 ∧ ∀ n,
      powK (ell N n) ((j+1)+(V-g))*(incl one dom).cast (powerSum A n (j+1)*cutoff (powerSum A) n (word q B g r))=
        window q B T (iterate q N.t n) (r+1)*(c*strictTerm N (iterate q N.t n) k g j) := by
  let q := A.elems.length
  let N := nodes one dom hq
  let V := B*q^r
  let T := powK N.t V
  let I := incl one dom
  obtain ⟨c,inv,ev⟩ := canonical_polynomial_cutoff one dom A hp size hq hg k scaleB r
  refine ⟨c,inv,?_⟩;intro n
  let y := iterate q N.t n
  let L := ell N n
  let U := I.cast (cutoff (powerSum A) n (word q B g r))
  let W := window q B T y (r+1)
  have s : interpolator N y j=powK L (j+1)*I.cast (powerSum A n (j+1)) := actual_interpolation one dom A hp size hq n j
  have h : powK L (V-g)*U=c*(W*powK (specialPolynomial N k y) g) := ev n
  letI : Std.Associative (fun x y : Coefficient one dom => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one dom => x*y) := ⟨mul_comm⟩
  change powK L ((j+1)+(V-g))*I.cast (powerSum A n (j+1)*cutoff (powerSum A) n (word q B g r))=
    W*(c*(interpolator N y j*powK (specialPolynomial N k y) g))
  rw [FieldMoments.pow_add L (j+1) (V-g),I.mul]
  change (powK L (j+1)*powK L (V-g))*(I.cast (powerSum A n (j+1))*U)=_
  calc
    _ = (powK L (j+1)*I.cast (powerSum A n (j+1)))*(powK L (V-g)*U) := by ac_rfl
    _ = _ := by rw [←s,h];ac_rfl

/-- Given the lifted strict difference (either scalar is allowed), the
canonical-window cutoff yields a reduced first gauge of degree ≤(s+t)/(q−1).
No divisibility condition on s+t is needed. -/
theorem strict_gauge_reduction (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h s : Nat} (hg : ∃ a,g=p^a) (k l r j i t : Nat)
    (bg : B=A.elems.length^(k+1)*g) (bs : B=A.elems.length*s) (ps : 0<s)
    (c e lam : Coefficient one dom)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;let V := B*q^r;let T := powK θ V;
      ∃ F : Series (Coefficient one dom),Bounded F ((V+t)/(q-1)) ∧
        spread q F=powK (nodeFactor 1 θ) (V+t)*F+window q B (Lift T) (X 1) (r+1)*
          (strictForcing N c (lam*e) k l g h j i).val) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;let V := B*q^r;let T := powK θ V;
    let d := fixedProduct q B T θ r;
    ∃ b : Series (Coefficient one dom),Bounded b ((s+t)/(q-1)) ∧
      spread q b=nodeFactor s T*(powK (nodeFactor 1 θ) t*b)+
        (strictForcing N (d*c) (lam*(d*e)) k l g h j i).val := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let V := B*q^r
  let T := powK θ V
  let d := fixedProduct q B T θ r
  let D := strictForcing N c (lam*e) k l g h j i
  let D' := strictForcing N (d*c) (lam*(d*e)) k l g h j i
  let H := powK (nodeFactor 1 θ) t
  let I := incl one dom
  have vEq : s*q^(r+1)=V := by dsimp only [V];change B=q*s at bs;rw [bs,Nat.pow_succ];ac_rfl
  have pv : ∃ u,V=p^u := by
    obtain ⟨a,ha⟩ := hg
    exact ⟨f*(k+1)+a+f*r,by dsimp [V,q];rw [bg,ha,size,Nat.pow_add p (f*(k+1)+a) (f*r),
      Nat.pow_add p (f*(k+1)) a,Nat.pow_mul,Nat.pow_mul]⟩
  have Frob : Frobenius (Series (Coefficient one dom)) p := ⟨hp.1,FieldFrobenius.pow_add_prime hp.1
    (FieldFrobenius.series_characteristic (scalar_characteristic one dom (characteristic_of_prime_power A one dom hp size)))
    (FieldFrobenius.series_domain (ambient_domain one dom))⟩
  have b : powK (nodeFactor 1 θ) V=nodeFactor V T := node_power Frob θ pv
  have cost : (V+t)/(q-1)=(s+t)/(q-1)+removed q s (r+1) := by
    have dstat := removed_weight hq s (r+1)
    change (q-1)*removed q s (r+1)+s=s*q^(r+1) at dstat
    rw [vEq] at dstat
    rw [show V+t=(s+t)+(q-1)*removed q s (r+1) by omega,Nat.add_mul_div_left _ _ (by dsimp [q];omega)]
  have windowEq := tower_window q s T (r+1)
  change B=q*s at bs
  rw [←bs] at windowEq
  obtain ⟨F,bF,eq⟩ := gauge
  change Bounded F ((V+t)/(q-1)) at bF
  rw [cost] at bF
  have unit : ∃ a,a*T=1 := ⟨I.cast (X V),(mul_comm ..).trans (theta_exponents one dom V)⟩
  have pH : isPoly H := by
    obtain ⟨d,bd⟩ := isPoly_node 1 θ
    exact ⟨t*d,by change Bounded (powK (nodeFactor 1 θ) t) _;rw [←series_pow];exact MZV.Carlitz.Analytic.bounded_pow bd t⟩
  let G := Lift d*F
  have bG : Bounded G ((s+t)/(q-1)+removed q s (r+1)) :=
    fun n hn => by change (Lift d*F).coeff n=0;rw [lift_coeff,bF n hn,mul_zero]
  letI : Std.Associative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_comm⟩
  have dD : Lift d*D.val=D'.val := by
    change Lift d*(Lift c*(strictTermPoly N k g j).val+ -(Lift (lam*e)*(strictTermPoly N l h i).val))=
      Lift (d*c)*(strictTermPoly N k g j).val+ -(Lift (lam*(d*e))*(strictTermPoly N l h i).val)
    rw [mul_add,mul_neg,←mul_assoc,←constants.mul,←mul_assoc,←constants.mul]
    congr 3
    rw [←mul_assoc,mul_comm d lam,mul_assoc]
  have lifted : spread q G=nodeFactor (s*q^(r+1)) T*(H*G)+tower q s T (r+1)*D'.val := by
    change spread q F=powK (nodeFactor 1 θ) (V+t)*F+window q B (Lift T) (X 1) (r+1)*D.val at eq
    rw [FieldMoments.pow_add,b,←windowEq] at eq
    rw [show G=Lift d*F from rfl,spread_scale,eq,mul_add,←dD,vEq]
    dsimp only [H];congr 1 <;> ac_rfl
  exact canonical_gauge_descent (q:=q) (by dsimp [q];omega) ps T unit H D'.val pH D'.property (r+1) ((s+t)/(q-1)) G bG lifted

end MZV.CarlitzCanonical
