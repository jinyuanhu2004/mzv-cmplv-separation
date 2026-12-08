import CarlitzCanonicalQuotient
import CarlitzCanonicalRoot

/-! The reversed complementary gauge, in the valuation ring at infinity. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace
  CarlitzInterpolation CarlitzInterpolationAmbient CarlitzResidues CarlitzPellarin ValueAlgebra Joint

variable {R : Type u} {T : Type v} [CutoffRing R] [CutoffRing T]

private def integral (I : ScalarMap R T) (z : T) := ∃ x,I.cast x=z

private theorem integral_mul (I : ScalarMap R T) {x y : T} (hx : integral I x) (hy : integral I y) :
    integral I (x*y) := by
  obtain ⟨a,rfl⟩ := hx;obtain ⟨b,rfl⟩ := hy;exact ⟨a*b,I.mul ..⟩

private theorem integral_sum (I : ScalarMap R T) (n : Nat) (a : Fin n → T) (h : ∀ i,integral I (a i)) :
    integral I (sumBelow n a) := by
  induction n with
  | zero => exact ⟨0,I.zero⟩
  | succ n ih => obtain ⟨b,hb⟩ := h 0;obtain ⟨c,hc⟩ := ih (fun i => a i.succ) (fun i => h i.succ)
                 exact ⟨b+c,by rw [I.add,hb,hc];rfl⟩

private theorem integral_power (I : ScalarMap R T) (b : Series T) (hb : ∀ i,integral I (b.coeff i)) (n i : Nat) :
    integral I ((powK b n).coeff i) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => exact ⟨1,I.one⟩
    | succ i => exact ⟨0,I.zero⟩
  | succ n ih =>
    exact integral_sum I (i+1) _ (fun j => integral_mul I (hb j.val) (ih (i-j.val)))

private theorem integral_recover (I : ScalarMap R T) (B P : Series T) (b0 : B.coeff 0=1) (n : Nat)
    (bint : ∀ i,integral I (B.coeff i)) (low : ∀ i,i<n → integral I (P.coeff i))
    (prod : integral I ((B*P).coeff n)) : integral I (P.coeff n) := by
  let a (i : Fin n) := B.coeff i.succ.val*P.coeff (n-i.succ.val)
  have tail := integral_sum I n a (fun i => integral_mul I (bint _) (low _ (by
    change n-(i.val+1)<n;omega)))
  obtain ⟨u,hu⟩ := tail;obtain ⟨v,hv⟩ := prod
  have split : (B*P).coeff n=P.coeff n+sumBelow n a := by
    change B.coeff 0*P.coeff (n-0)+_=_
    rw [b0,Nat.sub_zero,one_mul]
  exact ⟨v-u,by rw [map_sub,hv,split,hu,sub_eq_add_neg,add_assoc,add_neg,add_zero]⟩

/-- The formal substitution of Z^q, over the ambient coefficient field.
Only positive q is used. -/
def spread (q : Nat) (P : Series R) : Series R := ⟨fun n => if n%q=0 then P.coeff (n/q) else 0⟩

variable {K : Type w} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

private theorem x_power (n : Nat) : powK ((incl one dom).cast (X 1)) n=(incl one dom).cast (X n) := by
  rw [←(incl one dom).pow,Xpow,Nat.one_mul]

private theorem rescale_multiplier (t : Nat) :
    let I := incl one dom; let θ := theta one dom; let x := I.cast (X 1);
    (dilate x).cast (powK (1-Lift θ*X 1) t) =powK (1-X 1) t := by
  let I := incl one dom
  let θ := theta one dom
  let x := I.cast (X 1)
  letI : Std.Associative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_comm⟩
  change (dilate x).cast _=_
  rw [(dilate x).pow,map_sub,(dilate x).one,(dilate x).mul,dilate_lift,dilate_x,←mul_assoc]
  have root : Lift θ*Lift x=1 := by
    change constants.cast θ*constants.cast x=_
    rw [←constants.mul,theta_x,constants.one]
  rw [root,one_mul]

/-- Every reversed coefficient at index j<B has theta-degree at most j:
equivalently, multiplying it by x^j places it in K[[x]]. This is obtained
from the polynomial congruence itself. -/
theorem reversal_integral {q B : Nat} (hq : 1<q) (t : Nat) (P : Series (Coefficient one dom))
    (p0 : P.coeff 0=1) (cong : ∀ j,j<B →
      (spread q P).coeff j=(powK (1-Lift (theta one dom)*X 1) t*P).coeff j) :
    ∀ j,j<B → ∃ s : Series K,(incl one dom).cast s=(incl one dom).cast (X j)*P.coeff j := by
  let I := incl one dom
  let x := I.cast (X 1)
  let D := dilate x
  let U := D.cast P
  let M := powK (1-X 1 : Series (Coefficient one dom)) t
  have Mint (j : Nat) : integral I (M.coeff j) := by
    apply integral_power I _ _ t j
    intro n;cases n with
    | zero => exact ⟨1,by rw [I.one];change _=1-0;rw [sub_eq_add_neg,neg_zero,add_zero]⟩
    | succ n =>
      cases n with
      | zero => exact ⟨-1,by rw [I.neg,I.one];change _=0-1;rw [sub_eq_add_neg,zero_add]⟩
      | succ n => exact ⟨0,by rw [I.zero];change _=0-0;rw [sub_eq_add_neg,add_neg]⟩
  have M0 : M.coeff 0=1 := by
    change constantTerm.cast (powK _ t)=1
    rw [constantTerm.pow,show constantTerm.cast (1-X (K:=Coefficient one dom) 1)=1 by
      change 1-0=1;rw [sub_eq_add_neg,neg_zero,add_zero],pow_one_base]
  have fix (j : Nat) (hj : j<B) : (D.cast (spread q P)).coeff j=(M*U).coeff j := by
    have eq := congrArg (powK x j*·) (cong j hj)
    change (D.cast (spread q P)).coeff j=(D.cast (powK (1-Lift (theta one dom)*X 1) t*P)).coeff j at eq
    rw [D.mul,rescale_multiplier one dom] at eq
    exact eq
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have nrm (i : Nat) : U.coeff i=I.cast (X i)*P.coeff i := by
      change powK x i*P.coeff i=_;rw [x_power]
    change integral I (I.cast (X j)*P.coeff j)
    rw [←nrm]
    by_cases zero : j=0
    · subst j;change integral I (powK x 0*P.coeff 0);rw [p0,powK,mul_one];exact ⟨1,I.one⟩
    apply integral_recover I M U M0 j Mint (fun i hi => nrm i ▸ ih i hi (by omega))
    rw [←fix j hj]
    change integral I (powK x j*(if j%q=0 then P.coeff (j/q) else 0))
    by_cases div : j%q=0
    · rw [if_pos div]
      have lower : j/q<j := Nat.div_lt_self (by omega) hq
      obtain ⟨u,hu⟩ := ih (j/q) lower (by omega)
      have split : I.cast (X j)=I.cast (X (j-j/q))*I.cast (X (j/q)) := by
        rw [←I.mul,Xadd];congr 2;omega
      exact ⟨X (j-j/q)*u,by rw [I.mul,hu,x_power,split,mul_assoc]⟩
    · rw [if_neg div,mul_zero];exact ⟨0,I.zero⟩

/-- A normalized reversal of a degree-m polynomial is evaluated at x^q.
All its terms beyond the constant belong to x K[[x]], so the value is nonzero. -/
theorem reversed_value_is_unit {q B m : Nat} (hq : 1<q) (mb : m<B) (t : Nat) (P : Series (Coefficient one dom))
    (p0 : P.coeff 0=1) (cong : ∀ j,j<B →
      (spread q P).coeff j=(powK (1-Lift (theta one dom)*X 1) t*P).coeff j) :
    ∃ s : Series K,s.coeff 0=1 ∧ (incl one dom).cast s=
      degreeSum (fun i => (incl one dom).cast (X (q*i))*P.coeff i) (m+1) := by
  let I := incl one dom
  let term i := I.cast (X (q*i))*P.coeff i
  have bound := reversal_integral one dom hq t P p0 cong
  have small (i : Nat) (pi : 0<i) (le : i≤m) : ∃ z : Series K,z.coeff 0=0 ∧ I.cast z=term i := by
    obtain ⟨s,hs⟩ := bound i (by omega)
    have hi : i<q*i := by simpa using Nat.mul_lt_mul_of_pos_right hq pi
    have split : I.cast (X (q*i))=I.cast (X (q*i-i))*I.cast (X i) := by rw [←I.mul,Xadd];congr 2;omega
    exact ⟨X (q*i-i)*s,by rw [monomial_mul_coeff,if_neg (by omega)],by
      change I.cast (_*_)=I.cast (X (q*i))*P.coeff i;rw [I.mul,hs,split,mul_assoc]⟩
  have ind (n : Nat) (hn : n≤m) : ∃ s : Series K,s.coeff 0=1 ∧ I.cast s=degreeSum term (n+1) := by
    induction n with
    | zero =>
      refine ⟨1,rfl,?_⟩
      change I.cast 1=0+(I.cast (X (q*0))*P.coeff 0)
      rw [I.one,zero_add,p0,mul_one,Nat.mul_zero];exact I.one.symm
    | succ n ih =>
      obtain ⟨s,sc,ss⟩ := ih (by omega)
      obtain ⟨z,zc,zz⟩ := small (n+1) (by omega) hn
      exact ⟨s+z,by change s.coeff 0+z.coeff 0=1;rw [sc,zc,add_zero],by rw [I.add,ss,zz];rfl⟩
  exact ind m (Nat.le_refl _)

/-- Noncancellation at the first Frobenius node for the original monic
polynomial. No infinity valuation or degree-function hypotheses occur. -/
theorem reversal_at_node_ne {q B m : Nat} (hq : 1<q) (mb : m<B) (t : Nat) (P : Series (Coefficient one dom))
    (p0 : P.coeff 0=1) (cong : ∀ j,j<B →
      (spread q P).coeff j=(powK (1-Lift (theta one dom)*X 1) t*P).coeff j) :
    degreeSum (fun i => P.coeff i*powK (theta one dom) (q*(m-i))) (m+1)≠0 := by
  let I := incl one dom
  let θ := theta one dom
  let xq := I.cast (X (q*m))
  let a i := P.coeff i*powK θ (q*(m-i))
  let b i := I.cast (X (q*i))*P.coeff i
  have shift (i : Nat) (le : i≤m) : xq*a i=b i := by
    have bound := Nat.mul_le_mul_left q (by omega : m-i≤m)
    change xq*(P.coeff i*powK θ (q*(m-i)))=I.cast (X (q*i))*P.coeff i
    rw [mul_comm (P.coeff i),←mul_assoc,shifted_theta one dom bound,
      show q*m-q*(m-i)=q*i by rw [Nat.mul_sub];have := Nat.mul_le_mul_left q le;omega]
  have hom (n : Nat) (hn : n≤m+1) : xq*degreeSum a n=degreeSum b n := by
    induction n with
    | zero => exact mul_zero _
    | succ n ih => rw [degreeSum,degreeSum,mul_add,ih (by omega),shift _ (by omega)]
  obtain ⟨s,sc,ss⟩ := reversed_value_is_unit one dom hq mb t P p0 cong
  intro hz
  have eq : I.cast s=I.cast 0 := by
    change I.cast s=degreeSum b (m+1) at ss
    change degreeSum a (m+1)=0 at hz
    rw [ss,←hom _ (by omega),hz,mul_zero,I.zero]
  exact one (sc.symm.trans (congrArg (fun z : Series K => z.coeff 0) (embed_injective one dom eq)))

end MZV.CarlitzCanonical
