import ThakurBinaryChartFactors
import ThakurOriginCoordinates
import ThakurUnequalDepth
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open BinaryFactors
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R :=ambientRing one hd
private local instance {T : Type u} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type u} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

private theorem reflect_sub {T : Type v} [CutoffRing T] (a b : T) : -(a-b)=b-a := by
  symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

/-- At y=θX the normalized Carlitz special head has the single residual
monomial X^(q+q²+⋯+q^k). -/
theorem origin_special {q : Nat} (hq : 1<q) (k : Nat) :
    let N:=nodes one hd hq
    Reduction one hd (specialPolynomial (mapNodes constants N) k (Lift θ*X 1))
      (X (ellDegree q k)) := by
  let N:=nodes one hd hq
  let y:=Lift θ*X 1
  let M:=mapNodes constants N
  change Reduction one hd (specialPolynomial M k y) _
  induction k with
  | zero=>
    change Reduction one hd (1*1) 1;rw [mul_one];exact Reduction.oneR one hd
  | succ k ih=>
    let W:=q^(k+1)
    let b:=N.inv k
    have hi : Reduction one hd (Lift (b*θ)) 0 := by
      have ord:=fracOrder_mul one hd (invnode_order one hd hq k) (theta_order one hd)
      have le : q≤q^(k+1):=by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega:0<q) (show 1≤k+1 by omega)
      exact Reduction.of_lower one hd (Or.inr ⟨_,ord,by omega⟩)
    have lo:=(node_unit one hd hq k).mul one hd (Reduction.scaleX one hd W)
    rw [one_mul] at lo
    have basis:=lo.sub one hd hi
    rw [show X (K:=R) W-0=X W by rw [sub_eq_add_neg,neg_zero,add_zero]] at basis
    have eq : iterate q (powK y q) k=Lift (powK θ W)*X W := by
      rw [iterate_power,pow_iters,←Nat.pow_succ',show k.succ=k+1 by omega]
      dsimp only [y,W];rw [pow_mul,←constants.pow,Xpow,Nat.one_mul]
    have fact : (M.t-iterate q (powK y q) k)*(-M.inv k)=Lift (b*powK θ W)*X W-Lift (b*θ) := by
      change (Lift θ-iterate q (powK y q) k)*(-(Lift b))=_
      rw [eq,mul_neg,sub_mul,reflect_sub,show Lift (b*powK θ W)=Lift b*Lift (powK θ W) from constants.mul ..,show Lift (b*θ)=Lift b*Lift θ from constants.mul ..]
      congr 1 <;> ac_rfl
    have prod :=basis.mul one hd ih
    change Reduction one hd
      (((M.t-iterate q (powK y q) k)*product q (powK y q) M.t k)*(-(M.inv k)*invL M k)) _
    rw [show ((M.t-iterate q (powK y q) k)*product q (powK y q) M.t k)*(-(M.inv k)*invL M k)=
      ((M.t-iterate q (powK y q) k)*(-M.inv k))*specialPolynomial M k y by
        unfold specialPolynomial;ac_rfl,fact]
    rw [Xadd] at prod;exact prod

/-- The window factors with smaller scale all reduce to one. At the last
scale their normalized difference is exactly 1-Z^V. -/
private theorem window_factor {B V : Nat} (le : B≤V) (Z : Series R) (zr : Reduction one hd Z Z) :
    Reduction one hd (Lift (xpower one hd V)*(Lift (powK θ V)-powK (Lift θ*Z) B))
      (if B=V then 1-powK Z B else 1) := by
  have xx:=shifted_theta one hd le
  have uu:=theta_exponents one hd V
  change xpower one hd V*powK θ B=xpower one hd (V-B) at xx
  change powK θ V*xpower one hd V=1 at uu
  rw [mul_comm] at uu
  rw [mul_sub,pow_mul,←mul_assoc,←constants.mul,←constants.pow,←constants.mul,uu,xx,constants.one]
  have b:=x_red one hd (V-B)
  by_cases eq : B=V
  · subst B;rw [Nat.sub_self,if_pos rfl] at b
    rw [if_pos rfl,Nat.sub_self]
    have l:=b.mul one hd (zr.pow one hd V);rw [one_mul] at l
    exact (Reduction.oneR one hd).sub one hd l
  · have bb:=b.mul one hd (zr.pow one hd B)
    rw [if_neg (by omega),zero_mul] at bb
    rw [if_neg eq]
    have c:=(Reduction.oneR one hd).sub one hd bb
    rw [show (1:Series R)-0=1 by rw [sub_eq_add_neg,neg_zero,add_zero]] at c;exact c

private theorem balance {T : Type v} [CutoffRing T] (a b c d : T) : (a*b)*(c*d)=(b*c)*(a*d) := by
  letI : Std.Associative (fun a b : T=>a*b):=⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : T=>a*b):=⟨mul_comm⟩
  ac_rfl

private theorem window_lower {q B V : Nat} (r : Nat)
    (bound : ∀i,i<r→B*q^i<V) (Z : Series R) (zr : Reduction one hd Z Z) :
    Reduction one hd (powK (Lift (xpower one hd V)) r*window q B (Lift (powK θ V)) (Lift θ*Z) r) 1 := by
  induction r with
  | zero=>change Reduction one hd (1*1) 1;rw [mul_one];exact Reduction.oneR one hd
  | succ r ih=>
    have lo:=bound r (by omega)
    have ef:=window_factor one hd (Nat.le_of_lt lo) Z zr
    rw [if_neg (Nat.ne_of_lt lo)] at ef
    have c:= (ih (fun i hi=>bound i (by omega))).mul one hd ef
    rw [one_mul] at c
    rw [powK,window_last,balance];exact c

theorem full_window {q B : Nat} (hq : 1<q) (pb : 0<B) (r : Nat) :
    let V:=B*q^r
    Reduction one hd (powK (Lift (xpower one hd V)) (r+1)*
      window q B (Lift (powK θ V)) (Lift θ*X 1) (r+1)) (1-X V) := by
  let V:=B*q^r
  have base:=window_lower one hd (q:=q) r
    (fun i hi=>Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_of_lt hq hi) pb)
    _ (Reduction.scaleX one hd 1)
  have last:=window_factor one hd (Nat.le_refl V) _ (Reduction.scaleX one hd 1)
  rw [if_pos rfl,Xpow,Nat.one_mul] at last
  have whole:=base.mul one hd last
  rw [one_mul] at whole
  change Reduction one hd (powK (Lift (xpower one hd V)) (r+1)*window q B (Lift (powK θ V)) (Lift θ*X 1) (r+1)) _
  rw [powK,window_last,balance];exact whole

private theorem inverse_origin_one {u z : R} (h : Reduction one hd (Lift u) 1) (inv : u*z=1) :
    Reduction one hd (Lift z) 1 := by
  have e:=h.same 0
  change Lower one hd (u-1) 1 at e
  have ou:=exact_add one hd (fracOrder_one one hd) e
  rw [add_comm,sub_plus] at ou
  have nz : z≠0 := by intro eq;rw [eq,mul_zero] at inv;exact fracOrder_nonzero one hd (fracOrder_one one hd) inv.symm
  obtain ⟨n,ord⟩:=fracOrder_exists one hd nz
  have ov:=fracOrder_mul one hd ou ord
  rw [inv] at ov
  have zord : n=0:=by have rel:=order_unique ov (fracOrder_one one hd);omega
  subst n
  have small:= (e.mul one hd (show Lower one hd z 0 from Or.inr ⟨0,ord,by decide⟩)).neg one hd
  rw [sub_mul,inv,one_mul,reflect_sub] at small
  have m:=Reduction.of_lower one hd (z:=z-1) small
  have eq:=m.add one hd (Reduction.oneR one hd)
  rw [zero_add,show Lift (z-1)+1=Lift z by
    rw [←show Lift (1:R)=1 from constants.one,←constants.add,sub_plus]] at eq
  exact eq

theorem window_fixed {T : Type v} [CutoffRing T] (q B : Nat) (t u : T) (r : Nat) :
    window q B t u r=powK (-1:T) r*fixedProduct q B t u r := by
  letI : Std.Associative (fun a b : T=>a*b):=⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : T=>a*b):=⟨mul_comm⟩
  induction r generalizing B with
  | zero=>exact (mul_one _).symm
  | succ r ih=>
    rw [window,fixedProduct,powK,ih]
    rw [show t-powK u B=(-1)*(powK u B-t) by rw [neg_mul,one_mul,reflect_sub]];ac_rfl

private theorem sign_square {T : Type v} [CutoffRing T] (n : Nat) :
    powK (-1:T) n*powK (-1:T) n=1 := by
  rw [←pow_mul,neg_mul,mul_neg,negneg,mul_one,pow_one_base]

theorem normalized_scalar {q B g : Nat} (hq : 1<q) (gb : g<B) (r : Nat) (c : R)
    (inv : let T:=powK θ (B*q^r);((powK θ g-T)*fixedProduct q B T θ r)*c=1) :
    let T:=powK θ (B*q^r)
    Reduction one hd (Lift (c*powK T (r+1))) (Lift (powK (-1:R) (r+1))) := by
  let V:=B*q^r
  let T:=powK θ V
  let x:=xpower one hd V
  let W:=window q B T θ r
  let D:=(T-powK θ g)*W
  let u:=powK x (r+1)*D
  let eps:=powK (-1:R) (r+1)
  have bv : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have gv : g<V:=by omega
  have head:=window_factor one hd (Nat.le_of_lt gv) (1:Series R) (Reduction.oneR one hd)
  rw [if_neg (Nat.ne_of_lt gv),mul_one,←constants.pow,←map_sub,←constants.mul] at head
  have tail:=window_lower one hd (q:=q) r
    (fun i hi=>Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_of_lt hq hi) (by omega:0<B))
    _ (Reduction.oneR one hd)
  rw [mul_one,show Lift (powK θ (B*q^r))=constants.cast T by rfl,←map_window constants,←constants.pow,←constants.mul] at tail
  have d:=head.mul one hd tail
  rw [one_mul,←constants.mul] at d
  have uc : u=(x*(T-powK θ g))*(powK x r*W) := by dsimp only [u,D];rw [powK];ac_rfl
  have ur : Reduction one hd (Lift u) 1:=uc ▸ d
  have ss:=sign_square (T:=R) (r+1)
  have xT : x*T=1:=by rw [mul_comm];exact theta_exponents one hd V
  have signD : D=eps*((powK θ g-T)*fixedProduct q B T θ r) := by
    dsimp only [D,W,eps]
    rw [window_fixed,powK,show T-powK θ g=(-1)*(powK θ g-T) by rw [neg_mul,one_mul,reflect_sub]]
    ac_rfl
  have invu : u*(eps*(c*powK T (r+1)))=1 := by
    dsimp only [u];rw [signD]
    calc
      _=(powK x (r+1)*powK T (r+1))*((eps*eps)*(((powK θ g-T)*fixedProduct q B T θ r)*c)) := by ac_rfl
      _=1 := by rw [←pow_mul,xT,pow_one_base,ss,inv,mul_one,mul_one]
  have prior:=inverse_origin_one one hd ur invu
  have scalar : Reduction one hd (Lift eps) (Lift eps) := by
    have unit : FractionOrder hd eps 0 := by
      have neg:=fracOrder_neg one hd (fracOrder_one one hd)
      simpa only [Int.zero_mul] using fracOrder_pow one hd neg (r+1)
    exact Reduction.from_eq one hd (chart_monomial one hd unit 0)
  have res:=scalar.mul one hd prior
  rw [mul_one,←constants.mul,←mul_assoc,ss,one_mul] at res
  exact res

theorem zero_special {T : Type v} [CutoffRing T] {q : Nat} (N : Nodes T q) (y : T) (k g : Nat) :
    strictTerm N y k g 0=powK (specialPolynomial N k y) g := by
  rw [strictTerm,interpolator,if_pos rfl,one_mul]

theorem canonical_representative (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (r : Nat) (P : Poly R)
    (rep : OrdinaryGauge.Represents one hd hq (B*A.elems.length^r-g)
      (fun n=>cutoff (powerSum A) n (word A.elems.length B g r)) P) :
    let q:=A.elems.length;let V:=B*q^r;let T:=powK θ V
    ∃c,((powK θ g-T)*fixedProduct q B T θ r)*c=1 ∧ P=Polynomial.consts.cast c*
      (windowPoly q B T (r+1)*strictTermPoly (nodes one hd hq) k g 0) := by
  let q:=A.elems.length
  let V:=B*q^r
  let T:=powK θ V
  let N:=nodes one hd hq
  let W:=windowPoly q B T (r+1)
  let H:=strictTermPoly N k g 0
  obtain ⟨c,inv,ev⟩:=canonical_polynomial_cutoff one hd A hp size hq hg k bg r
  let G:=Polynomial.consts.cast c*(W*H)
  have same:=node_vanishing one hd hq (P-G) (fun n=>by
    let E:=Polynomial.evaluate (iterate q θ n)
    change E.cast (P-(Polynomial.consts.cast c*(W*H)))=0
    rw [map_sub,E.mul,E.mul,Polynomial.eval_const,rep.2.2,
      show E.cast W=window q B T (iterate q θ n) (r+1) from window_eval ..,
      show E.cast H=strictTerm N (iterate q θ n) k g 0 from strictTerm_eval ..,zero_special,ev,sub_eq_add_neg,add_neg])
  have eqP : P=G:=by rw [←sub_plus P G,same,zero_add]
  exact ⟨c,inv,eqP⟩

/-- The exact origin polynomial of any numerator representing the genuine
canonical Thakur cutoff, including the sign of its residue. -/
theorem canonical_origin (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (gb : g<B) (r : Nat) (P : Poly R)
    (rep : OrdinaryGauge.Represents one hd hq (B*A.elems.length^r-g)
      (fun n=>cutoff (powerSum A) n (word A.elems.length B g r)) P) :
    let q:=A.elems.length;let V:=B*q^r
    Reduction one hd ((dilate θ).cast P.val)
      (Lift (powK (-1:R) (r+1))*((1-X V)*X (g*ellDegree q k))) := by
  let q:=A.elems.length
  let V:=B*q^r
  let T:=powK θ V
  let N:=nodes one hd hq
  let W:=windowPoly q B T (r+1)
  let H:=strictTermPoly N k g 0
  obtain ⟨c,inv,eqP⟩:=canonical_representative one hd A hp size hq hg k bg r P rep
  let G:=Polynomial.consts.cast c*(W*H)
  change P=G at eqP
  let J:=dilate θ
  let y:=Lift θ*X 1
  let M:=mapNodes constants N
  have eqN : mapNodes J (mapNodes constants N)=M := by
    dsimp only [M];cases N with
    | mk t inv unit=>simp only [mapNodes,J,dilate_lift]
  have eval : J.cast G.val=Lift c*(window q B (Lift T) y (r+1)*powK (specialPolynomial M k y) g) := by
    change J.cast (Lift c*(W.val*H.val))=_
    rw [J.mul,J.mul,dilate_lift,show W.val=window q B (Lift T) (X 1) (r+1) from window_coeffs ..,
      show H.val=strictTerm M (X 1) k g 0 from strictTerm_coeffs ..,
      map_window,map_strictTerm,dilate_lift,dilate_x,eqN,zero_special]
  have a:=normalized_scalar one hd hq gb r c inv
  have b:=full_window one hd hq (by omega:0<B) r
  have d:=(origin_special one hd hq k).pow one hd g
  rw [Xpow,Nat.mul_comm (ellDegree _ _) g] at d
  have prod:=a.mul one hd (b.mul one hd d)
  let x:=xpower one hd V
  have xu : T*x=1:=theta_exponents one hd V
  have scale : powK (Lift T) (r+1)*powK (Lift x) (r+1)=1 := by
    rw [←pow_mul,←constants.mul,xu,constants.one,pow_one_base]
  let W':=window q B (Lift T) y (r+1)
  let H':=powK (specialPolynomial M k y) g
  change Reduction one hd (Lift (c*powK T (r+1))*(powK (Lift x) (r+1)*W'*H'))
    (Lift (powK (-1:R) (r+1))*((1-X V)*X (g*ellDegree q k))) at prod
  rw [show Lift (c*powK T (r+1))=Lift c*powK (Lift T) (r+1) by rw [←constants.pow,←constants.mul],
    show (Lift c*powK (Lift T) (r+1))*(powK (Lift x) (r+1)*W'*H')=
      (powK (Lift T) (r+1)*powK (Lift x) (r+1))*(Lift c*(W'*H')) by ac_rfl,scale,one_mul] at prod
  rw [eqP];exact eval.symm ▸ prod

end MZV.ThakurGauss
