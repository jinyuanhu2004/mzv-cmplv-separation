import ThakurProjectiveQuadrature
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

theorem projective_map_sum {S:Type w} [CutoffRing S] (V:ScalarMap R S) (g:Nat→R) (d:Nat) :
    V.cast (degreeSum g d)=degreeSum (fun i=>V.cast (g i)) d := by
  induction d with
  | zero=>exact V.zero
  | succ d ih=>simp only [degreeSum,V.add,ih]

def projectiveRatio {q:Nat} (N:Nodes R q) (z:R) (d:Nat) : Poly R :=
  degreeSum (fun i=>Polynomial.consts.cast (product q N.t z i)*
    degreeSum (fun j=>Polynomial.consts.cast (coeff N i j)*powK Polynomial.Z (q^j-1)) (i+1)) d

theorem projectiveRatio_eval {q:Nat} (N:Nodes R q) (z y:R) (d:Nat) :
    (Polynomial.evaluate y).cast (projectiveRatio N z d)=
    degreeSum (fun i=>product q N.t z i*reciprocal N i y) d := by
  simp only [projectiveRatio,projective_map_sum,ScalarMap.mul,ScalarMap.pow,Polynomial.eval_const,Polynomial.eval_Z,reciprocal]

private theorem bound_sum (f:Nat→Poly R) (n m:Nat) (h:∀ i,i<n→Bounded (f i).val m) :
    Bounded (degreeSum f n).val m := by
  induction n with
  | zero=>intro j _;rfl
  | succ n ih=>exact Analytic.bounded_add (ih (fun i hi=>h i (by omega))) (h n (by omega))

private theorem bound_scalar (c:R) (P:Poly R) {m:Nat} (bd:Bounded P.val m) :
    Bounded (Polynomial.consts.cast c*P).val m:=by
  intro j hj
  change (Lift c*P.val).coeff j=0
  rw [lift_coeff,bd _ hj,mul_zero]

theorem projectiveRatio_bound {q:Nat} (hq:1<q) (N:Nodes R q) (z:R) (d:Nat) :
    Bounded (projectiveRatio N z (d+1)).val (q^d-1) := by
  apply bound_sum;intro i hi;apply bound_scalar;apply bound_sum;intro j hj;apply bound_scalar
  intro a ha
  have lower:=Nat.pow_le_pow_right (show 0<q by omega) (show j≤d by omega)
  change (Polynomial.incl.cast (powK (Polynomial.Z : Poly R) (q^j-1))).coeff a=0
  rw [Polynomial.incl.pow];change (powK (X 1 : Series R) (q^j-1)).coeff a=0
  rw [CarlitzSubspace.Xpow,Nat.one_mul]
  exact Analytic.bounded_X _ _ (by omega)

theorem projectiveRatio_invariant (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (hq:1<A.elems.length) (N:Nodes R A.elems.length) (B:ScalarMap K R) (z:R) (d:Nat) (s:K) (nz:s≠0) (y:R) :
    (Polynomial.evaluate (B.cast s*y)).cast (projectiveRatio N z d)=(Polynomial.evaluate y).cast (projectiveRatio N z d) := by
  rw [projectiveRatio_eval,projectiveRatio_eval]
  apply same_sum;intro i _;congr 1;unfold reciprocal;apply same_sum;intro j _;congr 1
  let q:=A.elems.length
  have e:q^j-1=(q-1)*geometricDigits q j:=by have h:=geometricDigits_mul q j hq;omega
  rw [pow_mul,show powK (B.cast s) (q^j-1)=1 from by
    rw [e,←pow_iters,←B.pow,fermat A one hd nz,B.one,pow_one_base],one_mul]

private theorem mul_cancel_unit {a b x v:R} (inv:x*v=1) (eq:x*a=x*b) : a=b:=by
  calc a=(x*v)*a:=by rw [inv,one_mul]
       _=v*(x*a):=by ac_rfl
       _=v*(x*b):=by rw [eq]
       _=(x*v)*b:=by ac_rfl
       _=b:=by rw [inv,one_mul]

theorem projectiveRatio_monic (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (F:Frobenius R A.elems.length) (N:Nodes R A.elems.length) (B:ScalarMap K R) (z:R) (l:List K) (d:Nat) (lt:l.length<d) :
    monic N B l.length l*(Polynomial.evaluate (monic N B l.length l)).cast (projectiveRatio N z d)=
      powK z l.length+coeffPoly B z l := by
  let m:=monic N B l.length l
  have top:∀ i,l.length<i→C N i m=0:=by
    intro i hi
    induction i with
    | zero=>omega
    | succ i ih=>
      apply mul_cancel_unit (N.unit i);rw [mul_zero,C_step F N]
      by_cases eq:i=l.length
      · subst i;rw [show C N l.length m=1 from monic_one A one hd F N B _ rfl,pow_one_base,sub_eq_add_neg,add_neg]
      · rw [ih (by omega),pow_zero_base (by have:=F.size;omega),sub_eq_add_neg,neg_zero,add_zero]
  let t:=fun i=>product A.elems.length N.t z i*C N i m
  have pad (k:Nat) (h:l.length<k) : degreeSum t k=degreeSum t (l.length+1):=by
    induction k with
    | zero=>omega
    | succ k ih=>
      by_cases ek:k=l.length
      · subst k;rfl
      · rw [degreeSum,ih (by omega),show t k=0 from by dsimp only [t];rw [top k (by omega),mul_zero],add_zero]
  rw [projectiveRatio_eval,←degree_scale]
  change degreeSum (fun i=>m*(product _ _ _ i*reciprocal N i m)) d=_
  calc
    _ = degreeSum t d:=by apply same_sum;intro i _;dsimp only [t];rw [←times_reciprocal F N];ac_rfl
    _ = _ := (pad d lt).trans (monic_newton A one hd F N B z l)

end MZV.ThakurGauss
