import ThakurCriticalMonomial
import CarlitzCanonicalPeriodComparison
/-! The actual residue of the normalized ordinary interpolator at y=θX. -/
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

/-- Integral representatives with the same reduction modulo the local parameter x. -/
structure Reduction (F G : Series R) : Prop where
  same : AgreeAt one hd F G 0
  integral : ChartBound one hd G 0

namespace Reduction
variable {F G P Q : Series (Coefficient one hd)}
theorem from_eq {Z : Series R} (bd : ChartBound one hd Z 0) : Reduction one hd Z Z := by
  refine ⟨?_,bd⟩
  unfold AgreeAt;rw [sub_eq_add_neg,add_neg];exact fun _=>Or.inl rfl
theorem oneR : Reduction one hd (1:Series R) 1 := from_eq one hd (chart_monomial one hd (fracOrder_one one hd) 0)
theorem zero : Reduction one hd (0:Series R) 0 := from_eq one hd (fun _=>Or.inl rfl)
theorem scaleX (k : Nat) : Reduction one hd (X k:Series R) (X k) := from_eq one hd (chart_monomial one hd (fracOrder_one one hd) _)
theorem actual (a : Reduction one hd F G) : ChartBound one hd F 0 := agree_bound one hd a.same a.integral
private theorem negadd {T : Type v} [CutoffRing T] (a b : T) : -(a+b)= -a + -b := by
  letI : Std.Associative (fun a b : T=>a+b) := ⟨add_assoc⟩
  letI : Std.Commutative (fun a b : T=>a+b) := ⟨add_comm⟩
  symm;apply neg_unique;calc
    _ = (-a+a)+(-b+b) := by ac_rfl
    _ = _ := by rw [left_neg,left_neg,add_zero]
theorem add (a : Reduction one hd F G) (b : Reduction one hd P Q) : Reduction one hd (F+P) (G+Q) := by
  refine ⟨?_,chart_add one hd a.integral b.integral⟩
  have eq : (F+P)-(G+Q)=(F-G)+(P-Q) := by
    simp only [sub_eq_add_neg,negadd]
    letI : Std.Associative (fun a b : Series R=>a+b) := ⟨add_assoc⟩
    letI : Std.Commutative (fun a b : Series R=>a+b) := ⟨add_comm⟩
    ac_rfl
  rw [AgreeAt,eq];exact chart_add one hd a.same b.same
theorem neg (a : Reduction one hd F G) : Reduction one hd (-F) (-G) := by
  refine ⟨?_,chart_neg one hd a.integral⟩
  have eq : -F- -G= -(F-G) := by simp only [sub_eq_add_neg,negadd,negneg]
  change ChartBound one hd (-F- -G) 1
  rw [eq];exact chart_neg one hd a.same
theorem sub (a : Reduction one hd F G) (b : Reduction one hd P Q) : Reduction one hd (F-P) (G-Q) := by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact a.add one hd (b.neg one hd)
theorem mul (a : Reduction one hd F G) (b : Reduction one hd P Q) : Reduction one hd (F*P) (G*Q) := by
  refine ⟨?_,chart_mul one hd a.integral b.integral⟩
  change ChartBound one hd (F*P-G*Q) 1
  have eq : F*P-G*Q=(F-G)*P+G*(P-Q) := by rw [sub_mul,mul_sub,sub_chain]
  rw [eq]
  exact chart_add one hd (chart_mul one hd a.same (b.actual one hd)) (chart_mul one hd a.integral b.same)
theorem pow (a : Reduction one hd F G) (k : Nat) : Reduction one hd (powK F k) (powK G k) := by
  induction k with
  | zero=>exact oneR one hd
  | succ k ih=>exact a.mul one hd ih
theorem sum (S T : Nat→Series R) (k : Nat) (each : ∀i,i<k → Reduction one hd (S i) (T i)) :
    Reduction one hd (degreeSum S k) (degreeSum T k) := by
  induction k with
  | zero=>exact zero one hd
  | succ k ih=>exact (ih (fun i h=>each i (by omega))).add one hd (each k (by omega))

theorem of_lower {z : R} (small : Lower one hd z 1) : Reduction one hd (Lift z) 0 := by
  have bd : ChartBound one hd (Lift z) 1 := by
    intro i;change Lower one hd (if i=0 then z else 0) 1;split
    · exact small
    · exact Or.inl rfl
  refine ⟨?_,fun i=>Or.inl rfl⟩;rw [AgreeAt,sub_eq_add_neg,neg_zero,add_zero];exact bd
end Reduction

private theorem origin_factor (q : Nat) (hq : 1<q) (i : Nat) :
    let θ:=theta one hd;let N:=nodes one hd hq;let b:=N.inv i;
    Reduction one hd (Lift b*(iterate q (Lift θ) (i+1)-powK (scaledNode one hd q 0) q))
      (if i=0 then 1-X q else (1:Series R)) := by
  let θ:=theta one hd
  let N:=nodes one hd hq
  let b:=N.inv i
  let t:=iterate q θ (i+1)
  have u : (t-θ)*b=1 := N.unit i
  have e : b*t=1+θ*b := by rw [←u,sub_mul,sub_plus,mul_comm]
  have sub1 : Reduction one hd (Lift (b*t)) (1:Series R) := by
    rw [e,Lift,constants.add,constants.one]
    have ord:=fracOrder_mul one hd (theta_order one hd) (invnode_order one hd hq i)
    have lo:=(Reduction.of_lower one hd (Or.inr ⟨_,ord,by
      have : q≤q^(i+1):=by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤i+1 by omega)
      omega⟩))
    have prod:=(Reduction.oneR one hd).add one hd lo
    rw [add_zero] at prod;exact prod
  have at0 : scaledNode one hd q 0=Lift θ*X 1 := by
    apply Series.ext;funext n;rw [lift_coeff];change (if n=1 then θ else 0)=θ*(if n=1 then 1 else 0)
    split <;> first | exact (mul_one _).symm | exact (mul_zero _).symm
  change Reduction one hd (Lift b*(iterate q (Lift θ) (i+1)-powK (scaledNode one hd q 0) q)) _
  rw [←map_iter constants,at0,pow_mul,←constants.pow,Xpow,Nat.one_mul,mul_sub,←mul_assoc,←constants.mul,←constants.mul]
  by_cases eq : i=0
  · subst i;rw [if_pos rfl]
    have both : Reduction one hd (Lift (b*powK θ q)*(X q)) (1*X q) :=
      sub1.mul one hd (Reduction.scaleX one hd q)
    rw [one_mul] at both;exact sub1.sub one hd both
  · rw [if_neg eq]
    have ord:=fracOrder_mul one hd (invnode_order one hd hq i) (theta_power_order one hd q)
    have big : q<q^(i+1) := by
      simpa only [Nat.pow_one] using Nat.pow_lt_pow_of_lt hq (show 1<i+1 by omega)
    have micro:=Reduction.of_lower one hd (Or.inr ⟨_,ord,by omega⟩)
    have zero:=micro.mul one hd (Reduction.scaleX one hd q)
    rw [zero_mul] at zero
    have v:=sub1.sub one hd zero;rw [sub_eq_add_neg (1:Series R),neg_zero,add_zero] at v
    exact v


def residueG {T : Type v} [CutoffRing T] (q : Nat) : Nat→Series T
  | 0=>1
  | i+1=>powK (nodeFactor 1 (1:T)) (q^(i+1))

theorem origin_g_reduction (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (i : Nat) :
    Reduction one hd (chartCoefficient one hd hq 0 i) (residueG A.elems.length i) := by
  let q:=A.elems.length
  let N:=nodes one hd hq
  let Y:=nodeFactor 1 (1:R)
  have Yq : powK Y q=1-X q := by
    change powK (1-X 1:Series R) q=_
    rw [pow_sub (ambient_frobenius one hd A hp size hq).2,pow_one_base,Xpow,Nat.one_mul]
  induction i with
  | zero=>change Reduction one hd (1*1:Series R) 1;rw [one_mul];exact Reduction.oneR one hd
  | succ i ih=>
    rw [chart_g_step]
    have mult:=(origin_factor one hd q hq i).mul one hd (ih.pow one hd q)
    apply (show (if i=0 then 1-X q else (1:Series R))*powK (residueG q i) q=residueG q (i+1) by
      cases i with
      | zero=>change (if (0:Nat)=0 then 1-X q else 1)*powK 1 q=powK Y (q^1)
              rw [if_pos rfl,pow_one_base,mul_one,Nat.pow_one,Yq]
      | succ i=>rw [if_neg (Nat.succ_ne_zero _),one_mul];change powK (powK Y (q^(i+1))) q=powK Y (q^(i+1+1))
                rw [pow_iters,Nat.pow_succ q (i+1)]) ▸ mult

theorem origin_g (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (i : Nat) :
    AgreeAt one hd (chartCoefficient one hd hq 0 (i+1))
      (powK (nodeFactor 1 (1:R)) (A.elems.length^(i+1))) 0 :=
  (origin_g_reduction one hd A hp size hq (i+1)).same

/-- The specialization after reduction of the ordinary normalized polynomial P_(k+1). -/
def residueHead {T : Type v} [CutoffRing T] (q : Nat) (k : Nat) : Series T :=
  if k=0 then 1 else degreeSum (fun i=>if h : 0<q^i ∧ q^i≤k then
    residueG q i*residueHead q (k-q^i) else 0) (k+1)
termination_by k
decreasing_by omega

theorem origin_head (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k : Nat) :
    Reduction one hd (chart one hd hq 0 k) (residueHead A.elems.length k) := by
  let q:=A.elems.length
  induction k using Nat.strongRecOn with
  | ind k ih=>
    rw [chart,interpolator,residueHead]
    split
    · exact Reduction.oneR one hd
    · apply Reduction.sum;intro i hi
      by_cases a : 0<A.elems.length^i ∧ A.elems.length^i≤k
      · simp only [dif_pos a]
        exact (origin_g_reduction one hd A hp size hq i).mul one hd (ih _ (by omega))
      · simp only [dif_neg a];exact Reduction.zero one hd

end MZV.ThakurGauss
