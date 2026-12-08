import ThakurOriginSingleton
import ThakurBinaryChartGreedy

namespace MZV.ThakurGauss.BinaryFactors
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
local notation "θ" => theta one hd
private local instance {T : Type u} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type u} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

noncomputable def xpower (n : Nat) : R := (incl one hd).cast (X n)

theorem x_add (i j : Nat) : xpower one hd (i+j)=xpower one hd i*xpower one hd j := by
  unfold xpower;rw [←Xadd,(incl one hd).mul]

theorem x_pow (i j : Nat) : xpower one hd (i*j)=powK (xpower one hd i) j := by
  unfold xpower;rw [←Xpow,(incl one hd).pow]

theorem x_red (i : Nat) : Reduction one hd (Lift (xpower one hd i)) (if i=0 then 1 else 0) := by
  by_cases eq:i=0
  · subst i;change Reduction one hd (Lift ((incl one hd).cast 1)) (if 0=0 then 1 else 0)
    rw [(incl one hd).one,if_pos rfl,show Lift (1:R)=1 from constants.one]
    exact Reduction.oneR one hd
  · rw [if_neg eq];apply Reduction.of_lower one hd
    refine Or.inr ⟨(i: Int),?_,by omega⟩
    exact ⟨X i,1,seriesOne one,i,0,(mono_initial one i).ord,one_order one,rfl,by omega⟩

theorem node_unit {q : Nat} (hq : 1<q) (i : Nat) :
    Reduction one hd (Lift ((nodes one hd hq).inv i*powK θ (q^(i+1)))) 1 := by
  let b:=(nodes one hd hq).inv i
  let t:=iterate q θ (i+1)
  have u : (t-θ)*b=1 := (nodes one hd hq).unit i
  have e : b*powK θ (q^(i+1))=1+θ*b := by rw [←iterate_power,←u,sub_mul,sub_plus,mul_comm]
  change Reduction one hd (Lift (b*powK θ (q^(i+1)))) _
  rw [e,Lift,constants.add,constants.one]
  have ord:=fracOrder_mul one hd (theta_order one hd) (invnode_order one hd hq i)
  have micro:=Reduction.of_lower one hd (Or.inr ⟨_,ord,by
    have : q≤q^(i+1) := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤i+1 by omega)
    omega⟩)
  have res:=(Reduction.oneR one hd).add one hd micro;rw [add_zero] at res;exact res

theorem scale_shift (A B : Nat) :
    xpower one hd (B-A)*powK θ B=powK θ A*xpower one hd (A+(B-A)-B) := by
  by_cases ab : A≤B
  · rw [show A+(B-A)-B=0 by omega,show xpower one hd 0=1 from (incl one hd).one,mul_one]
    have e:=shifted_theta one hd (a:=B-A) (e:=B-A) (Nat.le_refl _)
    change xpower one hd (B-A)*powK θ (B-A)=xpower one hd ((B-A)-(B-A)) at e
    rw [Nat.sub_self,show xpower one hd 0=1 from (incl one hd).one] at e
    calc _=xpower one hd (B-A)*(powK θ (B-A)*powK θ A) := by rw [←pow_add,show B-A+A=B by omega]
         _=powK θ A := by rw [←mul_assoc,e,one_mul]
  · have le:B≤A:=by omega
    rw [Nat.sub_eq_zero_of_le le,Nat.add_zero,show xpower one hd 0=1 from (incl one hd).one,one_mul]
    have un:=theta_exponents one hd (A-B)
    change powK θ (A-B)*xpower one hd (A-B)=1 at un
    calc
      _=powK θ B*(powK θ (A-B)*xpower one hd (A-B)) := by rw [un,mul_one]
      _=_ := by rw [←mul_assoc,←pow_add,show B+(A-B)=A by omega]

def leadFactor {T : Type v} [CutoffRing T] (A B q : Nat) : Series T :=
  (if B≤A then 1 else 0)-(if A≤B then X q else 0)

theorem normalized_factor {q : Nat} (hq : 1<q) (d i : Nat) :
    let b:=(nodes one hd hq).inv i
    let A:=q^(i+1);let B:=q^(d+1)
    Reduction one hd (Lift (xpower one hd (B-A))*
      (Lift b*(iterate q (Lift θ) (i+1)-powK (scaledNode one hd q d) q))) (leadFactor A B q) := by
  let b:=(nodes one hd hq).inv i
  let A:=q^(i+1);let B:=q^(d+1)
  let α:=xpower one hd (B-A)
  let β:=xpower one hd (A+(B-A)-B)
  let u:=b*powK θ A
  have n : scaledNode one hd q d=Lift (iterate q θ d)*X 1 := by
    apply Series.ext;funext n;rw [lift_coeff]
    change (if n=1 then iterate q θ d else 0)=iterate q θ d*(if n=1 then 1 else 0)
    split <;> first | exact (mul_one _).symm | exact (mul_zero _).symm
  have shift : α*powK θ B=powK θ A*β:=scale_shift one hd A B
  have norm : Lift α*(Lift b*(iterate q (Lift θ) (i+1)-powK (scaledNode one hd q d) q))=
      Lift u*(Lift α-Lift β*X q) := by
    rw [←map_iter constants,n,pow_mul,←constants.pow,Xpow,Nat.one_mul,iterate_power,
      iterate_power,pow_iters,←Nat.pow_succ,mul_sub,mul_sub,mul_sub,←mul_assoc (Lift b)]
    change Lift α*(Lift b*Lift (powK θ A))-Lift α*((Lift b*Lift (powK θ B))*X q)=
      Lift u*Lift α-Lift u*(Lift β*X q)
    congr 1
    · simp only [Lift,←constants.mul];congr 1;dsimp [u];ac_rfl
    · simp only [←mul_assoc,Lift,←constants.mul]
      congr 2
      calc _=b*(α*powK θ B) := by ac_rfl
           _=_ := by rw [shift];dsimp [u];ac_rfl
  change Reduction one hd _ (leadFactor A B q)
  rw [norm]
  have high := (x_red one hd (A+(B-A)-B)).mul one hd (Reduction.scaleX one hd q)
  have both := (node_unit one hd hq i).mul one hd ((x_red one hd (B-A)).sub one hd high)
  rw [one_mul] at both
  change Reduction one hd (Lift u*(Lift α-Lift β*X q)) _ at both
  apply (show ((if B-A=0 then 1 else 0)-(if A+(B-A)-B=0 then (1:Series R) else 0)*X q)=leadFactor A B q by
    by_cases le:A≤B <;> by_cases rev:B≤A <;>
      simp [leadFactor,show (A+(B-A)-B=0)↔A≤B by omega,Nat.sub_eq_zero_iff_le,le,rev,one_mul,zero_mul]) ▸ both

def leadG {T : Type v} [CutoffRing T] (q d : Nat) : Nat→Series T
  | 0=>1
  | i+1=>leadFactor (q^(i+1)) (q^(d+1)) q*powK (leadG q d i) q

theorem g_chart {q : Nat} (hq : 1<q) (d i : Nat) :
    Reduction one hd (Lift (xpower one hd (chartCost q d i))*chartCoefficient one hd hq d i) (leadG q d i) := by
  induction i with
  | zero=>
    change Reduction one hd (Lift ((incl one hd).cast 1)*(1*1)) 1
    rw [(incl one hd).one,show Lift (1:R)=1 from constants.one,mul_one,mul_one]
    exact Reduction.oneR one hd
  | succ i ih=>
    have h:=(normalized_factor one hd hq d i).mul one hd (ih.pow one hd q)
    change Reduction one hd _ (leadG q d (i+1)) at h
    rw [chart_g_step,chartCost,x_add,Lift,constants.mul,Nat.mul_comm q (chartCost q d i),x_pow,constants.pow]
    rw [pow_mul] at h
    dsimp only [Lift] at h
    have rearrange (a b c t v : Series R) : a*b*(c*t*v)=(b*(c*t))*(a*v) := by ac_rfl
    rw [rearrange];exact h

/-- The full initial coefficient on every binary chart. Below rank d it is
a monomial; above it the residual factor is the actual origin-chart g. -/
theorem binary_lead {T : Type v} [CutoffRing T] (fr : Frobenius (Series T) 2)
    (char : (1:Series T)+1=0) (d : Nat) :
    (∀i,i≤d→leadG (T:=T) 2 d i=X (ellDegree 2 i)) ∧
    ∀j,leadG (T:=T) 2 d (d+j)=X (2^j*ellDegree 2 d)*residueG 2 j := by
  have neg (F : Series T) : -F=F := by
    have e:=congrArg (·*F) char
    change (1+1)*F=(0:Series T)*F at e
    rw [add_mul,one_mul,zero_mul] at e
    exact (neg_unique e).symm
  have below (i : Nat) (cap : i≤d) : leadG (T:=T) 2 d i=X (ellDegree 2 i) := by
    induction i with
    | zero=>rfl
    | succ i ih=>
      have h:=Nat.pow_lt_pow_of_lt (by decide : 1<2) (show i+1<d+1 by omega)
      rw [leadG,leadFactor,if_neg (Nat.not_le_of_lt h),if_pos (Nat.le_of_lt h),sub_eq_add_neg,
        zero_add,neg,ih (by omega),Xpow,Xadd,ellDegree]
      have e (k : Nat) : 2+ellDegree 2 k*2=2^(k+1)+ellDegree 2 k := by
        induction k with
        | zero=>decide
        | succ k ih=>rw [ellDegree];rw [Nat.pow_succ 2 (k+1)];omega
      rw [e]
  refine ⟨below,?_⟩
  intro j;induction j with
  | zero=>simp only [Nat.add_zero,Nat.pow_zero,Nat.one_mul,residueG,mul_one];exact below d (Nat.le_refl _)
  | succ j ih=>
    rw [show d+(j+1)=d+j+1 by omega,leadG,ih,pow_mul,Xpow]
    have e : 2^j*ellDegree 2 d*2=2^(j+1)*ellDegree 2 d := by rw [Nat.pow_succ];ac_rfl
    rw [e]
    by_cases z:j=0
    · subst j
      rw [Nat.add_zero,leadFactor,if_pos (Nat.le_refl _),if_pos (Nat.le_refl _),
        residueG,pow_one_base,mul_one,residueG,Nat.pow_one]
      change (1-X 2)*_= _*powK (1-X 1:Series T) 2
      rw [pow_sub fr,pow_one_base,Xpow,Nat.one_mul,mul_comm]
    · have hi:=Nat.pow_lt_pow_of_lt (by decide : 1<2) (show d+1<d+j+1 by omega)
      rw [leadFactor,if_pos (Nat.le_of_lt hi),if_neg (Nat.not_le_of_lt hi),
        sub_eq_add_neg,neg_zero,add_zero,one_mul]
      cases j with
      | zero=>contradiction
      | succ j=>rw [residueG,residueG,pow_iters,Nat.pow_succ 2 (j+1)]

end MZV.ThakurGauss.BinaryFactors
