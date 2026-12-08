import ThakurBinarySingletonPacket

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local notation "I" => incl one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

/-- At the finite place every normalized weak prefix has differences
that tend to zero at least geometrically in the cutoff rank. -/
theorem prefix_decay (A : Alphabet K) (size : A.elems.length=2) (P : Word) (pp : Positive P)
    (pre : Weak.PrefixPeriods A P) :
    ∃v:Int,∀n,Lower one dom (prefixFactor one dom A P (n+1)+prefixFactor one dom A P n) (v+(2^n:Nat)) := by
  let w:=P.sum;let D:=fun n=>revDescending one dom A n P.reverse
  let c:=weak_cutoffs one dom A prime_two (f:=1) (by simpa using size) (by omega) P pp pre
  have matchD (n : Nat) : Star one dom ((incl one dom).cast (Weak.inclusive A n P)) (D n):=
    revDescending_pair one dom A size n P.reverse (fun i hi=>pp i (List.mem_reverse.mp hi))
  obtain ⟨Q,qv⟩:=numerator_reversal one dom A size c matchD
  obtain ⟨e,dec⟩:=numerator_decay one dom A size w D Q qv
  refine ⟨e,fun n=>?_⟩
  have h:=(exact_lower one dom (xp_order one dom ((n+1)*w))).mul one dom (dec n)
  have eq:=show xp ((n+1)*w)*(D (n+1)+powK θ w*D n)=
      prefixFactor one dom A P (n+1)+prefixFactor one dom A P n from by
    rw [mul_add];change _+_=xp ((n+1)*w)*D (n+1)+xp (n*w)*D n
    congr 1;rw [Nat.succ_mul,BinaryFactors.x_add]
    have x:xp w*powK θ w=1:=(mul_comm ..).trans (theta_exponents one dom w)
    calc _= (xp w*powK θ w)*(xp (n*w)*D n) := by ac_rfl
         _=_ := by rw [x,one_mul]
  rw [eq] at h;exact h.mono one dom (by omega)

theorem double_prefix_rec (A : Alphabet K) (size : A.elems.length=2) (t s n : Nat) (tp : 0<t) :
    let v:=t+s
    prefixFactor one dom A [t,s] (n+1)=
      xp v*prefixFactor one dom A [t,s] n+normalizedDegree one dom A s (n+1)*finite one dom A t (n+2) := by
  let v:=t+s;let k:=n+1
  let Q:=fun i=>revDescending one dom A i [s,t];let B:=fun i=>revDescending one dom A i [t]
  let T:=normalizedDegree one dom A s
  have step:Q (n+1)=Q n+(powK θ ((n+1)*s)*T (n+1))*B (n+1):=rfl
  have xpB:xp (k*t)*B k=finite one dom A t (k+1):=by
    have h:=singleton_prefix one dom A size tp k
    simpa only [prefixFactor,List.sum_cons,List.sum_nil,Nat.add_zero,List.reverse_cons,List.reverse_nil,List.nil_append] using h
  change xp (k*(t+(s+0)))*Q k=xp v*(xp (n*(t+(s+0)))*Q n)+T k*finite one dom A t (k+1)
  rw [Nat.add_zero];change xp (k*v)*Q (n+1)=_
  rw [step,mul_add,←xpB]
  congr 1
  · rw [show k*v=n*v+v from Nat.succ_mul n v,BinaryFactors.x_add];change xp (n*v)*xp v*Q n=xp v*(xp (n*v)*Q n);ac_rfl
  · rw [show k*v=k*t+k*s from Nat.mul_add k t s,BinaryFactors.x_add]
    have unit:xp (k*s)*powK θ (k*s)=1:=(mul_comm ..).trans (theta_exponents one dom _)
    calc _=(xp (k*s)*powK θ (k*s))*(T k*(xp (k*t)*B k)) := by ac_rfl
         _=_ := by rw [unit,one_mul]

theorem double_prefix_initial (A : Alphabet K) (size : A.elems.length=2) (t s : Nat) (tp : 0<t) (sp : 0<s) :
    prefixFactor one dom A [t,s] 0=1 := by
  have pair:=prefix_pair one dom A size [t,s] (by simp [Positive];exact ⟨tp,sp⟩) 0
  rw [Weak.inclusive_initial,(incl one dom).one,Nat.zero_mul,powK,one_mul] at pair
  exact pair.functional one dom (Star.oneV one dom)

theorem double_prefix_unit (A : Alphabet K) (size : A.elems.length=2) (t s L : Nat)
    (tp : 0<t) (sp : 0<s) (lp : 0<L) (lt : L≤t) (ls : L≤s) (n : Nat) :
    Lower one dom (prefixFactor one dom A [t,s] n-1) L ∧ FractionOrder dom (prefixFactor one dom A [t,s] n) 0 := by
  induction n with
  | zero=>rw [double_prefix_initial one dom A size t s tp sp,sub_eq_add_neg,add_neg];exact ⟨Or.inl rfl,fracOrder_one one dom⟩
  | succ n ih=>
    rw [double_prefix_rec one dom A size t s n tp]
    let X:=xp (t+s)*prefixFactor one dom A [t,s] n
    let U:=normalizedDegree one dom A s (n+1);let V:=finite one dom A t (n+2)
    have xu:=fracOrder_mul one dom (xp_order one dom (t+s)) ih.2
    have uo:=normalized_unit one dom A s (n+1) sp
    have vo:=unit_finite one dom A t (n+2) tp (by omega)
    have flat:=unit_product one dom A size (norm_near_one one dom A size s _ L sp ls)
      (finite_near_one one dom A size t (n+1) L tp (by have h:=after_step t 0;change t<after t 1 at h;omega)) uo
    change Lower one dom (X+U*V-1) L ∧ FractionOrder dom (X+U*V) 0
    have e:X+U*V-1=X+(U*V-1):=by simp only [sub_eq_add_neg,add_assoc]
    rw [e,add_comm X (U*V)]
    exact ⟨((exact_lower one dom xu).mono one dom (by omega)).add one dom flat,
      exact_add one dom (fracOrder_mul one dom uo vo) (Or.inr ⟨_,xu,by omega⟩)⟩

/-- The binary shapes of t and 3t−1 have the same valuation slopes after
rank one. The degree-sum orders differ by exactly t at all positive ranks. -/
theorem double_digits (h : Nat) (hp : 0<h) :
    let t:=2^h;let s:=3*t-1
    ∀k,0<k→cost s k=cost t k+t := by
  let t:=2^h;let s:=3*t-1
  have tp:0<t:=Nat.pow_pos (by decide)
  have tev:2∣t:=by cases h with
    | zero=>omega
    | succ h=>exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤h+1)) (Nat.dvd_refl _)
  have so:¬2∣s:=by dsimp[s];omega
  have sp:0<s:=by dsimp[s];omega
  have s1:after s 1=3*t:=by
    change s+2^lowExp s=3*t;rw [low_exp_eq (i:=0) sp so (by simp)];dsimp[s];omega
  have t1:after t 1=2*t:=by change next (2^h)=_;rw [next_dyadic,Nat.pow_succ']
  have s2:after s 2=4*t:=by rw [after_succ,s1,next,low_exp_eq (show 0<3*t by omega)
    (by decide : ¬2∣3) (show 3*t=2^h*3 by rw [Nat.mul_comm])];omega
  have t2:after t 2=4*t:=by
    rw [after_succ,t1,show 2*t=2^(h+1) from (Nat.pow_succ' ..).symm,next_dyadic,Nat.pow_succ',Nat.pow_succ'];omega
  have slope (k : Nat) : after s (k+2)=after t (k+2):=by
    induction k with
    | zero=>exact s2.trans t2.symm
    | succ k ih=>rw [show k+1+2=k+2+1 by omega,after_succ s (k+2),after_succ t (k+2),ih]
  change ∀k,0<k→cost s k=cost t k+t
  intro k pos;cases k with
  | zero=>omega
  | succ k=>change cost s (k+1)=cost t (k+1)+t
            induction k with
            | zero=>change 0+after s 1=0+after t 1+t;rw [s1,t1];omega
            | succ k ih=>change cost s (k+1)+after s (k+2)=(cost t (k+1)+after t (k+2))+t
                         rw [slope k,ih (by omega)];omega

end MZV.ThakurVisibility.BinaryPlace
