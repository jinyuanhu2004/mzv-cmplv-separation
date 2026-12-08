import ThakurBinaryReciprocity

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

theorem embed_order {f : Series K} {k : Nat} (ord : HasXOrder f k) :
    FractionOrder dom ((incl one dom).cast f) (k:Int) :=
  ⟨f,1,seriesOne one,k,0,ord,one_order one,rfl,by omega⟩

theorem xp_order (d : Nat) : FractionOrder dom (xp d) (d:Int) := embed_order one dom (mono_initial one d).ord

def finite (A : Alphabet K) (s n : Nat) : R := (incl one dom).cast (cutoff (powerSum A) n [s])
def infinite (A : Alphabet K) (s : Nat) : R := (incl one dom).cast (zeta A [s])
def degree (A : Alphabet K) (s n : Nat) : R := (incl one dom).cast (powerSum A n s)

theorem finite_succ (A : Alphabet K) (s n : Nat) :
    finite one dom A s (n+1)=finite one dom A s n+degree one dom A s n := by
  unfold finite degree;rw [cutoff_succ_cons];change (incl one dom).cast (_+_*1)=_
  rw [mul_one,(incl one dom).add]

theorem unit_infinite (A : Alphabet K) (s : Nat) : FractionOrder dom (infinite one dom A s) 0 := by
  exact embed_order one dom (k:=0) ⟨fun _ h=>False.elim (Nat.not_lt_zero _ h),by rw [singleton_constant];exact one⟩

theorem unit_finite (A : Alphabet K) (s n : Nat) (sp : 0<s) (np : 0<n) :
    FractionOrder dom (finite one dom A s n) 0 := by
  apply embed_order one dom (k:=0);refine ⟨fun _ h=>False.elim (Nat.not_lt_zero _ h),?_⟩
  rw [zeta_coefficient_stable A [] sp np,singleton_constant];exact one

/-- The leading term of the actual singleton tail is the first omitted
degree sum, independently of its depth or digit pattern. -/
theorem actual_tail (A : Alphabet K) (size : A.elems.length=2) (s n : Nat) (sp : 0<s) :
    FractionOrder dom (infinite one dom A s-finite one dom A s n) (degreeOrder A one dom s n:Int) := by
  let v:=degreeOrder A one dom s
  let F:=fun n=>cutoff (powerSum A) n [s]
  have inc:=SheatsExchange.degree_growth A prime_two (f:=1) (by simpa using size) (by omega) one dom s sp
  have ord:=degreeOrder_spec A one dom sp
  have coin (i : Nat) (iv:i≤v n) : (zeta A [s]-F n).coeff i=(powerSum A n s).coeff i := by
    have same (N : Nat) (large:n+1≤N) : (F N).coeff i=(F (n+1)).coeff i := by
      induction N with
      | zero=>omega
      | succ m ih=>
        by_cases equals:m=n
        · rw [equals]
        · change (cutoff (powerSum A) (m+1) [s]).coeff i=_
          rw [cutoff_succ_cons];change (F m).coeff i+(powerSum A m s*1).coeff i=_
          rw [mul_one,(ord m).1 i (Nat.lt_of_le_of_lt iv (inc _ _ (by omega))),add_zero,ih (by omega)]
    have z:=zeta_coefficient_stable A [] sp (D:=n+i+1) (n:=i) (by omega)
    change (F (n+i+1)).coeff i=_ at z
    rw [same _ (by omega)] at z
    change (zeta A [s]).coeff i-(F n).coeff i=_
    rw [←z];dsimp only [F];rw [cutoff_succ_cons];change (_+(powerSum A n s*1).coeff i)-_=_
    rw [mul_one,sub_eq_add_neg,add_comm _ ((powerSum A n s).coeff i),add_assoc,add_neg,add_zero]
  unfold infinite finite;rw [←map_sub];apply embed_order one dom
  exact ⟨fun i il=> (coin i (Nat.le_of_lt il)).trans ((ord n).1 i il),fun nz=>(ord n).2 ((coin _ (Nat.le_refl _)).symm.trans nz)⟩

/-- The second omitted degree lies strictly above the first omitted
degree shifted by s, including when n=0. -/
theorem order_gap (A : Alphabet K) (size : A.elems.length=2) (s n : Nat) (sp : 0<s) :
    degreeOrder A one dom s n+s<degreeOrder A one dom s (n+1) := by
  rw [binary_cost A one dom size sp n,binary_cost A one dom size sp (n+1),cost]
  have := after_lower s (n+1);omega

theorem char_two (A : Alphabet K) (size : A.elems.length=2) (t : R) : t+t=0 := by
  have h:=scalar_characteristic one dom (characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size))
  have h0:=h.vanishes;change ((0:R)+1)+1=0 at h0;rw [zero_add] at h0
  have m:=congrArg (fun x:R=>x*t) h0;simpa only [add_mul,one_mul,zero_mul] using m

theorem neg_same (A : Alphabet K) (size : A.elems.length=2) (t : R) : -t=t :=
  (neg_unique (char_two one dom A size t)).symm

noncomputable def baseTerm (A : Alphabet K) (s : Nat) : R := (1+xp s)*infinite one dom A s

noncomputable def remainder (A : Alphabet K) (s n : Nat) : R :=
  xp s*degree one dom A s n+(1+xp s)*(infinite one dom A s-finite one dom A s (n+1))

theorem one_plus_xp {s : Nat} (sp : 0<s) : FractionOrder dom (1+xp s) 0 :=
  exact_add one dom (fracOrder_one one dom) (Or.inr ⟨_,xp_order one dom s,by omega⟩)

theorem base_order (A : Alphabet K) {s : Nat} (sp : 0<s) : FractionOrder dom (baseTerm one dom A s) 0 :=
  fracOrder_mul one dom (one_plus_xp one dom sp) (unit_infinite one dom A s)

theorem remainder_order (A : Alphabet K) (size : A.elems.length=2) (s n : Nat) (sp : 0<s) :
    FractionOrder dom (remainder one dom A s n) ((s+degreeOrder A one dom s n:Nat):Int) := by
  rw [Int.natCast_add];apply exact_add one dom
  · exact fracOrder_mul one dom (xp_order one dom s) (embed_order one dom (degreeOrder_spec A one dom sp n))
  · have gap:=order_gap one dom A size s n sp
    exact Or.inr ⟨_,fracOrder_mul one dom (one_plus_xp one dom sp) (actual_tail one dom A size s (n+1) sp),by omega⟩

/-- The normalized degree-n value at the other place splits into its constant
part and a genuine error of valuation s+ν_n(s). -/
theorem normalized_degree (A : Alphabet K) (size : A.elems.length=2) (s n : Nat) :
    baseTerm one dom A s+remainder one dom A s n=finite one dom A s (n+1)+xp s*finite one dom A s n := by
  let F:=finite one dom A s;let Z:=infinite one dom A s;let S:=degree one dom A s n
  let x:=xp s
  have cancel (z f:R) : z+(z-f)=f := by
    rw [sub_eq_add_neg,neg_same one dom A size,←add_assoc,char_two one dom A size,zero_add]
  change (1+x)*Z+(x*S+(1+x)*(Z-F (n+1)))=_
  calc _=x*S+(1+x)*(Z+(Z-F (n+1))) := by rw [mul_add];ac_rfl
       _=x*S+(1+x)*F (n+1) := by rw [cancel]
       _=F (n+1)+x*(F (n+1)+S) := by rw [mul_add,add_mul,one_mul];ac_rfl
       _=_ := by
         have f : F (n+1)+S=F n:=by rw [show F (n+1)=F n+S from finite_succ one dom A s n,add_assoc,char_two one dom A size,add_zero]
         rw [f]

theorem degree_reversal (A : Alphabet K) (size : A.elems.length=2) (s n : Nat) (sp : 0<s) :
    Star one dom (degree one dom A s n) (powK θ (n*s)*(baseTerm one dom A s+remainder one dom A s n)) := by
  let F:=finite one dom A s
  have f0:=singleton_reversal one dom A size n s sp
  have f1:=singleton_reversal one dom A size (n+1) s sp
  have pair:=f1.add one dom f0
  change Star one dom (F (n+1)+F n) (powK θ (n*s)*F (n+1)+powK θ ((n-1)*s)*F n) at pair
  have src : F (n+1)+F n=degree one dom A s n := by
    rw [show F (n+1)=F n+degree one dom A s n from finite_succ one dom A s n,add_comm (F n),add_assoc,char_two one dom A size,add_zero]
  rw [src] at pair
  rw [normalized_degree one dom A size,mul_add]
  change Star one dom _ (powK θ (n*s)*F (n+1)+powK θ (n*s)*(xp s*F n))
  cases n with
  | zero=>
    have z:F 0=0:=(incl one dom).zero
    rw [z,mul_zero,mul_zero];rwa [z,mul_zero] at pair
  | succ n=>
    have eq:powK θ ((n+1)*s)*xp s=powK θ (n*s):=by
      rw [Nat.succ_mul,FieldMoments.pow_add,mul_assoc,show powK θ s*xp s=1 from theta_exponents one dom s,mul_one]
    rwa [←mul_assoc,eq]

end MZV.ThakurVisibility.BinaryPlace
