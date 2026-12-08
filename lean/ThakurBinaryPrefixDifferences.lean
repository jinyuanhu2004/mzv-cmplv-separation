import ThakurBinaryMixedPrefix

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

/-- A backward recurrence with a positive valuation multiplier is controlled
by its forcing, whenever arbitrarily late values satisfy the same bound. -/
theorem backwards (B D : Nat→R) (z : R) {E : Int} {n : Nat}
    (unit : Lower one dom z 0) (rec : ∀i,B i=z*B (i+1)+D i)
    (force : ∀i,Lower one dom (D i) E) (late : ∃m,n≤m ∧ Lower one dom (B m) E) :
    Lower one dom (B n) E := by
  obtain ⟨m,le,bound⟩:=late;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le le
  have walk (k i : Nat) (h:Lower one dom (B (i+k)) E) : Lower one dom (B i) E:=by
    induction k generalizing i with
    | zero=>exact h
    | succ k ih=>
      have b:=ih (i+1) (by rw [show i+1+k=i+(k+1) by omega];exact h)
      rw [rec];exact ((unit.mul one dom b).mono one dom (by omega)).add one dom (force i)
  exact walk j n bound

/-- The normalized variation of the inclusive exceptional double prefix is
congruent to a single shifted degree sum at every positive rank. The
remaining terms lie beyond the full comparison precision. -/
theorem double_prefix_difference (A : Alphabet K) (size : A.elems.length=2) (h w L u : Nat)
    (hp : 0<h) (lp : 0<L) (prec : L≤2^h) (weight : 2^h+(3*2^h-1)+L≤w)
    (pre : Weak.PrefixPeriods A [2^h,3*2^h-1])
    (minimum : ∀i,0<i→adjusted (3*2^h-1) w u≤adjusted (3*2^h-1) w i) :
    let t:=2^h;let s:=3*t-1;let v:=t+s;let P:Word:=[t,s]
    let F:=adjusted s w u+(s:Int)-v
    ∀i,0<i→Lower one dom
      ((powK θ (i*w)*(prefixFactor one dom A P i+prefixFactor one dom A P (i-1)))+
        (signedPower one dom (adjusted s w i+(s:Int)-v)*(incl one dom).cast (normalizedSum one dom A s i))) (F+L) := by
  let t:=2^h;let s:=3*t-1;let v:=t+s;let P:Word:=[t,s]
  let H:=prefixFactor one dom A P;let T:=normalizedDegree one dom A s;let V:=finite one dom A t
  let C:=fun i=>T i*V (i+1)
  let F:=adjusted s w u+(s:Int)-v
  let B:=fun n=>powK θ ((n+1)*w)*(H (n+1)+H n)
  let D:=fun n=>powK θ ((n+1)*w+v)*(C (n+2)+C (n+1))
  let raw:=fun i=>signedPower one dom (adjusted s w i+(s:Int)-v)*(incl one dom).cast (normalizedSum one dom A s i)
  let norm:=fun i=>signedPower one dom (adjusted s w i+(s:Int)-v)
  have tp:0<t:=Nat.pow_pos (by decide)
  have sp:0<s:=by dsimp[s];omega
  change v+L≤w at weight;change L≤t at prec
  change ∀i,0<i→adjusted s w u≤adjusted s w i at minimum
  have pp:Positive P:=by simp [P,Positive];exact ⟨tp,sp⟩
  have rec0 (i : Nat) : H (i+1)=xp v*H i+C (i+1):=double_prefix_rec one dom A size t s i tp
  have xrel (a b : Nat) : powK θ (a+b)*xp b=powK θ a:=by
    rw [FieldMoments.pow_add,mul_assoc,show powK θ b*xp b=1 from theta_exponents one dom _,mul_one]
  have rec (n : Nat) : B n=xp (w-v)*B (n+1)+D n:=by
    let i:=n+1
    have translated : (H (i+1)+H i)+(C (i+1)+C i)=xp v*(H i+H n):=by
      have two:H (i+1)+H i=(xp v*H i+C (i+1))+(xp v*H n+C i):=by
        calc _=(xp v*H i+C (i+1))+H i := congrArg (fun z:R=>z+H i) (rec0 i)
             _=_ := congrArg (fun z:R=>(xp v*H i+C (i+1))+z) (rec0 n)
      rw [two,mul_add (xp v) (H i) (H n)]
      have cancel (a b c d:R) : ((a+c)+(b+d))+(c+d)=a+b:=by
        calc _=(a+b)+((c+c)+(d+d)) := by ac_rfl
             _=_ := by rw [char_two one dom A size,char_two one dom A size,add_zero,add_zero]
      exact cancel .. 
    have shift:xp (w-v)*powK θ ((i+1)*w)=powK θ (i*w+v):=by
      rw [mul_comm,show (i+1)*w=(i*w+v)+(w-v) by rw [Nat.succ_mul];omega,xrel]
    change powK θ (i*w)*(H i+H n)=xp (w-v)*(powK θ ((i+1)*w)*(H (i+1)+H i))+powK θ (i*w+v)*(C (i+1)+C i)
    rw [←mul_assoc,shift,←mul_add,translated,←mul_assoc,xrel]
  have splitC (i : Nat) : C (i+1)+C i=
      (degree one dom A s (i+1)+xp s*degree one dom A s i)*V (i+1)+T (i+1)*degree one dom A t (i+1):=by
    have fv:V (i+2)=V (i+1)+degree one dom A t (i+1):=finite_succ one dom A t (i+1)
    have normEq:=normalized_increment one dom A size s i
    change T (i+1)+T i=_ at normEq
    change T (i+1)*V (i+2)+T i*V (i+1)=_
    rw [fv,←normEq,mul_add,add_mul];ac_rfl
  have primary (i : Nat) : powK θ (i*w+v)*(xp s*degree one dom A s i)=raw i:=by
    have eq:powK θ (i*w+v)*xp s=signedPower one dom ((s:Int)-(i*w+v:Nat)):=(signed_diff one dom ..).symm
    rw [←mul_assoc,eq]
    have decomp:=weighted_degree one dom A sp i 0
    simp only [powK,one_mul,Int.sub_zero] at decomp
    rw [decomp,←mul_assoc,←signed_add]
    change signedPower one dom _*_=signedPower one dom _*_
    congr 2;rw [binary_cost A one dom size sp,adjusted];omega
  have ordRaw (i : Nat) : FractionOrder dom (raw i) (adjusted s w i+(s:Int)-v):=by
    simpa only [Int.add_zero] using fracOrder_mul one dom (signed_order one dom (adjusted s w i+(s:Int)-v)) (norm_order one dom A sp i)
  have approx (n : Nat) : Lower one dom (D n+raw (n+1)) (F+L):=by
    let i:=n+1
    let z:=powK θ (i*w+v)
    have Sord (a : Nat) (ap:0<a) : FractionOrder dom (z*degree one dom A a (i+1))
        ((degreeOrder A one dom a (i+1):Int)-(i*w+v:Nat)) := by
      have b:=fracOrder_mul one dom (theta_power_order one dom (i*w+v)) (embed_order one dom (degreeOrder_spec A one dom ap (i+1)))
      exact (show -((i*w+v:Nat):Int)+degreeOrder A one dom a (i+1)=((degreeOrder A one dom a (i+1):Int)-(i*w+v:Nat)) by omega) ▸ b
    have min:=minimum (i+1) (by omega);have low:=minimum i (by dsimp[i];omega)
    let ν:=degreeOrder A one dom
    have plus:(ν s (i+1):Int)-(i*w+v:Nat)=adjusted s w (i+1)+(w:Int)-v:=by
      change (degreeOrder A one dom s (i+1):Int)-_=_
      rw [binary_cost A one dom size sp,adjusted,Nat.succ_mul i w];omega
    have pass:ν s (i+1)=ν t (i+1)+t:=by
      change degreeOrder A one dom s _=degreeOrder A one dom t _+t
      rw [binary_cost A one dom size sp,binary_cost A one dom size tp]
      exact double_digits h hp (i+1) (by omega)
    have Vunit:=unit_finite one dom A t (i+1) tp (by omega)
    have Tunit:=normalized_unit one dom A s (i+1) sp
    have eS:=fracOrder_mul one dom (Sord s sp) Vunit
    have eT:=fracOrder_mul one dom (Sord t tp) Tunit
    have d0:Lower one dom ((z*degree one dom A s (i+1))*V (i+1)) (F+L):=by
      apply Or.inr;refine ⟨_,eS,?_⟩
      change F+(L:Int)≤((ν s (i+1):Int)-(i*w+v:Nat))+0
      dsimp only [F,v] at *;omega
    have d1:Lower one dom ((z*degree one dom A t (i+1))*T (i+1)) (F+L):=by
      apply Or.inr;refine ⟨_,eT,?_⟩
      change F+(L:Int)≤((ν t (i+1):Int)-(i*w+v:Nat))+0
      dsimp only [F,v] at *;omega
    have flat:=finite_near_one one dom A size t i L tp (by have h:=after_step t 0;change t<after t 1 at h;omega)
    have d2:=replace_jet one dom A size (ordRaw i) flat
    have e:D n+raw i=((z*degree one dom A s (i+1))*V (i+1)+(z*degree one dom A t (i+1))*T (i+1))+
        (raw i*V (i+1)+raw i):=by
      change z*(C (i+1)+C i)+raw i=_
      rw [splitC,←primary i];dsimp only [z];simp only [mul_add,add_mul];ac_rfl
    rw [e];exact (d0.add one dom d1).add one dom (d2.mono one dom (by dsimp[F];omega))
  have rawLow (n : Nat) : Lower one dom (raw (n+1)) F:=Or.inr ⟨_,ordRaw (n+1),by have:=minimum (n+1) (by omega);dsimp[F];omega⟩
  have force (n : Nat) : Lower one dom (D n) F:=by
    have h:=(approx n).mono one dom (by omega : F≤F+L)
    rw [add_comm] at h;exact remove_sum one dom size h (rawLow n)
  obtain ⟨v0,dec⟩:=prefix_decay one dom A size P pp pre
  have late (n : Nat) : ∃m,n≤m ∧ Lower one dom (B m) F:=by
    obtain ⟨m,lo,high⟩:=late_rank w n v0 F
    have got:= (exact_lower one dom (theta_power_order one dom ((m+1)*w))).mul one dom (dec m)
    exact ⟨m,by omega,got.mono one dom (by omega)⟩
  have global (n : Nat) : Lower one dom (B n) F:=backwards one dom B D (xp (w-v))
    ((exact_lower one dom (xp_order one dom _)).mono one dom (by omega)) rec force (late n)
  change ∀i,0<i→Lower one dom (powK θ (i*w)*(H i+H (i-1))+raw i) (F+L)
  intro i ip
  obtain ⟨n,e⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0);subst i
  change Lower one dom (B n+raw (n+1)) (F+L)
  rw [rec,add_assoc]
  exact (((exact_lower one dom (xp_order one dom (w-v))).mul one dom (global (n+1))).mono one dom
    (by omega)).add one dom (approx n)

end MZV.ThakurVisibility.BinaryPlace
