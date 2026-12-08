import ThakurBinaryQuarticReversal
namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime
open Carlitz.Analytic (Bounded)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x+y) := ⟨add_comm⟩

def bin (a:T) (k:Nat) : Series T:=1+monomial k a

theorem bin_coeff (a:T) (k:Nat) (S:Series T) (i:Nat) :
    (bin a k*S).coeff i=S.coeff i+(if k≤i then a*S.coeff (i-k) else 0):=by
  rw [bin,add_mul,one_mul];change _+(monomial k a*S).coeff i=_;rw [monomial_mul_coeff]

theorem bin_reverse (ch:(1:T)+1=0) (a:T) (i:Nat) : reverseFactor i a=bin a i:=by
  have s:(1:Series T)+1=0:=by change constants.cast 1+constants.cast 1=(0:Series T);rw [←constants.add,ch,constants.zero]
  rw [reverseFactor,sub_eq_add_neg,(neg_unique s).symm,bin,add_comm]

theorem bin_zero (a:T) {k:Nat} (kp:0<k) : (bin a k).coeff 0=1:=by
  change (1:T)+(if 0=k then a else 0)=1;rw [if_neg (by omega),add_zero]

theorem bin_square (ch:(1:T)+1=0) (a:T) (i:Nat) : bin a i*bin a i=bin (powK a 2) (2*i):=by
  have cs:(1:Series T)+1=0:=by change constants.cast 1+constants.cast 1=(0:Series T);rw [←constants.add,ch,constants.zero]
  change (1+monomial i a)*(1+monomial i a)=_
  rw [show (1+monomial i a)*(1+monomial i a)=powK (1+monomial i a) 2 by simp only [powK,mul_one],
    (binary_frobenius cs).add,pow_one_base]
  change 1+monomial i a*(monomial i a*1)=_;rw [mul_one,Carlitz.Analytic.mono_mul,show i+i=2*i by omega];simp only [bin,powK,mul_one]

theorem spread_bin (a:T) (k:Nat) (S:Series T) : spread 2 (bin a k*S)=bin a (2*k)*spread 2 S:=by
  apply Series.ext;funext i;rw [bin_coeff]
  change (if i%2=0 then (bin a k*S).coeff (i/2) else 0)=
    (if i%2=0 then S.coeff (i/2) else 0)+(if 2*k≤i then a*(if (i-2*k)%2=0 then S.coeff ((i-2*k)/2) else 0) else 0)
  by_cases ev:i%2=0
  · simp only [ev,if_true,bin_coeff]
    by_cases l:2*k≤i
    · rw [if_pos l,if_pos (by omega : k≤i/2),if_pos (by omega : (i-2*k)%2=0),show (i-2*k)/2=i/2-k by omega]
    · rw [if_neg l,if_neg (by omega)]
  · simp only [ev,if_false];by_cases l:2*k≤i
    · rw [if_pos l,if_neg (by omega : (i-2*k)%2≠0),mul_zero,zero_add]
    · rw [if_neg l,zero_add]

def eulerProduct (a:T) (s:Nat) : Nat→Series T
  | 0=>1
  | l+1=>bin a (2^(s+l))*eulerProduct a s l

theorem euler_zero (a:T) (s l:Nat) : (eulerProduct a s l).coeff 0=1:=by
  induction l with
  | zero=>rfl
  | succ l ih=>rw [eulerProduct,mul_constant,bin_zero _ (Nat.pow_pos (by decide:0<2)),ih,one_mul]

private theorem euler_spread (a:T) (s l:Nat) (F:Series T) :
    spread 2 (eulerProduct a s l*F)=eulerProduct a (s+1) l*spread 2 F:=by
  induction l with
  | zero=>simp only [eulerProduct,one_mul]
  | succ l ih=>rw [eulerProduct,eulerProduct,mul_assoc,spread_bin,ih,mul_assoc,
      show 2*(2^(s+l))=2^(s+1+l) by rw [show s+1+l=s+l+1 by omega,Nat.pow_succ,Nat.mul_comm]]

private theorem euler_first (a:T) (s l:Nat) :
    bin a (2^s)*eulerProduct a (s+1) l=eulerProduct a s (l+1):=by
  induction l with
  | zero=>simp [eulerProduct,mul_one]
  | succ l ih=>
    change bin a (2^s)*(bin a (2^(s+1+l))*eulerProduct a (s+1) l)=bin a (2^(s+(l+1)))*eulerProduct a s (l+1)
    rw [show s+1+l=s+(l+1) by omega,←ih];ac_rfl

def quarticDenominator (a:T) (l:Nat) : Series T :=
  bin (powK (powK a 2) 2) 1*(bin (powK a 2) 1*eulerProduct a 0 l)

theorem quartic_denominator_one (a:T) (l:Nat) : (quarticDenominator a l).coeff 0=1:=by
  simp only [quarticDenominator,mul_constant,bin_zero _ (by decide:0<1),euler_zero,one_mul]

private theorem spread_one : spread 2 (1:Series T)=1:=by
  apply Series.ext;funext i;cases i with
  | zero=>rfl
  | succ i=>change (if (i+1)%2=0 then (if (i+1)/2=0 then (1:T) else 0) else 0)=0
            split <;> first | exact if_neg (by omega) | rfl

/-- The first 2ˡ coefficients of the reciprocal finite Euler product are
precisely the universal normalized descending quartic coefficients. -/
theorem quartic_euler_coeff (ch:(1:T)+1=0) (a:T) (l i:Nat) (lo:i<2^l) :
    (unitInverse (quarticDenominator a l)).coeff i=quarticCoefficient a (powK a 2) (powK (powK a 2) 2) i:=by
  let b:=powK a 2;let c:=powK b 2
  let B:=bin b 1;let C:=bin c 1;let A:=bin a 1;let E:=eulerProduct a 0 l
  let D:=quarticDenominator a l;let U:=unitInverse D;let S:=spread 2 U
  have inv:D*U=1:=unit_inverse (quartic_denominator_one ..)
  have e₁:(B*E)*(C*U)=1:=by change _=1;rw [←inv];change _=(C*(B*E))*U;ac_rfl
  have v:=congrArg (spread 2) inv
  change spread 2 ((C*(B*E))*U)=spread 2 1 at v
  rw [mul_assoc,mul_assoc,show C=bin c 1 from rfl,show B=bin b 1 from rfl,spread_bin,spread_bin,
    show E=eulerProduct a 0 l from rfl,euler_spread,spread_one,←bin_square ch b 1,←bin_square ch a 1] at v
  have fac:A*eulerProduct a 1 l=bin a (2^l)*E:=by rw [show A=bin a (2^0) from rfl,euler_first,eulerProduct,Nat.zero_add]
  have e₂:(B*E)*(bin a (2^l)*(A*(B*S)))=1:=by
    change (B*E)*(bin a (2^l)*(A*(B*S)))=1
    calc _ = (B*B)*(A*((bin a (2^l)*E)*S)):=by ac_rfl
         _ = _ := by rw [←fac];change _=(1:Series T);rw [←v];change _=(B*B)*((A*A)*(eulerProduct a 1 l*S));ac_rfl
  have oneBE:(B*E).coeff 0=1:=by rw [mul_constant,show B=bin b 1 from rfl,bin_zero _ (by decide),show E=eulerProduct a 0 l from rfl,euler_zero,mul_one]
  have exactRec:C*U=bin a (2^l)*(A*(B*S)):=cancel_unit oneBE (e₁.trans e₂.symm)
  have rec:∀j,j<2^l→(reverseFactor 1 a*(reverseFactor 1 b*spread 2 U)).coeff j=(reverseFactor 1 c*U).coeff j:=by
    intro j jl;rw [bin_reverse ch,bin_reverse ch,bin_reverse ch];change (A*(B*S)).coeff j=(C*U).coeff j
    rw [exactRec,bin_coeff a (2^l),if_neg (by omega),add_zero]
  have v₀:U.coeff 0=1:=unitInverseCoeff.eq_1 D
  have qi:=quartic_coeff_scaled ch a b c U rec i lo
  rwa [v₀,one_mul] at qi

private theorem sum_shift (f:Nat→T) (n:Nat) :
    f 0+degreeSum (fun i=>f (i+1)) n=degreeSum f (n+1):=by
  induction n with
  | zero=>change f 0+0=0+f 0;rw [add_zero,zero_add]
  | succ n ih=>change f 0+(_+f (n+1))=degreeSum f (n+1)+f (n+1);rw [←add_assoc,ih]

private theorem sum_below_natural (n:Nat) (f:Nat→T) :
    sumBelow n (fun i=>f i.val)=degreeSum f n:=by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    change f 0+sumBelow n (fun i=>f (i.val+1))=degreeSum f (n+1)
    rw [ih (fun i=>f (i+1)),sum_shift]

def quarticFullDenominator (a:T) (l:Nat) : Series T:=bin (powK a 8) 1*quarticDenominator a l

/-- Finite reciprocal formula for the test f_m, including the geometric
factor at the evaluation point α⁸. The last coefficient below 2ˡ is f_m. -/
theorem quartic_test_reciprocal (ch:(1:T)+1=0) (a:T) (l:Nat) :
    quarticTest a (2^l)=(unitInverse (quarticFullDenominator a l)).coeff (2^l-1):=by
  let m:=2^l;let z:=powK a 8;let D:=quarticDenominator a l;let U:=unitInverse D
  let Z:Series T:=⟨fun i=>powK z i⟩
  have zi:bin z 1*Z=1:=by
    apply Series.ext;funext i;rw [bin_coeff];cases i with
    | zero=>rw [if_neg (by decide),add_zero];rfl
    | succ i=>rw [if_pos (by omega),Nat.add_sub_cancel];exact twice ch (z*powK z i)
  have fd:(quarticFullDenominator a l).coeff 0=1:=by
    rw [quarticFullDenominator,mul_constant,bin_zero _ (by decide),quartic_denominator_one,one_mul]
  have inv:unitInverse (quarticFullDenominator a l)=Z*U:=by
    apply cancel_unit fd
    calc _ = 1 := unit_inverse fd
         _ = (bin z 1*Z)*(D*U) := by rw [zi,show D*U=1 from unit_inverse (quartic_denominator_one ..),one_mul]
         _ = _ := by change _=(bin z 1*D)*(Z*U);ac_rfl
  rw [inv];change degreeSum _ m=sumBelow (m-1+1) (fun i=>powK z i.val*U.coeff (m-1-i.val))
  have p:0<m:=Nat.pow_pos (by decide:0<2)
  rw [sum_below_natural _ (fun i=>powK z i*U.coeff (m-1-i)),show m-1+1=m by omega]
  have h (n:Nat) (sm:n≤m):degreeSum (fun i=>quarticCoefficient a (powK a 2) (powK (powK a 2) 2) (m-1-i)*powK z i) n=
      degreeSum (fun i=>powK z i*U.coeff (m-1-i)) n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      change _+_*powK z n=_+powK z n*U.coeff (m-1-n)
      rw [ih (by omega),show U.coeff (m-1-n)=quarticCoefficient a (powK a 2) (powK (powK a 2) 2) (m-1-n) from
        quartic_euler_coeff ch a l _ (show m-1-n<m by omega),mul_comm (powK z n)]
  exact h m (Nat.le_refl _)

end MZV.ThakurVisibility.BinaryPole
