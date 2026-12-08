import ThakurBinaryThreeFiveAlgebra

namespace MZV.ThakurVisibility.BinaryShape.ThreeFive
open Thakur Carlitz Carlitz.Analytic CarlitzResidues CutoffRing Joint WordCuts FieldMoments FiniteFieldAverage
open CarlitzInterpolation CarlitzPellarin Thakur.FrobeniusDescent CarlitzInterpolationAmbient ValueAlgebra ThakurGauss
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local notation "S" => Series K
local notation "R" => Coefficient one hd
local notation "I" => incl one hd
local notation "t" => theta one hd
local notation "xx" => CarlitzSubspace.X (K:=K)
local notation "xp" => BinaryFactors.xpower one hd
local instance : CutoffRing R := ambientRing one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩

def first : S:=1+xx 1
def second : S:=1+xx 3
def extra : S:=first+xx 2
def scalarC : S:=powK second 2*powK first 3
def scalarD : S:=xx 1*powK (extra*powK first 2) 2

private theorem unit_first : (first : S).coeff 0=1:=by change 1+0=(1:K);rw [add_zero]
private theorem unit_extra : (extra : S).coeff 0=1:=by change (first:S).coeff 0+0=1;rw [unit_first,add_zero]

theorem polynomial_C : Polynomial (scalarC : S):=by
  have b1 : Bounded (first:S) 1:=bounded_add (fun n hn=>if_neg (by omega : n≠0)) (bounded_X 1)
  have b3 : Bounded (second:S) 3:=bounded_add (fun n hn=>if_neg (by omega : n≠0)) (bounded_X 3)
  exact ⟨_,bounded_mul (bounded_pow b3 2) (bounded_pow b1 3)⟩
theorem polynomial_D : Polynomial (scalarD : S):=by
  have b1 : Bounded (first:S) 1:=bounded_add (fun n hn=>if_neg (by omega : n≠0)) (bounded_X 1)
  have b2 : Bounded (extra:S) 2:=bounded_add (fun n hn=>b1 n (by omega)) (bounded_X 2)
  exact ⟨_,bounded_mul (bounded_X 1) (bounded_pow (bounded_mul b2 (bounded_pow b1 2)) 2)⟩

include one hd size in
theorem odd_D : supported 2 1 (scalarD : S):=by
  have odd : supported 2 1 (xx 1):=by
    intro i oi;exact if_neg (by omega:i≠1)
  simpa only [scalarD,powK,mul_one] using support_mul odd (square_supported_even A one hd size ((extra:S)*powK first 2))

include one hd in
theorem nonzero_D : (scalarD : S)≠0:=by
  have nx : xx 1≠0:=fun eq=>(mono_initial one 1).ord.2 (congrArg (fun s:S=>s.coeff 1) eq)
  have unit : (powK ((extra:S)*powK first 2) 2).coeff 0=1:=by simp only [powK,mul_one,mul_constant,unit_first,unit_extra]
  exact FieldFrobenius.series_domain hd _ _ nx (fun eq=>one (unit.symm.trans (congrArg (fun s:S=>s.coeff 0) eq)))

private theorem xθ (j k : Nat) : xp (j+k)*powK t j=xp k:=by
  rw [BinaryFactors.x_add,mul_comm (xp j) (xp k),mul_assoc,mul_comm (xp j),show powK t j*xp j=1 from theta_exponents one hd j,mul_one]
private theorem first_eq : (I).cast (first:S)=xp 2*(powK t 2+t):=by
  change (I).cast (1+xx 1)=_
  rw [ScalarMap.add,ScalarMap.one,mul_add,mul_comm (xp 2) (powK t 2),show powK t 2*xp 2=1 from theta_exponents one hd 2]
  congr 1;exact (xθ one hd 1 1).symm.trans (by simp only [powK,mul_one])
private theorem second_eq : (I).cast (second:S)=xp 4*(powK t 4+t):=by
  change (I).cast (1+xx 3)=_
  rw [ScalarMap.add,ScalarMap.one,mul_add,mul_comm (xp 4) (powK t 4),show powK t 4*xp 4=1 from theta_exponents one hd 4]
  congr 1;exact (xθ one hd 1 3).symm.trans (by simp only [powK,mul_one])

theorem clear_C : (I).cast (scalarC:S)=xp 14*(powK (powK t 4+t) 2*powK (powK t 2+t) 3):=by
  change (I).cast (powK second 2*powK first 3)=_
  rw [ScalarMap.mul,ScalarMap.pow,ScalarMap.pow,first_eq one hd,second_eq one hd,pow_mul,pow_mul,
    ←BinaryFactors.x_pow,←BinaryFactors.x_pow]
  rw [show xp 14=xp (4*2)*xp (2*3) from BinaryFactors.x_add one hd 8 6];ac_rfl

theorem clear_D : (I).cast (scalarD:S)=xp 14*(t*powK (powK t 2+t+1) 2*powK (powK t 2+t) 4):=by
  let U:=powK t 2+t
  let H:=U+1
  have ee : (I).cast (extra:S)=xp 2*H:=by
    change (I).cast (first+xx 2)=xp 2*(U+1)
    rw [ScalarMap.add,first_eq one hd,mul_add (xp 2) U 1,mul_one];rfl
  have x12 : xp 1*xp 12=xp 14*t:=by
    rw [←BinaryFactors.x_add]
    exact (xθ one hd 1 13).symm.trans (by simp only [powK,mul_one])
  change (I).cast (xx 1*powK (extra*powK first 2) 2)=_
  rw [ScalarMap.mul,ScalarMap.pow,ScalarMap.mul,ScalarMap.pow,ee,first_eq one hd,pow_mul,pow_mul,pow_mul,pow_mul]
  change xp 1*((powK (xp 2) 2*powK H 2)*(powK (powK (xp 2) 2) 2*powK (powK U 2) 2))=_
  rw [CarlitzSubspace.pow_iters,CarlitzSubspace.pow_iters,←BinaryFactors.x_pow,←BinaryFactors.x_pow]
  rw [show xp 14*(t*powK H 2*powK U 4)=(xp 14*t)*powK H 2*powK U 4 by ac_rfl,←x12,
    show xp 12=xp (2*2)*xp (2*(2*2)) from BinaryFactors.x_add one hd 4 8];ac_rfl

end MZV.ThakurVisibility.BinaryShape.ThreeFive
