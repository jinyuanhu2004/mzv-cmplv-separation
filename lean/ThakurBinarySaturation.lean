import CarlitzAnalyticJets
import BinaryField

/-! The large-degree obstruction in the binary saturated odd case. -/
namespace MZV.ThakurBinarySaturation
open Thakur CutoffRing Carlitz Carlitz.Analytic FiniteFieldAverage
open MZV.Thakur.Binary
abbrev S := Series (Fin 2)
private local instance : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : S=>x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : S=>x+y) := ⟨add_comm⟩

/-- A finite reciprocal geometric sum; seven, four, and two terms suffice
respectively through degree 6M. -/
def geo (a m : Nat) : S := degreeSum (fun k=>X (a*k)) m

private theorem twice (A : S) : A+A=0 := by
  apply Series.ext;funext i;exact (by decide : ∀z : Fin 2,z+z=0) (A.coeff i)

private theorem cancel_geo (a m : Nat) : (1+X a)*geo a m=1+X (a*m) := by
  induction m with
  | zero=>change (1+X a)*0=1+X (a*0);rw [mul_zero,Nat.mul_zero,show X (K:=Fin 2) 0=1 from rfl,twice]
  | succ m ih=>
    change (1+X a)*(geo a m+X (a*m))=_
    rw [mul_add,ih,add_mul,one_mul,←X_add,Nat.mul_succ]
    rw [show a+a*m=a*m+a by omega,
      show 1+X (a*m)+(X (a*m)+X (K:=Fin 2) (a*m+a))=1+(X (a*m)+X (a*m))+X (a*m+a) by ac_rfl,
      twice,add_zero]

private theorem fixed_sum {R : Type u} [CutoffRing R] (f : Nat→R) (m n : Nat) (lt : n<m)
    (van : ∀i,i<m → i≠n→f i=0) : degreeSum f m=f n := by
  induction m with
  | zero=>omega
  | succ m ih=>
    rw [degreeSum]
    by_cases eq:n=m
    · subst n
      have z (k : Nat) (le : k≤m) : degreeSum f k=0 := by
        induction k with
        | zero=>rfl
        | succ k hh=>rw [degreeSum,hh (by omega),van _ (by omega) (by omega),add_zero]
      rw [z m (by omega),zero_add]
    · rw [ih (by omega) (fun i hi h=>van _ (by omega) h),van m (by omega) (by omega),add_zero]

private theorem zero_sum {R : Type u} [CutoffRing R] (f : Nat→R) (m : Nat) (van : ∀i,i<m→f i=0) :
    degreeSum f m=0 := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [degreeSum,ih (fun i hi=>van i (by omega)),van m (by omega),add_zero]

private theorem sum_eq {R : Type u} [CutoffRing R] (m : Nat) {f g : Nat→R} (eq : ∀i,i<m→f i=g i) :
    degreeSum f m=degreeSum g m := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [degreeSum,degreeSum,eq m (by omega),ih (fun i hi=>eq i (by omega))]

private theorem shifts (a m s n : Nat) (F : S) :
    (X s*(geo a m*F)).coeff n=degreeSum (fun k=>(X (s+a*k)*F).coeff n) m := by
  induction m with
  | zero=>change (X s*(0*F)).coeff n=0;rw [zero_mul,mul_zero];rfl
  | succ m ih=>
    change (X s*((geo a m+X (a*m))*F)).coeff n=_+_
    rw [add_mul,mul_add,←mul_assoc (X s) (X (a*m)),←X_add]
    change (X s*(geo a m*F)).coeff n+_=_;rw [ih]

def applyGeos (M : Nat) (F : S) : S := geo M 7*(geo (2*M+1) 4*(geo (4*M+3) 2*F))

private theorem expand (M s n : Nat) (C : S) :
    (applyGeos M (X s*C)).coeff n =
    degreeSum (fun i=>degreeSum (fun j=>degreeSum (fun k=>(X (M*i+(2*M+1)*j+(4*M+3)*k+s)*C).coeff n) 2) 4) 7 := by
  change (geo M 7*(geo (2*M+1) 4*(geo (4*M+3) 2*(X s*C)))).coeff n=_
  rw [←one_mul (geo M 7*_),show (1:S)=X 0 from rfl,shifts]
  apply sum_eq;intro i _;rw [Nat.zero_add,shifts]
  apply sum_eq;intro j _;rw [shifts]
  apply sum_eq;intro k _;rw [←mul_assoc,←X_add]

private theorem individual {M H b v i j k : Nat} (margin : H+8<M)
    (num : (b=0 ∧ v≤2) ∨ (b=4 ∧ 0<v ∧ v≤7)) (il : i<7) (jl : j<4) (kl : k<2)
    (C : S) (bc : Bounded C H) :
    (X (M*i+(2*M+1)*j+(4*M+3)*k+(b*M+v))*C).coeff (6*M) =
      if i=6 ∧ j=0 ∧ k=0 ∧ b=0 ∧ v=0 then C.coeff 0 else 0 := by
  let c:=i+2*j+4*k+b
  let o:=j+3*k+v
  have exponent : M*i+(2*M+1)*j+(4*M+3)*k+(b*M+v)=c*M+o := by
    dsimp [c,o];simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm];omega
  have mp : 0<M := by omega
  rw [exponent,Xcoeff]
  by_cases equal : i=6 ∧ j=0 ∧ k=0 ∧ b=0 ∧ v=0
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=equal;simp [c,o]
  rw [if_neg equal]
  by_cases low : c<6
  · have less : c*M+M≤6*M := by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ (by omega)
    have off : o≤8 := by dsimp [o,c] at *;rcases num with ⟨rfl,_⟩|⟨rfl,_,_⟩ <;> omega
    rw [if_pos (by omega : c*M+o≤6*M)]
    exact bc _ (by omega)
  · by_cases eq:c=6
    · have pos : 0<o := by dsimp [c,o] at *;rcases num with ⟨rfl,_⟩|⟨rfl,_,_⟩ <;> omega
      rw [eq,if_neg (by omega : ¬6*M+o≤6*M)]
    · have bigger := Nat.mul_lt_mul_of_pos_right (by omega : 6<c) mp
      rw [if_neg (by omega : ¬c*M+o≤6*M)]

private theorem shift_value (C : S) {H M b v : Nat} (bc : Bounded C H) (margin : H+8<M)
    (num : (b=0 ∧ v≤2) ∨ (b=4 ∧ 0<v ∧ v≤7)) :
    (applyGeos M (X (b*M+v)*C)).coeff (6*M)=if b=0 ∧ v=0 then C.coeff 0 else 0 := by
  rw [expand]
  let f (i j k : Nat) : Fin 2 := if i=6 ∧ j=0 ∧ k=0 ∧ b=0 ∧ v=0 then C.coeff 0 else 0
  have same : degreeSum (fun i=>degreeSum (fun j=>degreeSum (fun k=>(X (M*i+(2*M+1)*j+(4*M+3)*k+(b*M+v))*C).coeff (6*M)) 2) 4) 7=
      degreeSum (fun i=>degreeSum (fun j=>degreeSum (f i j) 2) 4) 7 := by
    apply sum_eq;intro i hi;apply sum_eq;intro j hj;apply sum_eq;intro k hk;exact individual margin num hi hj hk C bc
  rw [same,fixed_sum _ 7 6 (by decide),fixed_sum _ 4 0 (by decide),fixed_sum _ 2 0 (by decide)]
  · simp [f]
  · intro k _ ne;simp [f,ne]
  · intro j _ ne;apply zero_sum;intro k _;simp [f,ne]
  · intro i _ ne;apply zero_sum;intro j _;apply zero_sum;intro k _;simp [f,ne]


/-- The numerator and denominator in the saturated reversal congruence. -/
def numerator (M : Nat) : S := X (0*M+0)+X (0*M+2)+X (4*M+3)+X (4*M+4)+X (4*M+5)+X (4*M+7)
def denominator (M : Nat) : S := (1+X M)*(1+X (2*M+1))*(1+X (4*M+3))

theorem numerator_formula (M : Nat) : numerator M=1+X 2+X (4*M+3)*(1+X 1+X 2+X 4) := by
  rw [mul_add,mul_add,mul_add,mul_one,←X_add,←X_add,←X_add]
  simp only [numerator,Nat.zero_mul,Nat.zero_add,show X (K:=Fin 2) 0=1 from rfl]
  rw [show 4*M+3+1=4*M+4 by omega,show 4*M+3+2=4*M+5 by omega,show 4*M+3+4=4*M+7 by omega]
  ac_rfl

private theorem apply_add (M : Nat) (A B : S) : applyGeos M (A+B)=applyGeos M A+applyGeos M B := by
  simp only [applyGeos,mul_add]

/-- The 6M coefficient of the exact truncated reciprocal is C(0). -/
theorem saturated_coefficient (C : S) {H M : Nat} (bc : Bounded C H) (margin : H+8<M) :
    (applyGeos M (numerator M*C)).coeff (6*M)=C.coeff 0 := by
  simp only [numerator,add_mul,apply_add]
  change (_+_+_+_+_+_ : Fin 2)=C.coeff 0
  rw [shift_value C bc margin (Or.inl ⟨rfl,(by decide : 0≤2)⟩),
    shift_value C bc margin (Or.inl ⟨rfl,(by decide : 2≤2)⟩),
    shift_value C bc margin (Or.inr ⟨rfl,(by decide : 0<3),(by decide : 3≤7)⟩),
    shift_value C bc margin (Or.inr ⟨rfl,(by decide : 0<4),(by decide : 4≤7)⟩),
    shift_value C bc margin (Or.inr ⟨rfl,(by decide : 0<5),(by decide : 5≤7)⟩),
    shift_value C bc margin (Or.inr ⟨rfl,(by decide : 0<7),(by decide : 7≤7)⟩)]
  simp [add_zero]

private theorem high_factor (s j : Nat) (F : S) (large : j<s) :
    ((1+X s)*F).coeff j=F.coeff j := by
  rw [add_mul,one_mul]
  change F.coeff j+(X s*F).coeff j=_
  rw [Xcoeff,if_neg (by omega : ¬s≤j),add_zero]

private theorem cutoff_inverse (M : Nat) (F : S) (live : 0<M) :
    (applyGeos M (denominator M*F)).coeff (6*M)=F.coeff (6*M) := by
  have e : applyGeos M (denominator M*F)=((1+X (M*7))*((1+X ((2*M+1)*4))*((1+X ((4*M+3)*2))*F))) := by
    rw [←cancel_geo,←cancel_geo,←cancel_geo]
    dsimp [applyGeos,denominator];ac_rfl
  rw [e,high_factor _ _ _ (by omega),high_factor _ _ _ (by omega),high_factor _ _ _ (by omega)]

/-- The congruence in the saturated odd case forces the numerator of the
quotient to have a nonzero coefficient in degree 6M. -/
theorem saturated_quotient_degree (C F : S) {H M : Nat} (bc : Bounded C H) (unit : C.coeff 0=1)
    (margin : H+8<M) (eq : ∀n,n≤6*M→(denominator M*F).coeff n=(C*numerator M).coeff n) :
    F.coeff (6*M)=1 := by
  let A:=geo M 7*geo (2*M+1) 4*geo (4*M+3) 2
  have mul:=Jets.coefficient_mul_agree A (denominator M*F) (C*numerator M) (6*M) eq
  have E (B : S) : A*B=applyGeos M B := by dsimp [A,applyGeos];ac_rfl
  rw [E,E,mul_comm C,cutoff_inverse M F (by omega),saturated_coefficient C bc margin] at mul
  exact mul.trans unit

/-- The elementary proper-subfield union bound gives exactly the gap
needed at every binary level n≥7. -/
theorem binary_margin {n H : Nat} (large : 7≤n) (union_bound : H≤2^(n/2+1)-2) :
    H+8<2^(n-2)-1 := by
  have ex : n/2+1+1≤n-2 := by omega
  have up:=Nat.pow_le_pow_right ((by decide : 0<2)) ex
  rw [Nat.pow_succ] at up
  have le : 2^4≤2^(n/2+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem saturated_large_impossible (C F : S) {n H d : Nat} (large : 7≤n)
    (union_bound : H≤2^(n/2+1)-2) (bc : Bounded C H) (unit : C.coeff 0=1)
    (small : d<6*(2^(n-2)-1)) (degree : Bounded F d)
    (eq : let M:=2^(n-2)-1
          ∀i,i≤6*M→(denominator M*F).coeff i=(C*numerator M).coeff i) : False := by
  have v:=saturated_quotient_degree C F bc unit (binary_margin large union_bound) eq
  rw [degree _ small] at v
  exact (by decide : (0:Fin 2)≠1) v

end MZV.ThakurBinarySaturation
