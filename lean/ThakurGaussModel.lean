import ThakurGaussBaseline
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a*b) := ⟨mul_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a*b) := ⟨mul_comm⟩

theorem linear_kernel {q : Nat} (F : Frobenius R q) (b : Nat→R) (d : Nat) (z : R) :
    linear q (kernelCoeff q b d) z (d+1)=kernel q b d z := by
  induction d with
  | zero => change 0+1*z=z;rw [zero_add,one_mul]
  | succ d ih =>
    let c := powK (kernel q b d (b d)) (q-1)
    have same (i : Nat) : kernelCoeff q b (d+1) i=raised q (kernelCoeff q b d) i-c*kernelCoeff q b d i := by
      cases i with
      | zero => rw [raised,sub_eq_add_neg,zero_add];rfl
      | succ i => rfl
    rw [linear_congr _ _ _ _ _ (fun i _=>same i),linear_sub,linear_raised F,←linear_mul,ih]
    change _-c*(linear q (kernelCoeff q b d) z (d+1)+kernelCoeff q b d (d+1)*_) = _
    rw [coefficient_above _ F.size _ _ _ (by omega),zero_mul,add_zero,ih];rfl

def raiseBy (q h : Nat) (g : Nat→R) (i : Nat) := if h≤i then iterate q (g (i-h)) h else 0

theorem raiseBy_succ {q : Nat} (hq : 1<q) (h : Nat) (g : Nat→R) : raiseBy q (h+1) g=raised q (raiseBy q h g) := by
  funext i;cases i with
  | zero => simp [raiseBy,raised]
  | succ i =>
    by_cases le : h≤i
    · simp [raiseBy,raised,le,iterate,Nat.succ_le_succ le]
    · simp [raiseBy,raised,le,show ¬h+1≤i+1 by omega,pow_zero_base (by omega : 0<q)]

theorem linear_raiseBy {q : Nat} (F : Frobenius R q) (h : Nat) (g : Nat→R) (z : R) (N : Nat) :
    linear q (raiseBy q h g) z (N+h)=iterate q (linear q g z N) h := by
  induction h with
  | zero => change linear q _ z N=linear q g z N
            apply linear_congr;intro i _;simp [raiseBy,iterate]
  | succ h ih =>
    rw [raiseBy_succ F.size,show N+(h+1)=(N+h)+1 by omega,linear_raised F,ih];rfl

/-- Coefficients of an integral additive polynomial factoring through
the space of the first d directions of b. -/
def modelCoeff (q d N : Nat) (b W : Nat→R) (i : Nat) :=
  degreeSum (fun h => W h*raiseBy q h (kernelCoeff q b d) i) (N+1)

private theorem linear_extend (q : Nat) (g : Nat→R) (z : R) (a b : Nat) (ab : a≤b) (tr : ∀i,a≤i →g i=0) :
    linear q g z b=linear q g z a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases eq : b+1=a
    · rw [eq]
    · change linear q g z b+g b*_=_
      rw [tr b (by omega),zero_mul,add_zero,ih (by omega)]

private theorem linear_sum (q : Nat) (h : Nat→Nat→R) (z : R) (M N : Nat) :
    linear q (fun i=>degreeSum (fun j=>h j i) M) z N=degreeSum (fun j=>linear q (h j) z N) M := by
  induction M with
  | zero =>
    change degreeSum (fun i=>0*iterate q z i) N=0;simp only [zero_mul,ds_zero]
  | succ M ih =>
    have hAdd (a b : Nat→R) : linear q (fun i=>a i+b i) z N=linear q a z N+linear q b z N := by
      simp only [linear,add_mul,ds_add]
    change linear q (fun i=>degreeSum (fun j=>h j i) M+h M i) z N=_
    rw [hAdd,ih];rfl

theorem model_expansion {q : Nat} (F : Frobenius R q) (b W : Nat→R) (d N : Nat) (z : R) :
    linear q (modelCoeff q d N b W) z (d+N+1)=linear q W (kernel q b d z) (N+1) := by
  unfold modelCoeff;rw [linear_sum]
  apply degree_eq;intro j jn
  rw [←linear_mul]
  congr 1
  rw [linear_extend q _ z (d+1+j) (d+N+1) (by omega) (by
    intro i hi
    rw [raiseBy,if_pos (by omega),coefficient_above q F.size b d _ (by omega)]
    rw [iterate_power,pow_zero_base (Nat.pow_pos (by have h := F.size;omega))]),
    linear_raiseBy F,linear_kernel F]

end MZV.ThakurGauss
