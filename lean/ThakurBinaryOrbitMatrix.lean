import ThakurBinaryPlaceLinear
namespace MZV.ThakurVisibility.BinaryPole
open Thakur Carlitz CutoffRing FieldMoments FiniteFieldAverage CarlitzSubspace Joint BinaryPrime
open TerminalLucas
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]

def orbitRow (N w i : Nat) := min (N*i) (w+i)
def orbitEntry (N w i j : Nat) (U : Series T) :=
  (X (N*j)+X (w+j)*U).coeff (orbitRow N w i)

theorem orbit_upper_zero {N w i j : Nat} (Np : 0<N) (ij : i<j) (U : Series T) :
    orbitEntry N w i j U=0 := by
  let m:=orbitRow N w i
  have u:m≤N*i:=Nat.min_le_left ..;have v:m≤w+i:=Nat.min_le_right ..
  have lt:=Nat.mul_lt_mul_of_pos_left ij Np
  change (if m=N*j then (1:T) else 0)+(monomial (w+j) (1:T)*U).coeff m=0
  rw [if_neg (by omega),monomial_mul_coeff,if_neg (by omega),add_zero]

theorem orbit_diagonal_unit {N w : Nat} (big : 1<N) (nonres : ¬(N-1)∣w)
    (U : Series T) (unit : HasUnitInverse (U.coeff 0)) (i : Nat) : HasUnitInverse (orbitEntry N w i i U) := by
  have eq : N*i=(N-1)*i+i:=by
    calc N*i=(N-1+1)*i:=by rw [show N-1+1=N by omega]
         _=_:=by rw [Nat.add_mul,Nat.one_mul]
  have ne : N*i≠w+i:=fun h=>nonres ⟨i,by omega⟩
  by_cases lo:N*i<w+i
  · change HasUnitInverse ((if min (N*i) (w+i)=N*i then (1:T) else 0)+(monomial (w+i) (1:T)*U).coeff (min (N*i) (w+i)))
    rw [Nat.min_eq_left (Nat.le_of_lt lo),if_pos rfl,monomial_mul_coeff,if_neg (by omega),add_zero];exact ⟨1,mul_one _⟩
  · have less : w+i<N*i:=by omega
    change HasUnitInverse ((if min (N*i) (w+i)=N*i then (1:T) else 0)+(monomial (w+i) (1:T)*U).coeff (min (N*i) (w+i)))
    rw [Nat.min_eq_right (Nat.le_of_lt less),if_neg (by omega),monomial_mul_coeff,if_pos (Nat.le_refl _),Nat.sub_self,one_mul,zero_add];exact unit

/-- Rows of the iterated equation at the orbit point, taken in degrees
min(Ni,w+i), have unit pivots exactly off the resonance (N−1) ∣ w. -/
theorem regular_of_orbit_rows {E:S→T→Prop} (rel : RingRelation E)
    (units : ∀{a b},E a b→HasUnitInverse b→∃i j,E i j ∧ i*a=1) {w N : Nat} (big : 1<N)
    (nonres : ¬(N-1)∣w) (U : Series T) (unit : HasUnitInverse (U.coeff 0))
    (M : Nat→Nat→S) (x : Nat→S) (n : Nat)
    (entries : ∀i,i<n→∀j,j<n→E (M i j) (orbitEntry N w i j U))
    (rhs : ∀i,i<n→∃v,E (degreeSum (fun j=>M i j*x j) n) v) : ∀i,i<n→∃v,E (x i) v:=
  triangular_regular rel units n M (fun i j=>orbitEntry N w i j U) x entries
    (fun _ _ lt _=>orbit_upper_zero (by omega) lt U) (fun i _=>orbit_diagonal_unit big nonres U unit i) rhs

end MZV.ThakurVisibility.BinaryPole
