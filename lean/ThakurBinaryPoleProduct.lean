import ThakurBinaryPoleCoefficient
import ThakurTwoNodePeriods

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues PacketCoefficients TerminalLucas
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]
variable {E : S→T→Prop} (rel : RingRelation E)
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun a b:U=>a*b) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun a b:U=>a*b) := ⟨mul_comm⟩

include rel in
theorem map_pow {x : S} {y : T} (e : E x y) (k : Nat) : E (powK x k) (powK y k) := by
  induction k with
  | zero=>exact rel.one
  | succ k ih=>exact rel.mul e ih

include rel in
theorem map_diff {x y : S} {a b : T} (hx : E x a) (hy : E y b) (ch : (1:T)+1=0) : E (x-y) (a+b) := by
  rw [sub_eq_add_neg]
  have h:=rel.add hx (rel.neg hy)
  have e:=congrArg (fun z:T=>z*b) ch
  rw [show -b=b from (neg_unique (by simpa only [add_mul,one_mul,zero_mul] using e : b+b=0)).symm] at h
  exact h

def linearFactors (a y : T) : Nat→T
  | 0=>1
  | j+1=>(a+powK y (2^(j+1)))*linearFactors a y j

def invList (u : Nat→T) : Nat→T
  | 0=>1
  | j+1=>u j*invList u j

def invPowers (u : Nat→T) : Nat→T
  | 0=>1
  | j+1=>u j*powK (invPowers u j) 2

private theorem square_factors (fr : Frobenius T 2) (a y : T) (j : Nat) :
    powK (linearFactors a y j) 2=linearFactors (powK a 2) (powK y 2) j := by
  induction j with
  | zero=>exact pow_one_base _
  | succ j ih=>
    rw [linearFactors,pow_mul,fr.add,ih,linearFactors,pow_iters,pow_iters,Nat.mul_comm (2^(j+1)) 2]

private theorem shift_factors (a y : T) (j : Nat) :
    (a+powK y 2)*linearFactors a (powK y 2) j=linearFactors a y (j+1) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change (a+powK y 2)*((a+powK (powK y 2) (2^(j+1)))*linearFactors a (powK y 2) j)=(a+powK y (2^(j+1+1)))*linearFactors a y (j+1)
    rw [pow_iters,←Nat.pow_succ',←ih];ac_rfl

include rel in
theorem numerator_relation (N : Nodes S 2) (y : S) (a Y : T) (at₀ : E N.t a) (variableY : E y Y)
    (ch : (1:T)+1=0) (fr : Frobenius T 2) (i : Nat) :
    E (numerator 2 N.t y i) (linearFactors (powK a (2^i)) Y i) := by
  induction i with
  | zero=>exact rel.one
  | succ i ih=>
    have cf:=map_diff rel (map_pow rel at₀ (2^(i+1))) (map_pow rel variableY 2) ch
    have out:=rel.mul cf (map_pow rel ih 2)
    rw [square_factors fr,pow_iters,←Nat.pow_succ,shift_factors] at out
    rw [numerator,iterate_power];exact out

include rel in
theorem special_relation (N : Nodes S 2) (y : S) (a Y : T) (at₀ : E N.t a) (variableY : E y Y)
    (ch : (1:T)+1=0) (u : Nat→T) {j : Nat} (lo : ∀i,i<j→E (N.inv i) (u i)) :
    E (specialPolynomial N j y) (linearFactors a Y j*invList u j) := by
  have prod (i : Nat) : E (CarlitzPellarin.product 2 (powK y 2) N.t i) (linearFactors a Y i) := by
    induction i with
    | zero=>exact rel.one
    | succ i ih=>
      rw [CarlitzPellarin.product,iterate_power,pow_iters,←Nat.pow_succ',linearFactors]
      exact rel.mul (map_diff rel at₀ (map_pow rel variableY (2^(i+1))) ch) ih
  have inv (i : Nat) (small:i≤j) : E (invL N i) (invList u i) := by
    induction i with
    | zero=>exact rel.one
    | succ i ih=>
      have n:=rel.neg (lo i (by omega))
      have e:=congrArg (fun z:T=>z*(u i)) ch
      rw [show -(u i)=u i from (neg_unique (by simpa only [add_mul,one_mul,zero_mul] using e : u i+u i=0)).symm] at n
      exact rel.mul n (ih (by omega))
  exact rel.mul (prod j) (inv j (Nat.le_refl _))

include rel in
theorem invD_relation (N : Nodes S 2) (u : Nat→T) (j : Nat) (lo : ∀i,i<j→E (N.inv i) (u i)) :
    E (invD N j) (invPowers u j) := by
  induction j with
  | zero=>exact rel.one
  | succ j ih=>exact rel.mul (lo _ (by omega)) (map_pow rel (ih (fun i hi=>lo i (by omega))) 2)

def poleScale (u : Nat→T) (j : Nat) := invList u j*powK (invPowers u j) 2*powK (u 0) 2

include rel in
/-- The exact simple-pole residue of the actual binary forcing polynomial. The
bracket multiplying the numerator is the sole denominator that vanishes. -/
theorem forcing_residue (N : Nodes S 2) (y : S) (a Y : T) (at₀ : E N.t a) (variableY : E y Y)
    (ch : (1:T)+1=0) (fr : Frobenius T 2) (u : Nat→T) {j : Nat} (large : 2≤j)
    (lo : ∀i,i<j→E (N.inv i) (u i)) (orbit : powK a (2^(j+1))=a) :
    E (bracket 2 N.t (j+1)*(specialPolynomial N j y*cutoffCoeff N y (2^(j+1)+1)))
      (poleScale u j*((a+powK Y (2^(j+1)))*(powK a 4+powK Y 4)*powK (linearFactors a Y j) 2)) := by
  let B:=bracket 2 N.t (j+1)
  have zb:E B 0:=by
    have h:=map_diff rel (map_pow rel at₀ (2^(j+1))) at₀ ch
    rw [orbit,show a+a=0 by have e:=congrArg (fun z:T=>z*a) ch;simpa only [add_mul,one_mul,zero_mul] using e] at h
    change E (iterate 2 N.t (j+1)-N.t) 0;rw [iterate_power];exact h
  have low (i : Nat) (p:0<i) (s:i<j+1) : ∃z,E (g N y i) z:=
    ⟨_,rel.mul (invD_relation rel N u i (fun k hk=>lo k (by omega))) (numerator_relation rel N y a Y at₀ variableY ch fr i)⟩
  have g1:E (g N y 1) (u 0*(powK a 2+powK Y 2)) := by
    have h:=rel.mul (invD_relation rel N u 1 (fun k hk=>lo k (by omega))) (numerator_relation rel N y a Y at₀ variableY ch fr 1)
    simpa only [g,invPowers,pow_one_base,mul_one,linearFactors,Nat.pow_one] using h
  let target:=powK (invPowers u j) 2*linearFactors a Y (j+1)
  have high:E (B*g N y (j+1)) target:=by
    have h:=rel.mul (map_pow rel (invD_relation rel N u j lo) 2) (numerator_relation rel N y a Y at₀ variableY ch fr (j+1))
    rw [orbit] at h
    have unit:B*N.inv j=1:=N.unit j
    have id:B*g N y (j+1)=powK (invD N j) 2*numerator 2 N.t y (j+1):=by
      rw [g,invD];calc _=(B*N.inv j)*(powK (invD N j) 2*numerator 2 N.t y (j+1)) := by ac_rfl
                        _=_ := by rw [unit,one_mul]
    rw [id];exact h
  have c:=cutoff_simple_pole rel N y B j large ch zb low _ _ g1 high
  have h:=rel.mul (special_relation rel N y a Y at₀ variableY ch u lo) c
  change E (B*(specialPolynomial N j y*cutoffCoeff N y (2^(j+1)+1))) _
  rw [show B*(specialPolynomial N j y*cutoffCoeff N y (2^(j+1)+1))=specialPolynomial N j y*(B*cutoffCoeff N y (2^(j+1)+1)) by ac_rfl]
  have sq (x:T): x*x=powK x 2:=by change _=x*(x*1);rw [mul_one]
  have vv:powK (u 0*(powK a 2+powK Y 2)) 2=powK (u 0) 2*(powK a 4+powK Y 4):=by
    rw [pow_mul,fr.add,pow_iters,pow_iters]
  rw [sq (u 0*(powK a 2+powK Y 2)),vv] at h
  dsimp only [target] at h
  rw [show linearFactors a Y (j+1)=(a+powK Y (2^(j+1)))*linearFactors a Y j from rfl] at h
  dsimp only [poleScale]
  rw [←sq (linearFactors a Y j)]
  refine Eq.mp ?_ h
  congr 1;ac_rfl

end MZV.ThakurVisibility.BinaryPole
