import ThakurBinaryPlaceRelation

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FiniteFieldAverage FieldMoments TerminalLucas BinaryPrime
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T] {E : S→T→Prop}
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

private theorem regular_sum (rel : RingRelation E) (f : Nat→S) (n : Nat)
    (rf : ∀i,i<n→∃v,E (f i) v) : ∃v,E (degreeSum f n) v:=by
  induction n with
  | zero=>exact ⟨0,rel.zero⟩
  | succ n ih=>
    obtain ⟨x,rx⟩:=ih (fun i hi=>rf i (by omega))
    obtain ⟨y,ry⟩:=rf n (by omega)
    exact ⟨x+y,rel.add rx ry⟩

/-- A finite system that becomes lower triangular with unit pivots at a
place has regular solution coefficients whenever its right side is regular.
This also works when the ring at the place has zero divisors. -/
theorem triangular_regular (rel : RingRelation E)
    (units : ∀{a b},E a b→HasUnitInverse b→∃i j,E i j ∧ i*a=1)
    (n : Nat) (M : Nat→Nat→S) (V : Nat→Nat→T) (x : Nat→S)
    (entries : ∀i,i<n→∀j,j<n→E (M i j) (V i j))
    (tri : ∀i j,i<j→j<n→V i j=0)
    (pivots : ∀i,i<n→HasUnitInverse (V i i))
    (sums : ∀i,i<n→∃y,E (degreeSum (fun j=>M i j*x j) n) y) :
    ∀i,i<n→∃y,E (x i) y:=by
  induction n generalizing M V with
  | zero=>intro i hi;omega
  | succ n ih=>
    obtain ⟨inv,vInv,invRel,left⟩:=units (entries n (by omega) n (by omega)) (pivots n (by omega))
    let c:=fun i=> -(M i n*inv)
    let Q:=fun i j=>M i j+c i*M n j
    have rc (i : Nat) (hi:i<n) : E (c i) 0:=by
      have z:=rel.neg (rel.mul (entries i (by omega) n (by omega)) invRel)
      rwa [tri i n hi (by omega),zero_mul,neg_zero] at z
    have qrel (i : Nat) (hi:i<n) (j : Nat) (hj:j<n) : E (Q i j) (V i j):=by
      have h:=rel.add (entries i (by omega) j (by omega)) (rel.mul (rc i hi) (entries n (by omega) j (by omega)))
      rwa [zero_mul,add_zero] at h
    have kill (i : Nat) : Q i n=0:=by
      change M i n+(-(M i n*inv))*M n n=0
      rw [neg_mul,mul_assoc,left,mul_one,add_neg]
    have full (i : Nat) : degreeSum (fun j=>Q i j*x j) (n+1)=
        degreeSum (fun j=>M i j*x j) (n+1)+c i*degreeSum (fun j=>M n j*x j) (n+1):=by
      simp only [Q,add_mul,mul_assoc,ThakurGauss.ds_add,ThakurGauss.ds_times]
    have sums' (i : Nat) (hi:i<n) : ∃v,E (degreeSum (fun j=>Q i j*x j) n) v:=by
      obtain ⟨v,rx⟩:=sums i (by omega)
      obtain ⟨u,ru⟩:=sums n (by omega)
      have ez:=rel.add rx (rel.mul (rc i hi) ru)
      rw [zero_mul,add_zero,←full i,degreeSum,kill,zero_mul,add_zero] at ez
      exact ⟨v,ez⟩
    have small:=ih Q V qrel (fun i j ij jn=>tri i j ij (by omega)) (fun i hi=>pivots i (by omega)) sums'
    intro i hi
    by_cases low:i<n
    · exact small i low
    have eq:i=n:=by omega
    subst i
    obtain ⟨h,rh⟩:=regular_sum rel (fun j=>M n j*x j) n (fun j hj=>by
      obtain ⟨v,rx⟩:=small j hj
      exact ⟨_,rel.mul (entries n (by omega) j (by omega)) rx⟩)
    obtain ⟨z,rz⟩:=sums n (by omega)
    let s:=degreeSum (fun j=>M n j*x j) n
    change E (s+M n n*x n) z at rz
    have sol:=rel.mul invRel (rel.add (rel.neg rh) rz)
    change E (inv*(-s+(s+M n n*x n))) (vInv*(-h+z)) at sol
    rw [←add_assoc,left_neg,zero_add,←mul_assoc,left,one_mul] at sol
    exact ⟨_,sol⟩

open CarlitzInterpolationAmbient ValueAlgebra Joint
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

theorem place_lifts_units {k : Nat} (P : Place K k) (big : 2≤k) {a : R} {b : P.R}
    (ab : P.rel one hd big a b) (ub : HasUnitInverse b) :
    ∃i j,P.rel one hd big i j ∧ i*a=1:=by
  obtain ⟨j,bj⟩:=ub
  have nz:a≠0:=by
    intro z;rw [z] at ab
    have b0:=P.functional one hd big ab (P.laws one hd big).zero
    rw [b0,zero_mul] at bj;exact P.nontrivial bj.symm
  obtain ⟨i,ai⟩:=inverse_exists one hd a nz
  exact ⟨i,j,regular_inverse _ _ ab ai bj,(mul_comm ..).trans ai⟩

end MZV.ThakurVisibility.BinaryPole
