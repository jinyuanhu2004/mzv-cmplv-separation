import ThakurGaussModelLeading
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open ValueAlgebra
variable {K : Type u} [CutoffRing K]

/-- Distinguish the finitely many exponent vectors using an auxiliary variable. -/
def tag (q L H d i : Nat) := (q-1)*q^d*L^(H-i)

def tagShift (q L H d r : Nat) := q^(r+1)*L^(H-d+r)*(L-1)

def leadCost (q : Nat) (h : Nat→Nat) : Nat→Nat
  | 0 => 0
  | r+1 => q*leadCost q h r + (q-1)*h r

private local instance : Std.Associative (fun a b : Nat=>a*b) := ⟨Nat.mul_assoc⟩
private local instance : Std.Commutative (fun a b : Nat=>a*b) := ⟨Nat.mul_comm⟩

private theorem tag_cost {q L : Nat} (hq : 1<q) (hL : 1≤L) (H d r : Nat) :
    leadCost q (tagShift q L H d) r+(q-1)*q^r*L^(H-d)=
      (q-1)*q^r*L^(H-d+r) := by
  induction r with
  | zero => simp [leadCost]
  | succ r ih =>
    have e := congrArg (q*·) ih
    dsimp only at e
    rw [Nat.mul_add] at e
    have side : q*((q-1)*q^r*L^(H-d))=(q-1)*q^(r+1)*L^(H-d) := by rw [Nat.pow_succ];ac_rfl
    have old : q*((q-1)*q^r*L^(H-d+r))=(q-1)*q^(r+1)*L^(H-d+r) := by rw [Nat.pow_succ];ac_rfl
    rw [side,old] at e
    let u := (q-1)*q^(r+1)*L^(H-d+r)
    have extra : (q-1)*tagShift q L H d r=u*(L-1) := by unfold u tagShift;ac_rfl
    have future : (q-1)*q^(r+1)*L^(H-d+(r+1))=u+u*(L-1) := by
      rw [show H-d+(r+1)=(H-d+r)+1 by omega,Nat.pow_succ L,←Nat.mul_assoc]
      change u*L=u+u*(L-1)
      rw [Nat.add_comm,←Nat.mul_succ,show (L-1).succ=L by omega]
    rw [leadCost,extra,future];dsimp only [u] at *;omega

theorem tagged_cost {q L H d i : Nat} (hq : 1<q) (hL : 1≤L) (dH : d≤H) (iH : i≤H) :
    tag q L H d (d+(i-d))+leadCost q (tagShift q L H d) (d-i)*q^i=tag q L H d i := by
  by_cases h : i≤d
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero]
    have v := congrArg (· *q^i) (tag_cost hq hL H d (d-i))
    dsimp only at v
    rw [Nat.add_mul] at v
    have id (k : Nat) : (q-1)*q^(d-i)*L^k*q^i=(q-1)*q^d*L^k := by
      rw [show d=d-i+i from (Nat.sub_add_cancel h).symm,Nat.pow_add]
      rw [show d-i+i-i=d-i by omega]
      ac_rfl
    rw [id,id,show H-d+(d-i)=H-i by omega] at v
    unfold tag;omega
  · rw [show d+(i-d)=i by omega,Nat.sub_eq_zero_of_le (by omega : d≤i),leadCost,Nat.zero_mul,Nat.add_zero]

private theorem nonzero_at_order {n : Nat} {s : Series K} (h : HasXOrder s n) : s≠0 :=
  fun e=>h.2 (congrArg (fun t : Series K=>t.coeff n) e)

private theorem lead_order {q : Nat} (hq : 1<q) (one : (1:K)≠0) (hd : DomainLaw K)
    (B : Nat→Series K) (h : Nat→Nat) (hb : ∀i, HasXOrder (B i) (h i)) (r : Nat) :
    HasXOrder (linearLead q B r) (leadCost q h r) := by
  induction r with
  | zero => exact one_order one
  | succ r ih =>
    have old := (Initial.mk ih rfl)
    have c := (old.mul hd (Initial.mk (hb r) rfl)).power one hd (q-1)
    have v := ((c.mul hd old).neg).ord
    rw [Nat.add_mul] at v
    have eq (k : Nat) : k*(q-1)+k=q*k := by rw [←Nat.mul_succ,show (q-1).succ=q by omega,Nat.mul_comm]
    have re : (leadCost q h r*(q-1)+h r*(q-1))+leadCost q h r=leadCost q h (r+1) := by
      rw [leadCost,Nat.mul_comm (q-1) (h r)];have := eq (leadCost q h r);omega
    rw [re] at v;exact v

def taggedB (q L H d i : Nat) : Series (Series K) :=
  monomial (i+1) (monomial (tagShift q L H d i) 1)

def taggedW (q L H d i : Nat) : Series (Series K) :=
  monomial 0 (monomial (tag q L H d (d+i)) 1)

def taggedModel (q L H d N i : Nat) : Series (Series K) :=
  modelCoeff q d N (taggedB q L H d) (taggedW q L H d) i

/-- The two valuations of the model independently record the Gauss
cost and the multiplicities of a monomial in the additive coefficients. -/
theorem tagged_model_initial {q L H d N i : Nat} (hq : 1<q) (hL : 1≤L) (one : (1:K)≠0)
    (hd : DomainLaw K) (dH : d≤H) (iH : i≤H) (valid : i≤d+N) :
    ∃c : Series K, Initial (taggedModel q L H d N i) (slope q d i) c ∧ HasXOrder c (tag q L H d i) := by
  let B := fun j=>monomial (tagShift q L H d j) (1:K)
  let T := fun j=>monomial (tag q L H d (d+j)) (1:K)
  have hb (j : Nat) : HasXOrder (B j) (tagShift q L H d j) := (mono_initial one _).ord
  have ht (j : Nat) : HasXOrder (T j) (tag q L H d (d+j)) := (mono_initial one _).ord
  have v := model_initial hq (ValueAlgebra.seriesOne one) (FieldFrobenius.series_domain hd)
    (taggedB q L H d) (taggedW q L H d) B T (fun j=>mono_initial (nonzero_at_order (hb j)) _)
    (fun j=>mono_initial (nonzero_at_order (ht j)) _) d N i valid
  have c := (Initial.mk (lead_order hq one hd B _ hb (d-i)) rfl).power one hd (q^i)
  have u := ((Initial.mk (ht (i-d)) rfl).mul hd c).ord
  rw [tagged_cost hq hL dH iH] at u
  exact ⟨_,v,u⟩

end MZV.ThakurGauss
