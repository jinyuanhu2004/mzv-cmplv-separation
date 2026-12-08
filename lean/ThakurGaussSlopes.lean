import ThakurGaussPolynomials
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
variable {K : Type u} [CutoffRing K]

/-- An order together with its nonzero leading scalar. -/
structure Initial (x : Series K) (n : Nat) (c : K) : Prop where
  ord : HasXOrder x n
  lead : x.coeff n=c

namespace Initial
variable {x y : Series K} {a b : K} {m n : Nat}
theorem one (nontrivial : (1:K)≠0) : Initial (1:Series K) 0 1 := ⟨one_order nontrivial,rfl⟩
theorem mul (dom : DomainLaw K) (h : Initial x m a) (j : Initial y n b) : Initial (x*y) (m+n) (a*b) :=
  ⟨hasXOrder_mul dom h.ord j.ord,(mul_coeff_at_orders h.ord j.ord).2.trans (by rw [h.lead,j.lead])⟩
theorem power (nz : (1:K)≠0) (dom : DomainLaw K) (h : Initial x m a) (k : Nat) :
    Initial (powK x k) (m*k) (powK a k) := by
  induction k with
  | zero => exact one nz
  | succ k ih => rw [Nat.mul_succ,Nat.add_comm (m*k) m];exact mul dom h ih

theorem neg (h : Initial x n a) : Initial (-x) n (-a) := by
  refine ⟨⟨fun i v=>by change -x.coeff i=0;rw [h.ord.1 _ v,neg_zero],?_⟩,
    congrArg Neg.neg h.lead⟩
  intro e
  have t := congrArg Neg.neg e
  change - -x.coeff n= -(0:K) at t
  exact h.ord.2 (by simpa only [negneg,neg_zero] using t)

theorem sub_dom (h : Initial x m a) (z : ∀i,i≤m → y.coeff i=0) :
    Initial (x-y) m a := by
  have lo (i : Nat) (hi : i≤m) : (-y).coeff i=0 := by change -y.coeff i=0;rw [z i hi,neg_zero]
  rw [sub_eq_add_neg]
  exact ⟨hasXOrder_add_of_zero_through h.ord lo,(show x.coeff m+(-y).coeff m=a by rw [lo _ (Nat.le_refl _),add_zero,h.lead])⟩

theorem dom_sub (h : Initial y m b) (z : ∀i,i≤m → x.coeff i=0) :
    Initial (x-y) m (-b) := by
  have neg := h.neg
  rw [sub_eq_add_neg,add_comm]
  exact ⟨hasXOrder_add_of_zero_through neg.ord z,
    (show (-y).coeff m+x.coeff m= -b by rw [z _ (Nat.le_refl _),add_zero,neg.lead])⟩
end Initial

def linearLead (q : Nat) (B : Nat→K) : Nat→ K
  | 0 => 1
  | d+1 => -(powK (linearLead q B d*B d) (q-1)*linearLead q B d)

theorem small_initial {q : Nat} (hq : 1<q) (one : (1:K)≠0) (dom : DomainLaw K)
    (b : Nat→Series K) (B : Nat→K) (orig : ∀i,Initial (b i) (i+1) (B i))
    (d : Nat) (y : Series K) (v : Nat) (c : K) (near : d<v) (hy : Initial y v c) :
    Initial (kernel q b d y) (gamma q d+v) (linearLead q B d*c) := by
  induction d generalizing y v c with
  | zero => simpa [kernel,gamma,linearLead,one_mul] using hy
  | succ d ih =>
    have iy := ih y v c (by omega) hy
    have ib := ih (b d) (d+1) (B d) (by omega) (orig d)
    have L := iy.power one dom q
    have R := (ib.power one dom (q-1)).mul dom iy
    have add0 (A : Nat) : (q-1)*A+A=q*A := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
    have rel : (gamma q d+(d+1))*(q-1)+(gamma q d+v)=gamma q (d+1)+v := by
      rw [gamma,Nat.add_mul,Nat.mul_comm (d+1),Nat.mul_comm (gamma q d) (q-1)];have := add0 (gamma q d);omega
    have lt : (gamma q d+(d+1))*(q-1)+(gamma q d+v)<(gamma q d+v)*q := by
      have id : (gamma q d+v)*q=(gamma q d+v)*(q-1)+(gamma q d+v) := by rw [←Nat.mul_succ,show (q-1).succ=q by omega]
      have gr := Nat.mul_lt_mul_of_pos_right near (by omega : 0<q-1)
      rw [id,Nat.add_mul (gamma q d) (d+1),Nat.add_mul (gamma q d) v];omega
    have z := R.dom_sub (fun i il=>L.ord.1 i (by omega))
    rw [rel] at z
    change Initial _ _ (-(powK (linearLead q B d*B d) (q-1)*linearLead q B d)*c)
    rw [neg_mul,mul_assoc];exact z

/-- Profile of the coefficients of the monic additive subspace polynomial. -/
def slope (q d i : Nat) := q^i*gamma q (d-i)
def kernelCoeff (q : Nat) (b : Nat→K) : Nat → Nat → K
  | 0,i => if i=0 then 1 else 0
  | d+1,0 => -(powK (kernel q b d (b d)) (q-1)*kernelCoeff q b d 0)
  | d+1,i+1 => powK (kernelCoeff q b d i) q-
      powK (kernel q b d (b d)) (q-1)*kernelCoeff q b d (i+1)

theorem coefficient_above (q : Nat) (hq : 1<q) (b : Nat→K) (d i : Nat) (hi : d<i) :
    kernelCoeff q b d i=0 := by
  induction d generalizing i with
  | zero => exact if_neg (by omega)
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i => rw [kernelCoeff,ih i (by omega),ih (i+1) (by omega),pow_zero_base (by omega),
                    mul_zero,sub_eq_add_neg,neg_zero,add_zero]

theorem slope_step {q : Nat} (hq : 1<q) (d i : Nat) (id : i<d) :
    slope q d (i+1)+(q-1)*(gamma q d+(d+1)) >
      slope q (d+1) (i+1) := by
  have jump (n : Nat) : gamma q (n+1)=gamma q n+(q^(n+1)-1) := by
    have a := gamma_ellDegree hq (n+1)
    have b := gamma_ellDegree hq n
    change _=q^(n+1)+ellDegree q n at a
    have hh := Nat.pow_pos (n:=n+1) (by omega : 0<q);omega
  have cb : (q-1)*(gamma q d+(d+1))=q^(d+1)-1 := by
    have h := CarlitzInterpolation.ell_cost hq d
    rw [←gamma_ellDegree hq d,Nat.pow_succ'] at *
    rw [show gamma q d+(d+1)=(gamma q d+d)+1 by omega,Nat.mul_succ]
    omega
  rw [cb,slope,slope,Nat.succ_sub_succ,show d-i=(d-(i+1))+1 by omega,jump,Nat.mul_add]
  let u := q^(i+1)
  let v := q^(d-(i+1)+1)
  have up : 1<u := Nat.lt_of_lt_of_le hq (by simpa [u] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤i+1 by omega))
  have vp : 0<v := Nat.pow_pos (by omega)
  have vv : u*v=q^(d+1) := by dsimp [u,v];rw [←Nat.pow_add];congr 1;omega
  have sep : u*(v-1)+u=u*v := by rw [←Nat.mul_succ,show (v-1).succ=v by omega]
  change _+(q^(d+1)-1)>_+u*(v-1)
  omega

theorem coefficient_initial {q : Nat} (hq : 1<q) (one : (1:K)≠0) (dom : DomainLaw K)
    (b : Nat→Series K) (B : Nat→K) (orig : ∀i,Initial (b i) (i+1) (B i))
    (d i : Nat) (di : i≤d) :
    Initial (kernelCoeff q b d i) (slope q d i) (powK (linearLead q B (d-i)) (q^i)) := by
  induction d generalizing i with
  | zero =>
    have zi : i=0 := by omega
    subst i;simp [kernelCoeff,slope,gamma,linearLead,powK,mul_one,Initial.one one]
  | succ d ih =>
    cases i with
    | zero =>
      have old := ih 0 (by omega)
      simp [slope,powK,mul_one] at old
      have next := small_initial hq one dom b B orig d (b d) (d+1) (B d) (by omega) (orig d)
      have h := ((next.power one dom (q-1)).mul dom old).neg
      have add0 : (q-1)*gamma q d+gamma q d=q*gamma q d := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
      have rel : (gamma q d+(d+1))*(q-1)+gamma q d=gamma q (d+1) := by
        rw [gamma,Nat.add_mul,Nat.mul_comm (d+1),Nat.mul_comm (gamma q d) (q-1)];omega
      simpa [kernelCoeff,slope,powK,mul_one,linearLead,rel] using h
    | succ i =>
      have prev := ih i (by omega)
      have old := prev.power one dom q
      rw [pow_iters,←Nat.pow_succ] at old
      have se : slope q d i*q=slope q (d+1) (i+1) := by
        simp only [slope,Nat.pow_succ,Nat.succ_sub_succ];ac_rfl
      rw [se] at old
      change Initial (_-_) _ _
      rw [Nat.succ_sub_succ]
      apply old.sub_dom
      by_cases eq : i=d
      · subst i;rw [coefficient_above q hq b d (d+1) (by omega),mul_zero]
        exact fun _ _=>rfl
      · have other := ih (i+1) (by omega)
        have os := (small_initial hq one dom b B orig d (b d) (d+1) (B d) (by omega) (orig d)).power one dom (q-1)
        have big := (os.mul dom other).ord
        have gap := slope_step hq d i (by omega)
        rw [Nat.mul_comm (q-1),Nat.add_comm] at gap
        exact fun j hj=>big.1 j (by omega)

end MZV.ThakurGauss
