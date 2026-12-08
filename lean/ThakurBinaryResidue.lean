import ThakurBinaryShape
import CarlitzCanonicalMixedGauge

namespace MZV.ThakurVisibility.BinaryResidue
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments Joint FiniteFieldAverage
variable {K : Type u} [CutoffRing K]
private local instance : Std.Associative (fun a b : K=>a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : K=>a*b) := ⟨mul_comm⟩
private local instance : Std.Associative (fun a b : K=>a+b) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun a b : K=>a+b) := ⟨add_comm⟩

def shiftFactor (c : K) (i : Nat) := monomial 0 c+X i

private theorem factor_coeff (c : K) (i : Nat) (F : Series K) (n : Nat) :
    (shiftFactor c i*F).coeff n=c*F.coeff n+(if i≤n then F.coeff (n-i) else 0) := by
  rw [shiftFactor,add_mul]
  change (monomial 0 c*F).coeff n+(X i*F).coeff n=_
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
  congr 1
  simp only [X,monomial_mul_coeff,one_mul]

private theorem bound_factor (c : K) (i : Nat) : Bounded (shiftFactor c i) i := by
  apply bounded_add _ (bounded_X i)
  intro j hj;exact if_neg (by omega)

/-- Product of λ+u^(2^i) for 0≤i<r. -/
def prod (c : K) : Nat→Series K
  | 0=>1
  | r+1=>shiftFactor c (2^r)*prod c r

theorem prod_degree (c : K) (r : Nat) : Bounded (prod c r) (2^r-1) := by
  induction r with
  | zero=>exact bounded_X 0
  | succ r ih=>
    have pos:=Nat.pow_pos (by decide : 0<2) (n:=r)
    have h:=bounded_mul (bound_factor c (2^r)) ih
    simpa only [prod,Nat.pow_succ,show 2^r*2-1=2^r+(2^r-1) by omega] using h

private theorem prod_const (c : K) (r : Nat) : (prod c r).coeff 0=powK c r := by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [prod,factor_coeff,if_neg (Nat.not_le_of_lt (Nat.pow_pos (by decide))),add_zero,ih,powK]

private theorem prod_linear (c : K) (r : Nat) : (prod c (r+1)).coeff 1=powK c r := by
  induction r with
  | zero=>
    rw [prod,factor_coeff];change c*0+(if 1≤1 then (1:K) else 0)=1
    rw [mul_zero,if_pos (by decide),zero_add]
  | succ r ih=>
    have gt : 1<2^(r+1) := by rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=r);omega
    rw [prod,factor_coeff,if_neg (Nat.not_le_of_lt gt),add_zero,ih,powK]

private theorem four_coefficients (L : K) (r : Nat) :
    let m:=2^(r+1)
    let V:=prod L (r+2)
    V.coeff 0=L*(L*powK L r) ∧ V.coeff 1=L*powK L r ∧
    V.coeff m=L*powK L r ∧ V.coeff (m+1)=powK L r := by
  dsimp only
  let m:=2^(r+1)
  have mp : 1<m := by dsimp [m];rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=r);omega
  let V:=prod L (r+1)
  have b : Bounded V (m-1) := prod_degree L (r+1)
  have v0 : V.coeff 0=L*powK L r:=prod_const L (r+1)
  have v1 : V.coeff 1=powK L r:=prod_linear L r
  change (shiftFactor L m*V).coeff 0=_ ∧ (shiftFactor L m*V).coeff 1=_ ∧ 
    (shiftFactor L m*V).coeff m=_ ∧ (shiftFactor L m*V).coeff (m+1)=_
  simp only [factor_coeff,if_neg (by omega : ¬m≤0),if_neg (by omega : ¬m≤1),
    if_pos (Nat.le_refl m),if_pos (by omega : m≤m+1),Nat.sub_self,show m+1-m=1 by omega,
    b m (by omega),b (m+1) (by omega),mul_zero,zero_add,add_zero,v0,v1,
    and_self]

/-- The odd residual coefficient in the binary Eulerian double exclusion,
before any division by a coefficient. -/
theorem obstacle_coefficient (α L β : K) (r : Nat) :
    let m:=2^(r+1)
    let RHS:=shiftFactor α m*(shiftFactor β 1*prod L (r+2))
    RHS.coeff (m+1)=powK L r*((α+L)*(L+β)) := by
  dsimp only
  let m:=2^(r+1)
  have mp : 1<m := by dsimp [m];rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=r);omega
  obtain ⟨v0,v1,vm,vs⟩:=four_coefficients L r
  change (shiftFactor α m*(shiftFactor β 1*prod L (r+2))).coeff (m+1)=_
  simp only [factor_coeff,if_pos (by omega : m≤m+1),if_pos (by omega : 1≤m+1),if_pos (Nat.le_refl 1),
    show m+1-m=1 by omega,Nat.add_sub_cancel,Nat.sub_self,v0,v1,vm,vs,m,
    mul_add,add_mul]
  ac_rfl

/-- For m=2^(r+1), the specialized gauge equation for the putative Eulerian
double (2^(r+3)−1,2^(r+3)+1) has no solution of degree at most m, even
allowing an arbitrary additive constant. The three inequalities are the
consequences of the specialization having degree r+3≥3. -/
theorem no_odd_odd_gauge (one : (1:K)≠0) (dom : DomainLaw K) (α L β : K) (r : Nat)
    (nz : L≠0) (n1 : α+L≠0) (n2 : L+β≠0) (h : Series K) (c : K)
    (bound : Bounded h (2^(r+1))) :
    let m:=2^(r+1)
    spread 2 h+shiftFactor L (2*m)*h≠
      shiftFactor α m*(shiftFactor β 1*prod L (r+2))+monomial 0 c := by
  dsimp only;intro eq
  let m:=2^(r+1)
  have pow : m=2^r*2:=Nat.pow_succ _ _
  have mp : 1<m := by have:=Nat.pow_pos (by decide : 0<2) (n:=r);omega
  have cf:=congrArg (fun F : Series K=>F.coeff (m+1)) eq
  change (spread 2 h).coeff (m+1)+(shiftFactor L (2*m)*h).coeff (m+1)=
    (shiftFactor α m*(shiftFactor β 1*prod L (r+2))).coeff (m+1)+(if m+1=0 then c else 0) at cf
  have zero : (spread 2 h).coeff (m+1)=0 := if_neg (by omega)
  have hn : h.coeff (m+1)=0:=bound _ (Nat.lt_succ_self _)
  rw [zero,factor_coeff,if_neg (by omega : ¬2*m≤m+1),hn,mul_zero,zero_add,zero_add,
    if_neg (by omega : m+1≠0),add_zero,obstacle_coefficient] at cf
  have live (d : Nat) : powK L d≠0 := by
    induction d with
    | zero=>exact one
    | succ d ih=>exact dom _ _ nz ih
  exact dom _ _ (live r) (dom _ _ n1 n2) cf.symm

private theorem original_degree (L : K) {m : Nat} (mp : 0<m) (H R : Series K) (c : K)
    (bh : Bounded H (8*m-1)) (br : Bounded R (3*m))
    (eq : spread 2 H+shiftFactor L (8*m)*H=spread 4 R+monomial 0 c) : Bounded H (4*m) := by
  by_cases z : H=0
  · rw [z];intro i _;rfl
  obtain ⟨t,le,bt,nt⟩:=last_nonzero H _ bh z
  have tB : t≤4*m := by
    by_cases tk:4*m<t
    · let j:=8*m+t
      have sv : (spread 2 H).coeff j=0 := spread_bound H bt _ (by dsimp [j];omega)
      have rv : (spread 4 R).coeff j=0 := spread_bound R br _ (by dsimp [j];omega)
      have c0 : (monomial 0 c).coeff j=0 := if_neg (by dsimp [j];omega)
      have ht:=congrArg (fun T:Series K=>T.coeff j) eq
      change (spread 2 H).coeff j+(shiftFactor L (8*m)*H).coeff j=(spread 4 R).coeff j+(monomial 0 c).coeff j at ht
      rw [sv,rv,c0,factor_coeff,bt j (by dsimp [j];omega),mul_zero,if_pos (by dsimp [j];omega),
        show j-8*m=t by dsimp [j];omega,zero_add,zero_add,add_zero] at ht
      exact False.elim (nt ht)
    · omega
  exact fun i hi=>bt i (by omega)

theorem original_obstacle_of_coefficient (α L β : K) (r : Nat)
    (nz : powK L r*((α+L)*(L+β))≠0) (H : Series K) (c : K)
    (bound : Bounded H (8*2^(r+1)-1)) :
    let m:=2^(r+1)
    let R:=shiftFactor α m*(shiftFactor β 1*prod L (r+2))
    spread 2 H+shiftFactor L (8*m)*H≠spread 4 R+monomial 0 c := by
  let m:=2^(r+1)
  let R:=shiftFactor α m*(shiftFactor β 1*prod L (r+2))
  change spread 2 H+shiftFactor L (8*m)*H≠spread 4 R+monomial 0 c
  intro eq
  have mp : 1<m := by dsimp [m];rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=r);omega
  have shape : m=2^r*2 := Nat.pow_succ _ _
  have br : Bounded R (3*m) := by
    have b:=bounded_mul (bound_factor α m) (bounded_mul (bound_factor β 1) (prod_degree L (r+2)))
    have p : 2^(r+2)=2*m := Nat.pow_succ' ..
    rw [p,show m+(1+(2*m-1))=3*m by omega] at b
    exact b
  have bh:=original_degree L (Nat.zero_lt_of_lt mp) H R c bound br eq
  let j:=2*(m+1)
  have hz : H.coeff j=0 := by
    let i:=8*m+j
    have cf:=congrArg (fun F : Series K=>F.coeff i) eq
    change (spread 2 H).coeff i+(shiftFactor L (8*m)*H).coeff i=(spread 4 R).coeff i+(monomial 0 c).coeff i at cf
    have zero : (spread 2 H).coeff i=0:=spread_bound H bh i (by dsimp [i,j];omega)
    have rs : (spread 4 R).coeff i=0:=if_neg (by dsimp [i,j];omega)
    have c0 : (monomial 0 c).coeff i=0 := by simp [monomial,show i≠0 by dsimp [i,j];omega]
    rw [zero,rs,c0,factor_coeff,
      bh _ (by dsimp [i,j];omega),mul_zero,if_pos (by dsimp [i];omega),
      show i-8*m=j by dsimp [i];omega,zero_add,zero_add,add_zero] at cf
    exact cf
  let i:=4*(m+1)
  have cf:=congrArg (fun F : Series K=>F.coeff i) eq
  change (spread 2 H).coeff i+(shiftFactor L (8*m)*H).coeff i=(spread 4 R).coeff i+(monomial 0 c).coeff i at cf
  have r0 : (spread 4 R).coeff i=R.coeff (m+1) := by simp [i,spread]
  have s0 : (spread 2 H).coeff i=0 := by
    change (if i%2=0 then H.coeff (i/2) else 0)=0
    rw [if_pos (by dsimp [i];omega),show i/2=j by dsimp [i,j];omega,hz]
  have c0 : (monomial 0 c).coeff i=0 := by simp [monomial,show i≠0 by dsimp [i];omega]
  rw [r0,s0,c0,add_zero,
    factor_coeff,bh _ (by dsimp [i];omega),mul_zero,if_neg (by dsimp [i];omega),zero_add,zero_add] at cf
  have coeff : R.coeff (m+1)=powK L r*((α+L)*(L+β)) := obstacle_coefficient .. 
  exact nz (coeff.symm.trans cf.symm)

theorem original_obstacle (one : (1:K)≠0) (dom : DomainLaw K) (α L β : K) (r : Nat)
    (nz : L≠0) (n1 : α+L≠0) (n2 : L+β≠0) (H : Series K) (c : K)
    (bound : Bounded H (8*2^(r+1)-1)) :
    let m:=2^(r+1)
    let R:=shiftFactor α m*(shiftFactor β 1*prod L (r+2))
    spread 2 H+shiftFactor L (8*m)*H≠spread 4 R+monomial 0 c := by
  apply original_obstacle_of_coefficient α L β r _ H c bound
  have live (a : Nat) : powK L a≠0 := by
    induction a with
    | zero=>exact one
    | succ a ih=>exact dom _ _ nz ih
  exact dom _ _ (live r) (dom _ _ n1 n2)

end MZV.ThakurVisibility.BinaryResidue
