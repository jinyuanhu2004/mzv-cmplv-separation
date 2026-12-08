import ThakurVisibilityReversal
import ThakurBinaryFinitePlace

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace Reversed PacketCoefficients
variable {K : Type u} [CutoffRing K]

private theorem choose_le {R : Type v} [CutoffRing R] (m : Nat) {F G : Nat→R}
    (same : ∀i,i≤m→F i=G i) : choose m F=choose m G:=by
  induction m generalizing F G with
  | zero=>exact same 0 (by omega)
  | succ m ih=>
    change choose m F-choose m (fun i=>F (i+1))=choose m G-choose m (fun i=>G (i+1))
    rw [ih (fun i hi=>same i (by omega)),ih (fun i hi=>same (i+1) (by omega))]

private theorem fold_le {R : Type v} [CutoffRing R] (m r : Nat) {F G : List Nat→R}
    (same : ∀cs,(∀i∈cs,i≤m)→F cs=G cs) : fold m r F=fold m r G:=by
  induction r generalizing F G with
  | zero=>exact same [] (by simp)
  | succ r ih=>
    apply choose_le;intro d hd;apply ih;intro cs hc;apply same;intro i hi
    rcases List.mem_cons.mp hi with e|h
    · exact e ▸ hd
    · exact hc i h

private theorem theta_cost (cs : List Nat) (m : Nat) (cap:∀i∈cs,i≤m) :
    2*cs.sum≤digitValue 2 cs+m:=by
  cases cs with
  | nil=>simp
  | cons a cs=>
    have :=cap a (List.mem_cons_self ..)
    have :=value_dominates 2 (by omega) cs
    change 2*(a+cs.sum)≤a+2*digitValue 2 cs+m;omega

/-- A z^i coefficient of the truncated product has theta-degree at most (i+d)/2. -/
theorem reversal_degree (d r i : Nat) :
    Bounded ((product (K:=K) 2 1 d 0 r).coeff i) ((i+d)/2):=by
  intro j hj;rw [expand]
  let f (S : Bi K):=(S.coeff i).coeff j
  change f (fold d r _)=0
  rw [fold_map f (by intros;rfl)]
  apply Eq.trans _ (fold_zero (R:=K) d r)
  apply fold_le
  intro cs hc
  have b:=theta_cost cs d hc
  by_cases hit : i=digitValue 2 cs
  · have no : j≠cs.sum:=by omega
    simp [f,bi,monomial,hit,no]
  · simp [f,bi,monomial,hit];rfl

/-- If d has at least two binary digits, the z^(2^n−lowbit(d)) coefficient
is nonzero in the universal reversal polynomial. -/
theorem multidigit_witness (one : (1:K)≠0) (hd : DomainLaw K) (ch : HasCharacteristic 2 K)
    {n d : Nat} (dp:0<d) (small:d<2^n) (nondyadic:¬∃b,d=2^b) :
    ∃i,2^n-d<i ∧ i<2^n ∧ ((product (K:=K) 2 1 d 0 n).coeff i)≠0 ∧
      Bounded ((product (K:=K) 2 1 d 0 n).coeff i) ((i+d)/2) := by
  obtain ⟨a,m,odd,eq⟩:=Leading.prime_part (by decide : 1<2) dp
  let u:=2^a
  have up:0<u:=Nat.pow_pos (by decide)
  have mp:0<m:=by by_cases mz:m=0 <;> first | (subst m;simp_all) | omega
  have big:u<d:=by
    have ge:u≤d:=eq ▸ Nat.le_mul_of_pos_right _ mp
    exact Nat.lt_of_le_of_ne ge (fun h=>nondyadic ⟨a,h.symm⟩)
  have an:a<n:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^a<2^n from Nat.lt_trans big small)
  let r:=n-a
  let i:=u*geometricDigits 2 r
  have eqn:r+a=n:=by dsimp only [r];omega
  have norm : i+u=2^n:=by
    have p := geometricDigits_mul 2 r (by decide)
    change 1*geometricDigits 2 r+1=2^r at p
    rw [Nat.one_mul] at p
    change u*geometricDigits 2 r+u=2^n
    calc
      _ = u*(geometricDigits 2 r+1):=(Nat.mul_succ ..).symm
      _ = _ := by rw [p];dsimp only [u];rw [←Nat.pow_add,Nat.add_comm a r,eqn]
  refine ⟨i,by omega,by omega,?_,reversal_degree d n i⟩
  intro zero
  have rem:=congrArg (fun T : Series K=>T.coeff (u*r)) zero
  change ((product (K:=K) 2 1 d 0 n).coeff i).coeff (u*r)=0 at rem
  rw [eq,factor_frobenius (by decide : 1<2) ch hd,←eqn] at rem
  change ((product (K:=K) 2 u m 0 (r+a)).coeff (u*geometricDigits 2 r)).coeff (u*r)=0 at rem
  rw [witness_coefficient (by decide) up] at rem
  have live:=Jets.scalar_nz (by decide : 1<2) ch odd
  have neg : -(natScalar (K:=K) m)≠0:=fun z=>live (by simpa only [negneg,neg_zero] using congrArg Neg.neg z)
  have nz (j:Nat):powK (-natScalar (K:=K) m) j≠0:=by
    induction j with
    | zero=>exact one
    | succ j ih=>exact hd _ _ neg ih
  exact nz r rem

end MZV.ThakurVisibility.BinaryPrime
