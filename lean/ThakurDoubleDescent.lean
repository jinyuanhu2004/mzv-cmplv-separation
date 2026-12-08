import ThakurHiddenDouble

namespace MZV.Thakur.FrobeniusDescent
open Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
variable {K : Type u} [CutoffRing K]

/-- Normalized conclusion of the comparison at the second interpolation node. -/
def NodeRigidity (A : Alphabet K) (p : Nat) : Prop :=
  ∀ (P : Word) (k c N j h L : Nat),
    let q:=A.elems.length;let Q:=q^(N+1)
    MixedDouble A P (k+1) c → (∃u,h=p^u) → q^(j+1)*h=Q → k+1+h=Q →
    0<L → (q-1)*Q<c → L+(k+1+(P.sum+c))=q^(N+2) → q-1∣k+1+(P.sum+c) →
    P.sum=0 ∧ h=q^N

/-- Descent of the normalized gap identifies the common p-power and the
positive q-power quotient that appear in the exceptional double. -/
theorem gap_quotient {p q f b L n : Nat} (hp : 1<p) (size : q=p^(f+1)) (hq : 1<q)
    (pos : 0<L) (small : L<p^b) (gap : p^(f*b)*L=q^n) :
    ∃ i j,L=p^i ∧ p^b=q^(j+1)*p^i := by
  let S:=p^(f*b)
  have pp : 0<p:=by omega
  have sp : 0<S:=Nat.pow_pos pp
  have sb : S*p^b=q^b:=scale_block size b
  have nb : n<b:= (Nat.pow_lt_pow_iff_right hq).mp (by rw [←gap,←sb];exact Nat.mul_lt_mul_of_pos_left small sp)
  have eq : S*L=p^((f+1)*n):=by rw [gap,size,Nat.pow_mul]
  have le : f*b≤(f+1)*n:=(Nat.pow_le_pow_iff_right hp).mp (eq ▸ Nat.le_mul_of_pos_right S pos)
  let i:=(f+1)*n-f*b
  have si : S*p^i=p^((f+1)*n):=by dsimp [S,i];rw [←Nat.pow_add,Nat.add_sub_of_le le]
  have lp : L=p^i:=Nat.eq_of_mul_eq_mul_left sp (eq.trans si.symm)
  let j:=b-n-1
  have jn : j+1+n=b:=by dsimp[j];omega
  refine ⟨i,j,lp,?_⟩
  apply Nat.eq_of_mul_eq_mul_left sp
  rw [sb,Nat.mul_left_comm,←lp,gap,←Nat.pow_add,jn]

/-- For any common p-power scale, a positive terminal perturbation forces
zero weak-prefix weight and the indicated exceptional index parameters. -/
theorem perturbed_double_parameters (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (rigid : NodeRigidity A p) (P : Word) (b k delta : Nat) :
    let q:=A.elems.length;let e:=q-1;let H:=p^b;let Q:=q^(k+1)*H;let d:=e*delta
    0<delta → P.sum+d<H → e∣P.sum → MixedDouble A P (Q-H) (e*(Q+delta)) →
      P.sum=0 ∧ k=0 ∧ ∃i j,d+p^i=H ∧ H=q^(j+1)*p^i := by
  dsimp only
  let q:=A.elems.length
  let e:=q-1
  let H:=p^b
  let Q:=q^(k+1)*H
  let a:=Q-H
  let d:=e*delta
  let c:=e*(Q+delta)
  let L:=H-(P.sum+d)
  let S:=p^(f*b)
  intro pd tiny divP data
  change P.sum+d<H at tiny
  have qp : 1<q:=by dsimp[q];omega
  have ep : 0<e:=by dsimp[e];omega
  have pp : 0<p:=by have :=hp.1;omega
  have sp : 0<S:=Nat.pow_pos pp
  have dpos : 0<d:=Nat.mul_pos ep pd
  have head : a+H=Q:=Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<q)))
  have gap : 0<L:=by dsimp [L];omega
  have cEq : c=e*Q+d:=Nat.mul_add .. 
  have eq1 : e+1=q:=by dsimp [e];omega
  have eQ : e*Q+Q=q*Q:=by simpa only [Nat.add_mul,Nat.one_mul] using congrArg (·*Q) eq1
  have ord : e*Q<c:=by rw [cEq];omega
  have weight : L+(a+(P.sum+c))=q*Q:=by rw [←eQ,cEq];dsimp [L];omega
  have dv : e∣a+(P.sum+c):=Nat.dvd_add (power_gap_div qp (k+1) H)
    (Nat.dvd_add divP (Nat.dvd_mul_right ..))
  obtain ⟨r,hpow,sc,hd',l,_,w,div⟩:=normalized_mixed one hd hp size hq data rfl head gap (Nat.le_of_lt ord) weight dv
  have sq : S*Q=q^(k+b+1):=by dsimp only [Q];rw [Nat.mul_left_comm,scale_block size b,←Nat.pow_add];congr 1;omega
  have strict : (q-1)*q^(k+b+1)<S*c:=by
    rw [←sq,Nat.mul_left_comm];exact Nat.mul_lt_mul_of_pos_left ord sp
  obtain ⟨zero,hdim⟩:=rigid _ _ _ _ _ _ _ r hpow sc hd' l strict w div
  rw [scaled_sum] at zero
  have pv : P.sum=0:= (Nat.mul_eq_zero.mp zero).resolve_left (Nat.ne_of_gt sp)
  change S*H=q^(k+b) at hdim
  rw [scale_block size b] at hdim
  have kb : k+b≤b:=(Nat.pow_le_pow_iff_right qp).mp (Nat.le_of_eq hdim.symm)
  have ⟨n,pow⟩:=scaled_gap A one hd hp size hq data rfl head gap (Nat.le_of_lt ord) weight dv
  obtain ⟨i,j,li,hj⟩:=gap_quotient hp.1 size qp gap (by dsimp only [L];omega : L<H) pow
  change P.sum=0 ∧ k=0 ∧ ∃i j,d+p^i=H ∧ H=q^(j+1)*p^i
  exact ⟨pv,by omega,i,j,by dsimp only [L] at li;omega,hj⟩

end MZV.Thakur.FrobeniusDescent
