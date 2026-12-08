import ThakurBinaryReducedBand

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace CarlitzPellarin ValueAlgebra
variable {R : Type v} [CutoffRing R]
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩

private theorem m_pow (a:R) (m:Nat) : powK (monomial 1 a) m=monomial m (powK a m):=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [powK,ih,mono_mul,Nat.add_comm 1 m];rfl

private theorem ch_series (ch:(1:R)+1=0) : (1:Series R)+1=0:=by
  change (constants.cast 1+constants.cast 1:Series R)=0;rw [←constants.add,ch,constants.zero]

private theorem neg_id (ch:(1:R)+1=0) (x:R) : -x=x:=(neg_unique (twice ch x)).symm

private theorem inverse_low (ch:(1:R)+1=0) (α:R) (S:Series R) (n j:Nat) (lt:j<2^n) :
    (powK (1-monomial 1 α) (2^n)*S).coeff j=S.coeff j:=by
  have t:=iter_sub (binary_frobenius (ch_series ch)) n (1:Series R) (monomial 1 α)
  simp only [iterate_power,pow_one_base,m_pow] at t
  rw [t,sub_mul,one_mul]
  change S.coeff j-(monomial (2^n) _*S).coeff j=S.coeff j
  rw [monomial_mul_coeff,if_neg (by omega),sub_eq_add_neg,neg_zero,add_zero]

/-- The complete high-degree part of the reduced equation determines the
reversal up to its top coefficient, over any binary coefficient ring. -/
theorem reduced_reversal (ch:(1:R)+1=0) (α:R) {d k n:Nat} (npos:0<n) (sum:k+d=2^n)
    (small:2*d<2^n) {S F:Series R} (bound:Bounded S k) (force:Bounded F (2^n-2*d))
    (eq:spread 2 S+powK (nodeFactor 1 α) k*S=F) :
    ∀j,j<2^n→(reverseAt k S).coeff j=S.coeff k*(band α d 0 n).coeff j:=by
  let P:=reverseAt k S
  let B:=1-monomial 1 α
  have rf : reverseFactor 1 α=B:=by
    change (monomial 1 α-1:Series R)=1-monomial 1 α
    simp only [sub_eq_add_neg,neg_id (ch_series ch)];rw [add_comm]
  have rev (j:Nat) (hj:j<2^n): (spread 2 P).coeff j=(powK B k*P).coeff j:=by
    have ix:j≤2*k:=by omega
    have z:=congrArg (fun T:Series R=>T.coeff (2*k-j)) eq
    change (spread 2 S).coeff _+(powK (nodeFactor 1 α) k*S).coeff _=F.coeff _ at z
    rw [force _ (by omega)] at z
    have e:=(neg_unique z).trans (neg_id ch _)
    have left:=(congrArg (fun T:Series R=>T.coeff j) (reverse_spread (by decide:0<2) k S)).symm
    have right:=congrArg (fun T:Series R=>T.coeff j) (powered_rev α S bound k).2
    rw [rf] at right
    change (if j≤k+k then _ else 0)=_ at right
    change (spread 2 P).coeff j=(if j≤2*k then _ else 0) at left
    rw [if_pos ix] at left;rw [if_pos (by omega : j≤k+k),show k+k=2*k by omega] at right
    exact left.trans (e.trans right)
  have direct (j:Nat) (hj:j<2^n):P.coeff j=(powK B d*spread 2 P).coeff j:=by
    calc
      _ = (powK B (2^n)*P).coeff j := (inverse_low ch α P n j hj).symm
      _ = (powK B d*(powK B k*P)).coeff j := by rw [←sum,Nat.add_comm k d,FieldMoments.pow_add,mul_assoc]
      _ = _ := Jets.coefficient_mul_agree _ _ _ j (fun i hi=>(rev i (by omega)).symm)
  let c:=S.coeff k
  let U:=band α d 0 n
  have fixed (j:Nat) (hj:j<2^n):
      (Lift c*U).coeff j=(powK B d*spread 2 (Lift c*U)).coeff j:=by
    calc
      _ = c*(powK B d*spread 2 U).coeff j:=by rw [lift_coeff,band_fixed α d n j npos hj]
      _ = _ := by rw [spread_scale,←lift_coeff,show powK B d*(Lift c*spread 2 U)=Lift c*(powK B d*spread 2 U) by ac_rfl]
  have agree (j:Nat) (hj:j<2^n):P.coeff j=(Lift c*U).coeff j:=by
    induction j using Nat.strongRecOn with
    | ind j ih=>
      by_cases z:j=0
      · subst j;rw [lift_coeff,band_zero,mul_one];simp [P,reverseAt,c]
      · rw [direct j hj,fixed j hj]
        apply Jets.coefficient_mul_agree;intro i hi
        change (if i%2=0 then P.coeff (i/2) else 0)=if i%2=0 then _ else 0
        split
        · apply ih <;> omega
        · rfl
  intro j hj
  exact (agree j hj).trans (lift_coeff c U j)

theorem reduced_full_degree (α:R) {d k n:Nat} (sum:k+d=2^n) (dp:0<d) (small:2*d<2^n)
    {S F:Series R} (bound:Bounded S k) (force:Bounded F (2^n-2*d)) (nz:F≠0)
    (eq:spread 2 S+powK (nodeFactor 1 α) k*S=F) : S.coeff k≠0:=by
  have nonzero : S≠0:=by
    intro z;rw [z,mul_zero,add_zero] at eq
    apply nz;rw [←eq];apply Series.ext;funext i
    change (if i%2=0 then 0 else 0)=(0:R);split <;> rfl
  obtain ⟨r,rk,br,top⟩:=last_nonzero S k bound nonzero
  intro z
  have lt:r<k:=by by_cases e:r=k <;> first | (subst r;contradiction) | omega
  have e:=congrArg (fun Z:Series R=>Z.coeff (r+k)) eq
  change (spread 2 S).coeff (r+k)+(powK (nodeFactor 1 α) k*S).coeff (r+k)=F.coeff (r+k) at e
  rw [spread_bound S br _ (by omega),zero_add,force _ (by omega)] at e
  exact last_power α S br top k e

variable {K : Type u} [CutoffRing K]

/-- A non-dyadic deficit has an exact-degree place where the low-degree
forcing bound is impossible for any nonzero forcing. -/
theorem nondyadic_impossible (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {n d:Nat} (large:3≤n) (dp:0<d) (small:2*d<2^n) (nondyadic:¬∃b,d=2^b) :
    ∃P:Place K n, ∀S F:Series P.R, Bounded S (2^n-d)→Bounded F (2^n-2*d)→F≠0→
      spread 2 S+powK (nodeFactor 1 P.α) (2^n-d)*S≠F:=by
  obtain ⟨P,i,lo,hi,v,unit⟩:=detecting_band A one hd size large dp small nondyadic
  refine ⟨P,fun S F bs bf nz eq=>?_⟩
  have dsum:2^n-d+d=2^n:=by omega
  have top:=reduced_full_degree P.α dsum dp small bs bf nz eq
  have atI:=reduced_reversal P.characteristic P.α (by omega) dsum small bs bf eq i hi
  change (if i≤2^n-d then _ else 0)=_ at atI
  rw [if_neg (by omega)] at atI
  apply top
  calc
    _ = S.coeff (2^n-d)*(((band P.α d 0 n).coeff i)*v):=by rw [unit,mul_one]
    _ = _ := by rw [←mul_assoc,←atI,zero_mul]
end MZV.ThakurVisibility.BinaryPrime
