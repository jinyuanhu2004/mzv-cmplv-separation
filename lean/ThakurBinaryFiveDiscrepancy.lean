import ThakurBinaryFiveCoefficient
import ThakurBinaryAdjacentCost
import ThakurBinaryUnequalStairs

namespace MZV.ThakurGauss.BinaryFive
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical ValueAlgebra WordCuts OrdinaryGauge ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K]

private theorem erase_gap (k : Nat) (F:Series K) (n : Nat) (lo:n<k) :
    (F*reciprocalGap k).coeff n=F.coeff n:=by
  have eq:(F*reciprocalGap k).coeff n=(F*1).coeff n:=by
    change sumBelow (n+1) (fun i=>F.coeff i.val*(reciprocalGap (K:=K) k).coeff (n-i.val))=sumBelow (n+1) (fun i=>F.coeff i.val*(1:Series K).coeff (n-i.val))
    apply congrArg (sumBelow _);funext i;congr 1
    change (if k∣n-i.val then (1:K) else 0)=(if n-i.val=0 then 1 else 0)
    by_cases z:n-i.val=0
    · rw [z,if_pos (Nat.dvd_zero _),if_pos rfl]
    · rw [if_neg z,if_neg (fun d=>by have:=Nat.le_of_dvd (show 0<n-i.val by omega) d;omega)]
  rwa [mul_one] at eq

theorem five_low {J n:Nat} (lo:n<8*J) : (fiveCoefficient (K:=K) J).coeff n=
    (if n=0 then 1 else 0)+(if n=2*J then 1 else 0)+(if n=3*J then 1 else 0)+(if n=5*J then 1 else 0):=by
  rw [fiveCoefficient,erase_gap _ _ _ lo];rfl

theorem five_vs_canonical (one:(1:K)≠0) {J g:Nat} (jp:0<J) (less:2*J<8*J-g):
    (fiveCoefficient (K:=K) J).coeff (2*J)≠(reciprocalGap (8*J-g)).coeff (2*J):=by
  rw [five_low (by omega),if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),zero_add,add_zero,add_zero]
  change (1:K)≠(if 8*J-g∣2*J then 1 else 0)
  rw [if_neg (fun h=>by have:=Nat.le_of_dvd (by omega:0<2*J) h;omega)];exact one

theorem five_vs_small_exceptional (one:(1:K)≠0) {J g:Nat} (jp:0<J) (small:g<J):
    (fiveCoefficient (K:=K) J).coeff (3*J)≠(exceptionalCoefficient (4*J) (2*J) (8*J) g).coeff (3*J):=by
  rw [five_low (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl,if_neg (by omega),zero_add,zero_add,add_zero]
  rw [exceptional_low (by omega: g<2*J) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    if_neg (by omega),if_neg (by omega),sub_eq_add_neg,neg_zero,add_zero];exact one

theorem five_vs_equal_exceptional (one:(1:K)≠0) {J:Nat} (jp:0<J) :
    (fiveCoefficient (K:=K) J).coeff (6*J)≠(exceptionalCoefficient (4*J) (2*J) (8*J) J).coeff (6*J):=by
  rw [five_low (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [add_zero];unfold exceptionalCoefficient
  rw [←mul_assoc,erase_gap _ _ _ (by omega),sub_mul,one_mul,show 4*J-2*J=2*J by omega,
    show 4*J-J=3*J by omega]
  change (0:K)≠(reciprocalGap (3*J)).coeff (6*J)-(Carlitz.Analytic.X (K:=K) (2*J)*reciprocalGap (3*J)).coeff (6*J)
  rw [Carlitz.Analytic.Xcoeff,if_pos (by omega),show 6*J-2*J=4*J by omega]
  change (0:K)≠(if 3*J∣6*J then 1 else 0)-(if 3*J∣4*J then 1 else 0)
  have nd:¬3*J∣4*J:=by
    rintro ⟨k,e⟩
    have h:4=3*k:=Nat.eq_of_mul_eq_mul_left jp (by rw [Nat.mul_comm J 4,Nat.mul_comm J (3*k),Nat.mul_right_comm];exact e)
    omega
  rw [if_pos (show 3*J∣6*J from ⟨2,by omega⟩),if_neg nd,sub_eq_add_neg,neg_zero,add_zero]
  exact Ne.symm one

theorem equal_cost_two {a b:Nat} (pa:0<a) (pb:0<b) (e:cost a 2=cost b 2):next a=next b:=by
  have low:lowExp (next a)=lowExp (next b):=(cost_lowbit pa 1).symm.trans ((congrArg lowExp e).trans (cost_lowbit pb 1))
  change 0+next a+(next a+2^lowExp (next a))=0+next b+(next b+2^lowExp (next b)) at e
  rw [low] at e;omega

theorem equal_heads_above {a b i:Nat} (pa:0<a) (sum:a+2^i=b) (eq:next a=next b) :
    2*2^i<next a ∧ 2*2^i<next b:=by
  have p:=Nat.pow_pos (by decide:0<2) (n:=i)
  have grow:=after_step b 0;change b<next b at grow
  cases Nat.lt_trichotomy a (2^i) with
  | inl lo=>have low:=next_le_dyadic pa lo;omega
  | inr rest=>rcases rest with id|hi
              · rw [id,next_dyadic] at eq;rw [Nat.pow_succ'] at eq;omega
              · omega

theorem same_depth_stairs (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {P I J : Word} (len:I.length=J.length) (rel:Linked (zeta A) (P++I) (P++J)):stairs I=stairs J:=by
  have grow:=SheatsExchange.degree_growth A prime_two (f:=1) size (by omega) one hd
  have o:=zeta_order A one hd grow _ rel.1 rel.2.2.1
  have p:=zeta_order A one hd grow _ rel.2.1 rel.2.2.2.1
  rw [stairs_real A one hd size rel.2.2.1] at o
  rw [stairs_real A one hd size rel.2.2.2.1] at p
  have same:stairs (P++I)=stairs (P++J):=by
    rcases rel.2.2.2.2 with ⟨_,nz,eq⟩|⟨_,nz,eq⟩
    · exact order_eq_of_scaled hd nz o p eq
    · exact (order_eq_of_scaled hd nz p o eq).symm
  have drop (U:Word) : stairs (U++I)=stairs (U++J)→stairs I=stairs J:=by
    induction U with
    | nil=>exact id
    | cons x U ih=>
      intro eq;change cost x (U++I).length+stairs (U++I)=cost x (U++J).length+stairs (U++J) at eq
      rw [List.length_append,List.length_append,len] at eq
      exact ih (Nat.add_left_cancel eq)
  exact drop P same
end MZV.ThakurGauss.BinaryFive
