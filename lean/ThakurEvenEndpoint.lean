import ThakurCanonicalAdjacentFull
import ThakurVisibilityPackets
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts GeneralGrowth Packets

private theorem remove_high_bit {u k:Nat} (lo:2^k≤u) (hi:u<2^(k+1)) (i:Nat):
    digit 2 (u-2^k) i≤digit 2 u i:=by
  let m:=2^k;let r:=u-m
  have eq:u=r+m*1:=by dsimp only [r,m];omega
  have rlt:r<m:=by rw [Nat.pow_succ] at hi;dsimp only [r,m];omega
  by_cases ik:i<k
  · conv=>rhs;rw [eq,ImpurePackets.digit_block (by decide:1<2) k r 1 i rlt,if_pos ik]
    exact Nat.le_refl _
  · have p:m≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
    have rz:u-2^k<2^i:=Nat.lt_of_lt_of_le rlt p
    simp [digit,Nat.div_eq_of_lt rz]

theorem single_trial (j t k a:Nat) (q:Nat) (large:2<q) (a0:0<a) (aM:a<2^(j+1)) (even:q-1∣a)
    (Rlt:2^k<2^(j+1)-a) (Rhi:2^(j+1)-a<2^(k+1))
    (rot:2^k%(q-1)=(2^(j+1)*2^t)%(q-1)) (bound:2^(t+1)≤q) :
    ∃K,admissible 2 q a [K] ∧ a+K<q*2^j := by
  let M:=2^(j+1);let H:=2^j;let V:=2^k;let r:=2^t
  let u:=M-a;let c:=u-V;let K:=c+M*(r-1);let e:=q-1
  have cp:0<c:=by dsimp only [c,u,M,V];omega
  have mp:0<M:=Nat.pow_pos (by decide);have rp:0<r:=Nat.pow_pos (by decide)
  have cM:c<M:=by dsimp only [c,u,M,V];omega
  have eu:u=M-1-(a-1):=by dsimp only [u,M];omega
  have ac:a+K=M*r-V:=by
    have mr:M*(r-1)+M=M*r:=by rw [←Nat.mul_succ,show (r-1).succ=r by omega]
    dsimp only [K,c,u,V,M] at *;omega
  have sumdiv:e∣M*r-V:=by
    have dv:=Nat.mod_add_div V e;have dm:=Nat.mod_add_div (M*r) e
    change V%e=(M*r)%e at rot
    rw [rot] at dv
    have low:V≤M*r:=by have:=Nat.le_mul_of_pos_right M rp;dsimp only [V,M] at *;omega
    have order:V/e≤(M*r)/e:=by by_cases h:(M*r)/e<V/e;have:=Nat.mul_lt_mul_of_pos_left h (show 0<e by dsimp only [e];omega);omega;omega
    refine ⟨(M*r)/e-V/e,?_⟩;rw [Nat.mul_sub];omega
  have kd:e∣K:=by
    have val:=Nat.dvd_sub (ac ▸ sumdiv : e∣a+K) even
    simpa only [Nat.add_sub_cancel_left] using val
  have bits (i:Nat):digit 2 (a-1) i+digit 2 K i<2:=by
    change digit 2 (a-1) i+digit 2 (c+2^(j+1)*(r-1)) i<2
    rw [ImpurePackets.digit_block (by decide:1<2) (j+1) c (r-1) i cM]
    by_cases low:i<j+1
    · rw [if_pos low]
      have d:=remove_high_bit (u:=u) (k:=k) (Nat.le_of_lt Rlt) Rhi i
      change digit 2 c i≤digit 2 u i at d
      have rhs:digit 2 u i=2-1-digit 2 (a-1) i:=by rw [eu,complement_digit (by decide:1<2) (j+1) (by omega) i low]
      rw [rhs] at d
      have dl:digit 2 (a-1) i<2:=Nat.mod_lt _ (by decide);change digit 2 c i≤_ at d;omega
    · have p:M≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
      have lt:a-1<2^i:=by dsimp only [M] at *;omega
      rw [if_neg low,show digit 2 (a-1) i=0 by simp [digit,Nat.div_eq_of_lt lt],Nat.zero_add]
      exact Nat.mod_lt _ (by decide)
  refine ⟨K,⟨⟨by dsimp only [K];omega,kd⟩,bits,trivial⟩,?_⟩
  have top:M*r≤q*H:=by
    have e:M*r=(2*r)*H:=by dsimp only [M,H,r];rw [Nat.pow_succ'];ac_rfl
    rw [e];apply Nat.mul_le_mul_right;simpa only [Nat.pow_succ'] using bound
  have vv:0<V:=Nat.pow_pos (by decide);rw [ac];dsimp only [H] at top;omega

variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
include one hd in
/-- A positive even head below 2H either has first order strictly below
qH, or is a canonical gap 2H−u with 2H=q^k u. -/
theorem even_endpoint_first (A:Alphabet K) {f:Nat} (hp:PrimeBase 2) (size:A.elems.length=2^f) (large:2<A.elems.length)
    (j a:Nat) (pa:0<a) (small:a<2^(j+1)) (ev:A.elems.length-1∣a) :
    degreeOrder A one hd a 1<A.elems.length*2^j ∨
      ∃i k,0<k ∧ 2^(j+1)=A.elems.length^k*2^i ∧ a=2^(j+1)-2^i ∧
        degreeOrder A one hd a 1=(A.elems.length-1)*2^(j+1) := by
  let q:=A.elems.length;let M:=2^(j+1);let u:=M-a;let k:=u.log2;let V:=2^k
  have pu:0<u:=by dsimp only [u,M];omega
  have lv:V≤u:=Nat.log2_self_le (Nat.ne_of_gt pu)
  have uv:u<2^(k+1):=Nat.lt_log2_self
  have q2:2<2^f:=size ▸ large
  have q1:1<q:=by omega
  have lf:0<f:=by by_cases ef:f=0 <;> first | (subst f;contradiction) | omega
  by_cases single:V=u
  · right
    have eu:M=a+V:=by dsimp only [u,M] at *;omega
    have md:M%(q-1)=V%(q-1):=by rw [eu,Nat.add_mod,Nat.mod_eq_zero_of_dvd ev,Nat.zero_add,Nat.mod_mod]
    change 2^(j+1)%(A.elems.length-1)=2^k%(A.elems.length-1) at md
    rw [size,ThakurVisibility.power_residue (by decide:1<2) q2,ThakurVisibility.power_residue (by decide:1<2) q2] at md
    have pp:k<j+1:=by apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp;dsimp only [M,V] at *;omega
    have same:(j+1)%f=k%f:=Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_eq md)) ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_eq md.symm))
    have d1:=Nat.mod_add_div (j+1) f;have d2:=Nat.mod_add_div k f
    rw [same] at d1
    have div:k/f<(j+1)/f:=by by_cases h:(j+1)/f≤k/f;have:=Nat.mul_le_mul_left f h;omega;omega
    let m:=(j+1)/f-k/f
    have ex:f*m+k=j+1:=by dsimp only [m];rw [Nat.mul_sub];omega
    have mv:M=q^m*V:=by change 2^(j+1)=A.elems.length^m*2^k;rw [size,←Nat.pow_mul,←Nat.pow_add,ex]
    have gap:a=M-V:=by omega
    have order:=canonical_order one hd A hp size q1 (B:=M) (g:=V) ⟨k,rfl⟩ ⟨m,mv⟩ (by omega) 1
    refine ⟨k,m,by dsimp only [m];omega,mv,gap,?_⟩;rw [gap,order,Nat.pow_one,Nat.sub_mul,Nat.one_mul]
  · left
    obtain ⟨t,lt,_,unit⟩:=ThakurVisibility.unit_residue (by decide:1<2) q2 (j+1) k
    have bound:2^(t+1)≤q:=by dsimp only [q];rw [size];exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [←size] at unit
    obtain ⟨K0,adm,ord⟩:=single_trial j t k a q large pa small ev (by change V<u;omega) uv unit bound
    obtain ⟨ks,H⟩:=least_from_finite hp.1 pa (field_minimum A hp size q1) ⟨[K0],rfl,adm⟩
    have z:=unique_order (degreeOrder_spec A one hd pa 1) (order_from_least A hp.1 q1 (characteristic_of_prime_power A one hd hp size) one hd pa H)
    rw [z,Nat.one_mul]
    have le:=H.least [K0] rfl adm;change offsetCost 0 ks≤1*K0+0 at le;dsimp only [q] at ord;omega

end MZV.ThakurGauss
