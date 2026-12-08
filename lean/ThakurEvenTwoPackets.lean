import ThakurEvenEndpoint
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts GeneralGrowth Packets

private theorem half_disjoint {a b:Nat} (bits:∀i,digit 2 a i+digit 2 b i<2) :
    ∀i,digit 2 (a/2) i+digit 2 (b/2) i<2:=by
  intro i;simpa only [←next_digit] using bits (i+1)

/-- If x and n are disjoint and 2x+1+n is a multiple of 2^k, x is
a multiple of 2^k. Reading the low bit forces n odd, then x even. -/
private theorem odd_carry {x n:Nat} (k L:Nat) (eq:2*x+1+n=2^k*L)
    (bits:∀i,digit 2 x i+digit 2 n i<2):2^k∣x:=by
  induction k generalizing x n with
  | zero=>exact Nat.one_dvd _
  | succ k ih=>
    have db:=bits 0;simp only [digit,Nat.pow_zero,Nat.div_one] at db
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    have xx:x=2*(x/2):=by omega
    have nn:n=2*(n/2)+1:=by omega
    have iq:2*(x/2)+1+n/2=2^k*L:=by omega
    obtain ⟨w,hw⟩:=ih iq (half_disjoint bits)
    exact ⟨w,by rw [xx,hw,Nat.pow_succ',Nat.mul_assoc]⟩

/-- The residue of z modulo 2^k is zero or a single binary digit
whenever its predecessor fits together with n and 2^k divides 2z+n. -/
theorem residue_single_bit {z n:Nat} (k L:Nat) (eq:2*z+n=2^k*L)
    (bits:∀i,digit 2 (z-1) i+digit 2 n i<2):
    ∃M,z=2^k*M ∨ ∃i,i<k ∧ z=2^k*M+2^i:=by
  induction k generalizing z n with
  | zero=>exact ⟨z,Or.inl (Nat.one_mul z).symm⟩
  | succ k ih=>
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    have nn:n=2*(n/2):=by omega
    have half:=half_disjoint bits
    by_cases even:z%2=0
    · have zz:z=2*(z/2):=by omega
      have pr:(z-1)/2=z/2-1:=by omega
      rw [pr] at half
      have iq:2*(z/2)+n/2=2^k*L:=by omega
      obtain ⟨M,div|⟨i,ik,add⟩⟩:=ih iq half
      · refine ⟨M,Or.inl ?_⟩;rw [zz,div,Nat.pow_succ',Nat.mul_assoc]
      · refine ⟨M,Or.inr ⟨i+1,by omega,?_⟩⟩;rw [zz,add,Nat.mul_add,Nat.pow_succ' (n:=i),Nat.pow_succ' (n:=k),Nat.mul_assoc]
    · have zz:z=2*(z/2)+1:=by omega
      have pr:(z-1)/2=z/2:=by omega
      rw [pr] at half
      have iq:2*(z/2)+1+n/2=2^k*L:=by omega
      obtain ⟨M,div⟩:=odd_carry k L iq half
      refine ⟨M,Or.inr ⟨0,by omega,?_⟩⟩;rw [zz,div,Nat.pow_succ',Nat.mul_assoc,Nat.pow_zero]

private theorem swap_slots {p q a x y:Nat} (hp:1<p) (pa:0<a)
    (adm:admissible p q a [x,y]):admissible p q a [y,x]:=by
  rw [admissible_iff_budget hp q a pa] at adm ⊢
  refine ⟨fun j h=>adm.1 j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;exact h.symm),fun i=>?_⟩
  have h:=adm.2 i;change digit p (a-1) i+(digit p y i+(digit p x i+0))<p
  change digit p (a-1) i+(digit p x i+(digit p y i+0))<p at h;omega

private theorem cancel_binary {q f:Nat} (size:q=2^f) (hq:1<q) (j w:Nat):
    q-1∣2^j*w ↔ q-1∣w:=by
  rw [←Nat.gcd_eq_left_iff_dvd,Nat.gcd_mul_right_right_of_gcd_eq_one (Carlitz.scale_coprime hq size j),Nat.gcd_eq_left_iff_dvd]

private theorem middle_multiple {e m:Nat} (_pe:0<e) (pos:0<m) (upper:m≤e) (dvd:e∣m):m=e:=by
  exact Nat.le_antisymm upper (Nat.le_of_dvd pos dvd)

theorem last_packet_bound {q f j i M n:Nat} (large:2<q) (size:q=2^f) (ij:i<j)
    (dv:q-1∣2^j*M+2^i) (pn:0<n) (total:2*(2^j*M+2^i)+n=2^j*(q-1)):
    n>(q-1)*2^i ∧ (q-1)*2^i<2^j := by
  let H:=2^j;let V:=2^i;let e:=q-1
  have hh:0<H:=Nat.pow_pos (by decide);have vv:0<V:=Nat.pow_pos (by decide)
  have eq:2*(H*M+V)+n=H*e:=total
  have mc:2*M<e:=by
    by_cases small:2*M<e;exact small
    have h:=Nat.mul_le_mul_left H (Nat.le_of_not_gt small)
    rw [show H*(2*M)=2*(H*M) by ac_rfl] at h;omega
  have q2:2<2^f:=size ▸ large
  have ff:0<f:=by by_cases z:f=0 <;> first | (subst f;contradiction) | omega
  obtain ⟨t,tf,res,rot⟩:=ThakurVisibility.unit_residue (by decide:1<2) q2 j i
  let r:=2^t
  rw [←size] at rot
  have dr:e∣H*(M+r):=by
    apply Nat.dvd_of_mod_eq_zero;rw [Nat.mul_add,Nat.add_mod,←show V%e=H*r%e from rot,←Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd dv
  obtain ⟨f0,ef⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ff)
  let half:=2^f0
  have qr:q=2*half:=by rw [size,ef,Nat.pow_succ']
  have le:r≤half:=Nat.pow_le_pow_right (by decide) (by omega)
  have ep:0<e:=by dsimp only [e];omega
  have sum:M+r=e:=middle_multiple ep (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide):0<2^t) (Nat.le_add_left r M))
    (by dsimp only [e] at *;omega) ((cancel_binary size (by omega) j _).mp dr)
  have rh:r=half:=by dsimp only [e] at *;omega
  have tf0:t=f0:=by
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_eq rh)) ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp (Nat.le_of_eq rh.symm))
  have ms:2*M+1=e:=by dsimp only [e] at *;omega
  have val:n+2*V=H:=by rw [←ms,Nat.mul_add H,Nat.mul_one,show H*(2*M)=2*(H*M) by ac_rfl,Nat.mul_add 2] at eq;omega
  have jpos:j-i=1+f*((j+t)/f-i/f-1):=by
    have a:=Nat.mod_add_div (j+t) f;have b:=Nat.mod_add_div i f;rw [res] at a
    have ds:i/f<(j+t)/f:=by by_cases le:(j+t)/f≤i/f;have:=Nat.mul_le_mul_left f le;omega;omega
    have ex:f*((j+t)/f-i/f)=f*((j+t)/f)-f*(i/f):=Nat.mul_sub ..
    rw [Nat.mul_sub,Nat.mul_one,ex];omega
  let m:=(j+t)/f-i/f-1
  have ee:j=i+1+f*m:=by change j-i=1+f*m at jpos;omega
  have step:H=2*V*q^m:=by change 2^j=2*2^i*q^m;rw [size,←Nat.pow_mul,←Nat.pow_succ',←Nat.pow_add,ee]
  have mp:0<m:=by by_cases z:m=0;rw [z,Nat.pow_zero,Nat.mul_one] at step;omega;omega
  have qr':q≤q^m:=by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega:0<q) mp
  have low:=Nat.mul_le_mul_left (2*V) qr'
  have mult:q*V=e*V+V:=by rw [←Nat.succ_mul,show e.succ=q by dsimp only [e];omega]
  rw [←step,show 2*V*q=2*(q*V) by ac_rfl,mult] at low
  have eV:0<e*V:=Nat.mul_pos ep vv
  change n>e*V ∧ e*V<H;omega

private theorem replace_last_bits {q j i z M:Nat} (ij:i<j) (low:(q-1)*2^i<2^j)
    (eq:z=2^j*M+2^i) (k:Nat) :
    digit 2 (z-1) k+digit 2 ((q-1)*2^i) k<2:=by
  let H:=2^j;let V:=2^i;let e:=q-1
  have hh:0<H:=Nat.pow_pos (by decide);have vv:0<V:=Nat.pow_pos (by decide)
  have vh:V<H:=Nat.pow_lt_pow_of_lt (by decide) ij
  have z0:z-1=(V-1)+H*M:=by change z=H*M+V at eq;omega
  rw [z0,ImpurePackets.digit_block (by decide:1<2) j (V-1) M k (by omega)]
  by_cases kH:k<j
  · rw [if_pos kH]
    by_cases kV:k<i
    · have ep:e*V=0+2^i*e:=by rw [Nat.zero_add,Nat.mul_comm]
      change digit 2 (V-1) k+digit 2 (e*V) k<2
      rw [ep,ImpurePackets.digit_block (by decide:1<2) i 0 e k vv,if_pos kV,show digit 2 0 k=0 by simp [digit],Nat.add_zero]
      exact Nat.mod_lt _ (by decide)
    · have small:V-1<2^k:=Nat.lt_of_lt_of_le (by omega : V-1<V) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show digit 2 (V-1) k=0 by simp [digit,Nat.div_eq_of_lt small],Nat.zero_add];exact Nat.mod_lt _ (by decide)
  · have top:(q-1)*2^i<2^k:=Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))
    rw [if_neg kH,show digit 2 ((q-1)*2^i) k=0 by simp [digit,Nat.div_eq_of_lt top],Nat.add_zero];exact Nat.mod_lt _ (by decide)

theorem no_two_packet_minimum {q f a:Nat} (large:2<q) (size:q=2^f) (j:Nat) (pa:0<a) (even:q-1∣a)
    {m n:Nat} (least:Least 2 q a 2 [n,m]) : 2*a+offsetCost 0 [n,m]≠(q-1)*2^j := by
  intro impossible
  let H:=2^j;let e:=q-1;let z:=a+m
  have ep:0<e:=by dsimp only [e];omega
  have hp:0<H:=Nat.pow_pos (by decide)
  have cost:offsetCost 0 [n,m]=n+2*m:=by simp [offsetCost]
  rw [cost] at impossible
  have eq:2*z+n=H*e:=by rw [Nat.mul_comm H e];change 2*(a+m)+n=(q-1)*2^j;omega
  have good:=swap_slots (by decide:1<2) pa least.good
  obtain ⟨⟨posM,evenM⟩,bm,⟨⟨posN,_⟩,bn,_⟩⟩:=good
  have zz:0<z:=by dsimp only [z];omega
  have ez:e∣z:=Nat.dvd_add even evenM
  obtain ⟨M,div|⟨i,ij,add⟩⟩:=residue_single_bit j e eq bn
  · have d:e∣M:=(cancel_binary size (by omega) j M).mp (div ▸ ez)
    have pm:0<M:=by by_cases M0:M=0;rw [M0,Nat.mul_zero] at div;omega;omega
    have le:=Nat.le_of_dvd pm d
    have ge:=Nat.mul_le_mul_left H le
    change z=H*M at div;omega
  · have pd:q-1∣2^j*M+2^i:=add ▸ ez
    have ec:2*(2^j*M+2^i)+n=2^j*(q-1):=add ▸ eq
    obtain ⟨cheaper,low⟩:=last_packet_bound large size ij pd posN ec
    let t:=(q-1)*2^i
    have pt:0<t:=Nat.mul_pos ep (Nat.pow_pos (by decide))
    have trial:admissible 2 q a [m,t]:=⟨⟨posM,evenM⟩,bm,⟨⟨pt,Nat.dvd_mul_right ..⟩,replace_last_bits ij low add,trivial⟩⟩
    have obj:=least.least [t,m] rfl (swap_slots (by decide:1<2) pa trial)
    simp only [offsetCost,Nat.zero_add,Nat.one_mul,Nat.add_zero] at obj
    change t<n at cheaper;omega

variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
include one hd in
/-- Over F_(2^f) of order greater than two the exact order of S₂(a)
cannot be (q−1)2^j for any positive q-even a. -/
theorem even_second_order_ne (A:Alphabet K) {f:Nat} (hp:PrimeBase 2) (size:A.elems.length=2^f)
    (large:2<A.elems.length) (a j:Nat) (pa:0<a) (ev:A.elems.length-1∣a) :
    degreeOrder A one hd a 2≠(A.elems.length-1)*2^j := by
  have hq:1<A.elems.length:=by omega
  have ch:=characteristic_of_prime_power A one hd hp size
  obtain ⟨ks,M⟩:=least_from_finite hp.1 pa (field_minimum A hp size hq) (has_admissible A hp.1 hq ch one hd a 2 pa)
  have len:=M.len
  cases ks with
  | nil=>simp at len
  | cons n ls=>
    cases ls with
    | nil=>simp at len
    | cons m rs=>
      have r0:rs=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
      subst rs
      have ord:=unique_order (degreeOrder_spec A one hd pa 2) (order_from_least A hp.1 hq ch one hd pa M)
      rw [ord];exact no_two_packet_minimum large size j pa ev M

end MZV.ThakurGauss
