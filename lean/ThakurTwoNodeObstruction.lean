import ThakurTwoNodeCollection
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "S" => Series K
local instance : CutoffRing R := ambientRing one hd

include one hd in
private theorem order_pow {F:S} {s:Nat} (o:HasXOrder F s) (k:Nat) : HasXOrder (powK F k) (k*s) := by
  induction k with
  | zero=>simpa only [powK,Nat.zero_mul] using one_order one
  | succ k ih=>simpa only [Nat.succ_mul,Nat.add_comm] using hasXOrder_mul hd o ih

include one hd in
/-- The strict inequality ord_x S₁(c)>c, including all finite fields,
gives precision q^M*c after the common coefficient Frobenius. -/
theorem singleton_precision (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {c:Nat} (pc:0<c) (M:Nat) (B U V:S)
    (b:HasXOrder B 0) (u:HasXOrder U 0) (eq : B*powK (1+powerSum A 1 c) (A.elems.length^M)*U=V) :
    ∀j,j≤A.elems.length^M*c→(B*U).coeff j=V.coeff j := by
  let q:=A.elems.length
  let Q:=q^M
  let s:=powerSum A 1 c
  let n:=degreeOrder A one hd c 1
  have sp:HasXOrder s n:=degreeOrder_spec A one hd pc 1
  have ch:=characteristic_of_prime_power A one hd hp size
  have field:=PacketCoefficients.degree_data A hp.1 hq ch one hd
  obtain ⟨xs,packet,_,e⟩:=(field.one c pc n).mp sp.2
  have pos : 0<Packets.raw p xs:=by
    cases xs with
    | nil=>exact False.elim (packet.1 rfl)
    | cons i xs=>exact Nat.lt_of_lt_of_le (Nat.pow_pos (show 0<p by have :=hp.1;omega)) (Nat.le_add_right ..)
  have fs:Frobenius S q:=⟨hq,fun x y=>by dsimp only [q];exact size ▸ FieldFrobenius.pow_add_prime_power hp.1 (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain hd) f x y⟩
  have hi : Q*c<Q*n:=Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (show 0<q by dsimp [q];omega))
  have o:=hasXOrder_mul hd (hasXOrder_mul hd b (order_pow one hd sp Q)) u
  simp only [Nat.zero_add,Nat.add_zero] at o
  have pow : powK (1+s) Q=1+powK s Q:=by exact ((fieldPowerMap fs M).add 1 s).trans (by change powK (1:S) Q+powK s Q=1+powK s Q;rw [pow_one_base])
  change B*powK (1+s) Q*U=V at eq
  rw [pow,mul_add,mul_one,add_mul] at eq
  intro j jl
  rw [←eq];change (B*U).coeff j=(B*U).coeff j+(B*powK s Q*U).coeff j
  rw [o.1 j (Nat.lt_of_le_of_lt jl hi),add_zero]

private theorem index_bound (q L n : Nat) : ∀i∈nodeIndices q L n,i<n := by
  induction n with
  | zero=>simp [nodeIndices]
  | succ n ih=>
    intro i hi
    rcases List.mem_append.mp hi with imm|mem
    · have eq: i=n:=(List.mem_replicate.mp imm).2;omega
    · have :=ih i mem;omega

/-- The two node evaluations force q^M D to divide the scaled sum of
the terminal perturbation and the first nontrivial root multiplicity. -/
theorem second_node_divides (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (N c d : Nat) (J : List Nat) (s:R) (E:Poly R) :
    let q:=A.elems.length;let M:=N+1;let Q:=q^M;let D:=q^N;let e:=q-1
    let B:=Q*d+q^(M-1)*J.count 1
    0<c → e∣c → c=e*Q+d → J.count 0=q*Q → B≤Q*D →
    (∀i∈J,i≤M) → Represents one hd (by omega : 1<q) c (fun n=>cutoff (powerSum A) n [c]) E →
    (coefficientMap (fieldPowerMap (ambient_frobenius one hd A hp size (by omega)).1 M)).cast E=
      Polynomial.consts.cast s*indexedRoots (fun i=>powK θ (q^(M-i))) J →
    Q*D∣B := by
  dsimp only
  let q:=A.elems.length
  let M:=N+1
  let Q:=q^M
  let D:=q^N
  let e:=q-1
  let V:=Q*d+q^(M-1)*J.count 1
  let I:=List.range (M+2)
  let a:=fun i=>deltaN 1 (Q*c) i+J.count i*q^(M-i)
  let b:=fun i=>(J.map Nat.succ).count i*q^(M-(i-1))
  let base:=fun i=>q^(i+1)-1
  have hq' : 1<q:=by dsimp only [q];omega
  have qp : 0<q:=by omega
  intro pc ec weight count cap bound rep fact
  change V≤Q*D at cap
  change Q*D∣V
  have Eq:=singleton_unit_identity one hd A hp size hq' c M pc ec E rep s J bound fact
  let U:=indexedUnits (fun i=>binUnit (K:=K) (q^(i+1)-1) (q^(M-i))) J
  let T:=indexedUnits (fun i=>binUnit (K:=K) (q^(i+2)-1) (q^(M-i))) J
  have pos (i:Nat) : 0<base i:=by
    have v := Nat.pow_lt_pow_of_lt hq' (by omega : 0<i+1)
    change 1<q^(i+1) at v;dsimp only [base];omega
  have approx:=singleton_precision one hd A hp size hq' pc M (binUnit (q^2-1) (Q*c)) U T
    (binUnit_constant one (pos 1) _) (units_order one hd (fun i=>binUnit_constant one (pos i) _) J) Eq
  obtain ⟨left,right⟩:=normalized_net_products (K:=K) q M c J bound
  let P:=fun k:Nat→Nat=>indexedUnits (fun i=>binUnit (K:=K) (base i) (k i)) I
  change P a=binUnit (q^2-1) (Q*c)*U at left
  change P b=T at right
  have agree (j:Nat) (hj:j≤Q*c) : (P a).coeff j=(P b).coeff j:=by rw [left,right];exact approx j hj
  have qD : q*D=Q := (Nat.pow_succ' ..).symm
  have Qp : 0<Q:=Nat.pow_pos qp
  have lo : Q*D≤Q*Q:=Nat.mul_le_mul_left _ (Nat.le_of_lt (qD ▸ (by simpa using Nat.mul_lt_mul_of_pos_right hq' (Nat.pow_pos qp : 0<D))))
  have eq1 : a 1=Q*c+q^(M-1)*J.count 1:=by dsimp [a,deltaN];rw [Nat.mul_comm (J.count 1)]
  have eq2 : b 1=Q*(q*Q):=by
    dsimp only [b];rw [show 1=0+1 from rfl,shifted_count,count];simp only [Nat.zero_add,Nat.sub_self,Nat.sub_zero]
    exact Nat.mul_comm .. 
  have pdiv : p∣q:=by rw [show q=p^(f+1) from size,Nat.pow_succ'];exact Nat.dvd_mul_right .. 
  have oneI : 1∈I:=List.mem_range.mpr (by omega)
  have cp : q=e+1:=by dsimp [e];omega
  have sum : Q*(e*Q)+Q*Q=Q*(q*Q):=by rw [←Nat.mul_add,cp,Nat.add_mul,Nat.one_mul]
  have ac : a 1=Q*(e*Q)+V:=by rw [eq1,show c=e*Q+d from weight,Nat.mul_add];dsimp [V];omega
  have bc : b 1=Q*(e*Q)+Q*Q:=eq2.trans sum.symm
  have vb : V≤Q*Q:=Nat.le_trans cap lo
  have varianceE : variance (a 1) (b 1)=Q*Q-V:=by dsimp only [variance];omega
  by_cases equal : a 1=b 1
  · have veq : V=Q*Q:=by omega
    rw [veq];exact Nat.mul_dvd_mul_left Q (qD ▸ Nat.dvd_mul_left D q)
  · let ch:=characteristic_of_prime_power A one hd hp size
    have fr : Frobenius S p:=⟨hp.1,fun x y=>by
      have h:=FieldFrobenius.pow_add_prime_power hp.1 (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain hd) 1 x y
      simpa only [Nat.pow_one] using h⟩
    obtain ⟨dvd,compare⟩:=all_net_exponents fr ch one hd hq' pdiv a b I List.nodup_range (Q*c) agree 1 oneI equal
    rw [varianceE] at dvd compare
    by_cases good:Q*D∣V
    · exact good
    · let v:=pExponent p (Q*Q-V)
      have pD : Q*D=p^((f+1)*(M+N)):=by dsimp only [Q,D];rw [←Nat.pow_add,show q=p^(f+1) from size,Nat.pow_mul]
      have qmul : Q*Q=q*(Q*D):=by rw [←qD];ac_rfl
      have small:=twoNode_first_degree_bound hp.1 hq' qmul pD vb good (v:=v) dvd
      change Q*c<(q^2-1)*p^v at compare
      have floor : e*(Q*Q)≤Q*c:=by rw [show c=e*Q+d from weight,Nat.mul_add,show Q*(e*Q)=e*(Q*Q) by ac_rfl];omega
      exact False.elim ((Nat.not_lt_of_ge floor) (Nat.lt_trans compare small))

include one hd in
/-- A perturbed normalized mixed double has no weak-prefix weight. Its
canonical head deficit is exactly q^N, and the remaining weight gap is
a power of q. All assumptions are original period or integer data. -/
theorem mixed_double_rigidity (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (P : Word) (pp : Positive P) (k c N j h L : Nat) (pc : 0<c)
    (pre : Thakur.Weak.PrefixPeriods A P) (strict : Thakur.Weak.Eulerian A [c])
    (mix : Thakur.Weak.MixedPeriod A P (k+1) [c])
    (ppower : ∃u,h=p^u) (scale : A.elems.length^(j+1)*h=A.elems.length^(N+1))
    (head : k+1+h=A.elems.length^(N+1)) (lp : 0<L)
    (perturb : (A.elems.length-1)*A.elems.length^(N+1)<c)
    (weights : L+(k+1+(P.sum+c))=A.elems.length^(N+2))
    (div : A.elems.length-1∣k+1+(P.sum+c)) :
    P.sum=0 ∧ h=A.elems.length^N ∧ ∃b,L=A.elems.length^b := by
  let q:=A.elems.length
  let M:=N+1
  let D:=q^N
  let Q:=q^M
  let e:=q-1
  let a:=k+1
  let V:=P.sum
  let w:=k+1+(P.sum+c)
  let d:=c-e*Q
  have qgt : 2<q:=hq
  have qp : 0<q:=by omega
  have Qp : 0<Q:=Nat.pow_pos qp
  have dp : 0<d:=by dsimp only [d];change e*Q<c at perturb;omega
  have cw : c=e*Q+d:=by dsimp only [d];change e*Q<c at perturb;omega
  have ah : a+h=Q:=head
  have qm : q=e+1:=by dsimp [e];omega
  have qD : q*D=Q:=(Nat.pow_succ' ..).symm
  have big : q*Q=q^(N+2):=(Nat.pow_succ' ..).symm
  have eQ : e*Q+Q=q*Q:=by rw [qm,Nat.add_mul,Nat.one_mul]
  have sum : d+V+L=h:=by
    change L+(a+(V+c))=q^(N+2) at weights;omega
  have hdle : h≤D:=by
    have qscale : q*(q^j*h)=q*D:=by rw [←Nat.mul_assoc,←Nat.pow_succ',qD];exact scale
    have mult:=Nat.eq_of_mul_eq_mul_left qp qscale
    exact mult ▸ Nat.le_mul_of_pos_left _ (Nat.pow_pos qp)
  have small : L<Q:=by omega
  have ec : e∣c:=by simpa using strict.1
  obtain ⟨E,rep,α,s,J,lpower,sub,fac,zero,first⟩:=
    mixed_singleton_factors one hd A hp size hq P pp k c N j h L pc pre strict mix ppower scale head lp (by omega) weights div small
  have rng (i : Nat) (hi:i∈J) : i≤M:=by
    have m:=sub.subset hi
    rcases List.mem_append.mp m with before|rest
    · have e:= (List.mem_replicate.mp before).2;omega
    · have e:=index_bound q L (M-α) i rest;omega
  let B:=Q*d+D*J.count 1
  have bf : D*J.count 1≤Q*L:=by
    have le:=Nat.mul_le_mul_left D first
    change D*J.count 1≤D*(q*L) at le
    rwa [←Nat.mul_assoc,Nat.mul_comm D q,qD] at le
  have qq : Q*d+Q*V+Q*L=Q*h:=by rw [←Nat.mul_add,←Nat.mul_add,sum]
  have cap : B+Q*V≤Q*h:=by dsimp only [B];omega
  have hcap : Q*h≤Q*D:=Nat.mul_le_mul_left _ hdle
  have bb : B≤Q*D:=by omega
  have split:=second_node_divides one hd A hp size hq N c d J s E pc ec cw
    (zero.trans big.symm) (by change Q*d+D*J.count 1≤Q*D;exact bb) rng rep fac
  have pos : 0<B:=Nat.lt_of_lt_of_le (Nat.mul_pos Qp dp) (Nat.le_add_right ..)
  have min : Q*D≤B:=Nat.le_of_dvd pos split
  have v0 : V=0:=by
    by_cases v0:V=0
    · exact v0
    · have ii:=Nat.mul_pos Qp (by omega : 0<V);omega
  have hEq : h=D:=Nat.eq_of_mul_eq_mul_left Qp (by omega)
  exact ⟨v0,hEq,α,lpower⟩

end MZV.ThakurGauss
