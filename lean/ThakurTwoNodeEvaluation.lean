import ThakurTwoNodeSingleton
import ThakurTwoNodeUnits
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
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

theorem normalize_binomial {i j : Nat} (le : i≤j) :
    powK θ i-powK θ j= (-powK θ j)*(incl one hd).cast ((1:S)-CarlitzSubspace.X (j-i)) := by
  let I:=incl one hd
  have e : powK θ j*I.cast (CarlitzSubspace.X (j-i))=powK θ i := by
    calc
      _ = powK θ i*(powK θ (j-i)*I.cast (CarlitzSubspace.X (j-i))) := by rw [←mul_assoc,←FieldMoments.pow_add,Nat.add_sub_of_le le]
      _ = _ := by rw [theta_exponents,mul_one]
  rw [map_sub,(incl one hd).one,neg_mul,mul_sub,mul_one,e]
  apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem pow_bin {q : Nat} (fr : Frobenius S q) (i m : Nat) :
    binUnit (K:=K) i (q^m)=1-CarlitzSubspace.X (i*q^m) := by
  simpa only [binUnit,iterate_power,pow_one_base,Xpow] using iter_sub fr m (1:S) (CarlitzSubspace.X i)

theorem single_node_factor {q : Nat} (fr : Frobenius S q) (M i n : Nat) (ib : i≤M) :
    let t:=powK θ (q^(M-i));let y:=powK θ (q^(M+n))
    t-y= (-y)*(incl one hd).cast (binUnit (q^(i+n)-1) (q^(M-i))) := by
  dsimp only
  have qpos : 0<q:=Nat.lt_trans (by decide) fr.size
  have prod:q^(i+n)*q^(M-i)=q^(M+n):=by rw [←Nat.pow_add];congr 1;omega
  have le : q^(M-i)≤q^(M+n):=Nat.pow_le_pow_right qpos (by omega)
  rw [normalize_binomial one hd le,pow_bin fr]
  rw [Nat.sub_mul,Nat.one_mul,prod]

/-- Each split factor evaluated at the Frobenius node has one common
monomial prefactor independent of its label. -/
theorem indexed_node_value {q : Nat} (fr : Frobenius S q) (M n : Nat) (J : List Nat)
    (bound : ∀i∈J,i≤M) :
    let x:=fun i=>powK θ (q^(M-i));let y:=powK θ (q^(M+n))
    (Polynomial.evaluate y).cast (indexedRoots x J)=powK (-y) J.length*(incl one hd).cast
      (indexedUnits (fun i=>binUnit (q^(i+n)-1) (q^(M-i))) J) := by
  dsimp only
  induction J with
  | nil=>change (Polynomial.evaluate _).cast (1:Poly R)=1*(incl one hd).cast (1:S)
         rw [(Polynomial.evaluate _).one,(incl one hd).one,mul_one]
  | cons a J ih=>
    rw [indexedRoots,(Polynomial.evaluate _).mul,lin_eval,single_node_factor one hd fr M a n (bound a (List.mem_cons_self ..)),
      ih (fun i hi=>bound i (List.mem_cons_of_mem a hi)),List.length_cons,powK,indexedUnits,(incl one hd).mul]
    ac_rfl

private theorem neq_one : (1:R)≠0:=fracOrder_nonzero one hd (fracOrder_one one hd)

private theorem nzPower {a:R} (h:a≠0) (n:Nat):powK a n≠0:=by
  induction n with
  | zero=>exact neq_one one hd
  | succ n ih=>exact ambient_domain one hd _ _ h ih

private theorem cancel_left {a b c:R} (nz : a≠0) (eq:a*b=a*c) : b=c:=by
  by_cases z:b-c=0
  · rw [←sub_plus b c,z,zero_add]
  · have bad : a*(b-c)=0:=by rw [mul_sub,eq,sub_eq_add_neg,add_neg]
    exact False.elim (ambient_domain one hd _ _ nz z bad)

/-- Two monomial multiples of units agree only if their degrees agree;
consequently their embedded power-series units agree as well. -/
theorem compare_theta_units (a b : Nat) (F G:S) (f0 : HasXOrder F 0) (g0 : HasXOrder G 0)
    (eq:powK θ a*(incl one hd).cast F=powK θ b*(incl one hd).cast G) : F=G := by
  have l:=fracOrder_mul one hd (CarlitzCanonical.theta_power_order one hd a) (actual_series_order one hd f0)
  have r:=fracOrder_mul one hd (CarlitzCanonical.theta_power_order one hd b) (actual_series_order one hd g0)
  rw [eq] at l;have e:=order_unique l r
  have ab:a=b:=by omega
  subst b;exact embed_injective one hd (cancel_left one hd (nzPower one hd (fracOrder_nonzero one hd (theta_order one hd)) a) eq)

private theorem pow_signed (a k : Nat) :
    powK (-powK θ a) k=powK (-1:R) k*powK θ (a*k) := by
  have eq : -powK θ a=(-1:R)*powK θ a:=by rw [neg_mul,one_mul]
  rw [eq,FieldMoments.pow_mul,pow_iters]

/-- At two actual nodes the singleton numerator reduces to an identity
of units in Fq[[x]], with all constants and powers of theta removed. -/
theorem singleton_unit_identity (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (c M : Nat) (pc : 0<c)
    (div : A.elems.length-1∣c) (E : Poly R)
    (rep : Represents one hd hq c (fun n=>cutoff (powerSum A) n [c]) E)
    (s : R) (J : List Nat) (bound : ∀i∈J,i≤M)
    (factor : (coefficientMap (fieldPowerMap (ambient_frobenius one hd A hp size hq).1 M)).cast E=
      Polynomial.consts.cast s*indexedRoots (fun i=>powK θ (A.elems.length^(M-i))) J) :
    let q:=A.elems.length;let Q:=q^M
    binUnit (q^2-1) (Q*c)*powK (1+powerSum A 1 c) Q*
      indexedUnits (fun i=>binUnit (q^(i+1)-1) (q^(M-i))) J=
      indexedUnits (fun i=>binUnit (q^(i+2)-1) (q^(M-i))) J := by
  let q:=A.elems.length
  let Q:=q^M
  let f0:=fieldPowerMap (ambient_frobenius one hd A hp size hq).1 M
  let fP:=coefficientMap f0
  let N:=nodes one hd hq
  let I:=incl one hd
  let x:=fun i=>powK θ (q^(M-i))
  let y:=fun d=>powK θ (q^(M+d))
  let U:=fun d=>indexedUnits (fun i=>binUnit (K:=K) (q^(i+d)-1) (q^(M-i))) J
  let T:=powK (ell N 1) c
  let Z:S:=1+powerSum A 1 c
  have qp : 0<q:=by dsimp [q];omega
  obtain ⟨fr,_⟩:=ambient_frobenius one hd A hp size hq
  have fs : Frobenius S q:=⟨hq,fun x y=>by dsimp only [q];exact size ▸ FieldFrobenius.pow_add_prime_power hp.1 (FieldFrobenius.series_characteristic (characteristic_of_prime_power A one hd hp size)) (FieldFrobenius.series_domain hd) f x y⟩
  have atNode (d : Nat) : f0.cast ((Polynomial.evaluate (iterate q θ d)).cast E)=s*(powK (-(y d)) J.length*I.cast (U d)) := by
    rw [←coeffMap_evaluate f0 E (iterate q θ d),factor,(Polynomial.evaluate _).mul,Polynomial.eval_const]
    have e : f0.cast (iterate q θ d)=y d:=by
      change powK (iterate q θ d) Q=_;rw [iterate_power,pow_iters]
      dsimp only [Q,y];rw [←Nat.pow_add,Nat.add_comm d]
    rw [e];exact congrArg (s*·) (indexed_node_value one hd fs M d J bound)
  have cut1 : cutoff (powerSum A) 1 [c]=1:=by rw [cutoff_succ_cons,Carlitz.powerSum_zero];change 0+1*1=(1:S);rw [one_mul,zero_add]
  have cut2 : cutoff (powerSum A) 2 [c]=Z:=by rw [cutoff_succ_cons,cut1];change 1+_*1=Z;rw [mul_one]
  have e1 : (Polynomial.evaluate (iterate q θ 1)).cast E=T:=by
    rw [rep.2.2];change T*I.cast (cutoff (powerSum A) 1 [c])=T;rw [cut1,I.one,mul_one]
  have el : ell N 2=(θ-powK θ (q^2))*ell N 1:=by
    rw [ell];congr 1
    change -(iterate q θ 2-θ)=_
    rw [iterate_power];symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  have e2 : (Polynomial.evaluate (iterate q θ 2)).cast E=T*((powK (θ-powK θ (q^2)) c)*I.cast Z):=by
    rw [rep.2.2];change powK (ell N 2) c*I.cast (cutoff (powerSum A) 2 [c])=_
    rw [cut2,el,FieldMoments.pow_mul]
    dsimp only [T];ac_rfl
  have first:=atNode 1
  have second:=atNode 2
  rw [e1] at first;rw [e2,f0.mul] at second
  let A1:=powK (-(y 1)) J.length
  let A2:=powK (-(y 2)) J.length
  have eq : f0.cast (powK (θ-powK θ (q^2)) c*I.cast Z)*(A1*I.cast (U 1))=A2*I.cast (U 2) := by
    apply cancel_left one hd (a:=f0.cast T) (nzPower one hd (nzPower one hd (fracOrder_nonzero one hd (ell_node_order one hd A hp size hq 1)) c) Q)
    calc
      _ = (f0.cast T*f0.cast (powK (θ-powK θ (q^2)) c*I.cast Z))*(A1*I.cast (U 1)) := (mul_assoc ..).symm
      _ = (s*(A2*I.cast (U 2)))*(A1*I.cast (U 1)) := congrArg (·*(A1*I.cast (U 1))) second
      _ = (s*(A1*I.cast (U 1)))*(A2*I.cast (U 2)) := by ac_rfl
      _ = _ := by rw [←first]
  let V:=binUnit (K:=K) (q^2-1) (Q*c)*powK Z Q
  have norm : f0.cast (powK (θ-powK θ (q^2)) c*I.cast Z)=powK (-(y 2)) c*I.cast V:=by
    rw [f0.mul,f0.pow,map_sub,f0.pow]
    change powK (powK θ Q-powK (powK θ Q) (q^2)) c*powK (I.cast Z) Q=_
    rw [pow_iters,show Q*q^2=q^(M+2) from (Nat.pow_add ..).symm,show Q=q^(M-0) by simp [Q],
      single_node_factor one hd fs M 0 2 (by omega),FieldMoments.pow_mul,←I.pow,←I.pow,mul_assoc,←I.mul]
    change _=powK (-(y 2)) c*I.cast V
    congr 2
    dsimp only [V,binUnit,Q];simp only [Nat.zero_add,Nat.sub_zero,pow_iters]
  rw [norm] at eq
  let a1:=q^(M+1)
  let a2:=q^(M+2)
  have sig:powK (-1:R) c=1:=by
    obtain ⟨v,dv⟩:=div
    rw [dv];exact ThakurVisibility.Reversed.even_sign fr v
  have eg : powK (-1:R) J.length*(powK θ (a2*c+a1*J.length)*I.cast (V*U 1))=
      powK (-1:R) J.length*(powK θ (a2*J.length)*I.cast (U 2)) := by
    dsimp only [A1,A2,y] at eq
    rw [pow_signed,pow_signed,pow_signed,sig,one_mul] at eq
    rw [I.mul,FieldMoments.pow_add];dsimp only [a1,a2]
    calc
      _ = (powK θ (q^(M+2)*c)*I.cast V)*((powK (-1:R) J.length*powK θ (q^(M+1)*J.length))*I.cast (U 1)) := by ac_rfl
      _ = _ := eq.trans (mul_assoc ..)
  have unsigned:=cancel_left one hd (nzPower one hd (a:=(-1:R)) (fun h=>neq_one one hd (by simpa only [negneg,neg_zero] using congrArg Neg.neg h)) _) eg
  have uo (d : Nat) (pd : 0<d) : HasXOrder (U d) 0:=by
    have pos (i : Nat) : 0<q^(i+d)-1:=by
      have h:=Nat.pow_lt_pow_of_lt hq (show 0<i+d by omega)
      change 1<A.elems.length^(i+d) at h;change 0<A.elems.length^(i+d)-1;omega
    exact units_order one hd (fun i=>binUnit_constant one (pos i) _) J
  have Z0 : HasXOrder Z 0:=by
    refine ⟨fun i hi=>False.elim (by omega),?_⟩
    change 1+(powerSum A 1 c).coeff 0≠0
    rw [powerSum_low A 1 c 0 (by omega),add_zero];exact one
  have zp (k : Nat) : HasXOrder (powK Z k) 0:=by
    induction k with
    | zero=>exact one_order one
    | succ k ih=>exact hasXOrder_mul hd Z0 ih
  have q2 : 0<q^2-1:=by have e:=Nat.pow_lt_pow_of_lt hq (by decide : 0<2);change 1<A.elems.length^2 at e;change 0<A.elems.length^2-1;omega
  exact compare_theta_units one hd _ _ (V*U 1) (U 2)
    (hasXOrder_mul hd (hasXOrder_mul hd (binUnit_constant one q2 _) (zp Q)) (uo 1 (by decide))) (uo 2 (by decide)) unsigned

end MZV.ThakurGauss
