import ThakurExceptionalScaling
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "I" => incl one hd
local notation "S" => Series K
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

def exceptionalCoefficient (B D v g:Nat) : S:=(1-X (B-D))*(reciprocalGap (B-g)*reciprocalGap (v-g))

private theorem theta_gap {n m:Nat} (le:m≤n) :
    powK θ n*(I).cast (1-X (n-m))=powK θ n-powK θ m:=by
  rw [map_sub,(I).one,mul_sub,mul_one]
  have e:powK θ n=powK θ m*powK θ (n-m):=by rw [←FieldMoments.pow_add,show m+(n-m)=n by omega]
  rw [e,mul_assoc,theta_exponents,mul_one]

private theorem reverse_sub (a b:R):b-a= -(a-b):=by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

theorem normalized_exceptional_coefficient (B D v g:Nat) (gb:g<B) (gv:g<v) (db:D≤B) (z:R)
    (formula:((powK θ g-powK θ B)*(powK θ g-powK θ v))*z=powK θ B-powK θ D) :
    powK θ v*z=(I).cast (exceptionalCoefficient B D v g) := by
  let u:=powK θ B;let t:=powK θ v
  let A0:=(I).cast (1-X (B-g));let A1:=(I).cast (1-X (v-g));let A2:=(I).cast (1-X (B-D))
  let h0:=(I).cast (reciprocalGap (B-g));let h1:=(I).cast (reciprocalGap (v-g))
  have f0:u*A0=powK θ B-powK θ g:=theta_gap one hd (Nat.le_of_lt gb)
  have f1:t*A1=powK θ v-powK θ g:=theta_gap one hd (Nat.le_of_lt gv)
  have f2:u*A2=powK θ B-powK θ D:=theta_gap one hd db
  have val:u*((A0*A1)*(t*z))=u*A2:=by
    rw [f2,←formula,reverse_sub one hd (powK θ B) (powK θ g),reverse_sub one hd (powK θ v) (powK θ g),
      neg_mul,mul_neg,negneg,←f0,←f1];ac_rfl
  have uu:u*(I).cast (X B)=1:=theta_exponents one hd B
  have a0:A0*h0=1:=by rw [←(I).mul,reciprocalGap_unit _ (by omega),(I).one]
  have a1:A1*h1=1:=by rw [←(I).mul,reciprocalGap_unit _ (by omega),(I).one]
  change t*z=(I).cast ((1-X (B-D))*(reciprocalGap (B-g)*reciprocalGap (v-g)))
  rw [(I).mul,(I).mul];change t*z=A2*(h0*h1)
  calc _=(u*(I).cast (X B))*((A0*h0)*(A1*h1))*(t*z):=by rw [uu,a0,a1,one_mul,one_mul,one_mul]
       _=(u*((A0*A1)*(t*z)))*((I).cast (X B)*(h0*h1)):=by ac_rfl
       _=(u*A2)*((I).cast (X B)*(h0*h1)):=by rw [val]
       _=(u*(I).cast (X B))*(A2*(h0*h1)):=by ac_rfl
       _=A2*(h0*h1):=by rw [uu,one_mul]

theorem exceptional_head_coefficient (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (k B D v g:Nat) (gb:g<B) (gv:g<v) (db:D≤B) (P:Poly R)
    (factor:∃H:Poly R,P=powK (lin θ) v*H ∧
      ((powK θ g-powK θ B)*(powK θ g-powK θ v))*(Polynomial.evaluate θ).cast H=powK θ B-powK θ D) :
    ((firstChart one hd).cast (headPoly one hd hq k*P)).coeff v=
      (I).cast (exceptionalCoefficient B D v g) := by
  obtain ⟨H,fac,iv⟩:=factor;let T:=headPoly one hd hq k;let E:=Polynomial.evaluate θ
  have id:T*P=powK (lin θ) v*(T*H):=by rw [fac,←mul_assoc,mul_comm T,mul_assoc]
  rw [first_factor_value one hd _ _ _ id,E.mul,show E.cast T=1 from chart_head_one one hd A hp size hq k,one_mul]
  exact normalized_exceptional_coefficient one hd B D v g gb gv db _ iv

private theorem remove_later (k:Nat) (F:S) (n:Nat) (lo:n<k) :
    (F*reciprocalGap k).coeff n=F.coeff n:=by
  have eq:(F*reciprocalGap k).coeff n=(F*1).coeff n:=by
    change sumBelow (n+1) (fun i=>F.coeff i.val*(reciprocalGap (K:=K) k).coeff (n-i.val))=sumBelow (n+1) (fun i=>F.coeff i.val*(1:S).coeff (n-i.val))
    apply congrArg (sumBelow _);funext i;congr 1
    change (if k∣n-i.val then (1:K) else 0)=(if n-i.val=0 then 1 else 0)
    by_cases z:n-i.val=0
    · rw [z,if_pos (Nat.dvd_zero _),if_pos rfl]
    · rw [if_neg z,if_neg (fun d=>by have:=Nat.le_of_dvd (show 0<n-i.val by omega) d;omega)]
  rwa [mul_one] at eq

theorem gap_short {k n:Nat} (kn:0<n) (nk:n<2*k) :
    (reciprocalGap (K:=K) k).coeff n=if n=k then 1 else 0:=by
  change (if k∣n then (1:K) else 0)=_
  by_cases h:n=k
  · subst n;rw [if_pos (Nat.dvd_refl _),if_pos rfl]
  · have no:k∣n→False:=by
      intro d;obtain ⟨s,eq⟩:=d
      by_cases z:s=0
      · rw [z,Nat.mul_zero] at eq;omega
      by_cases o:s=1
      · rw [o,Nat.mul_one] at eq;omega
      have le:=Nat.mul_le_mul_left k (show 2≤s by omega)
      rw [Nat.mul_comm k 2] at le;omega
    rw [if_neg no,if_neg h]

theorem exceptional_low {B D v g n:Nat} (pg:g<D) (da:D<B) (big:B≤v-g)
    (twice:B≤2*(B-g)) (joint:B≤(B-D)+(B-g)) (pn:0<n) (lo:n<B) :
    (exceptionalCoefficient (K:=K) B D v g).coeff n=
      (if n=B-g then 1 else 0)-(if n=B-D then 1 else 0) := by
  unfold exceptionalCoefficient;rw [←mul_assoc,remove_later _ _ _ (by omega),sub_mul,one_mul]
  change (reciprocalGap (K:=K) (B-g)).coeff n-(Analytic.X (K:=K) (B-D)*reciprocalGap (B-g)).coeff n=_
  rw [gap_short pn (by omega),Analytic.Xcoeff]
  by_cases eq:n=B-D
  · rw [eq,if_pos (Nat.le_refl _),Nat.sub_self,if_pos rfl]
    change _-(if B-g∣0 then 1 else 0)=_;rw [if_pos (Nat.dvd_zero _)]
  · rw [if_neg eq];by_cases le:B-D≤n
    · rw [if_pos le];have p:0<n-(B-D):=by omega
      rw [gap_short p (by omega),if_neg (show n-(B-D)≠B-g by omega)]
    · rw [if_neg le]

theorem exceptional_at_zero {B D v g:Nat} (db:D<B) :
    (exceptionalCoefficient (K:=K) B D v g).coeff 0=1:=by
  unfold exceptionalCoefficient;rw [mul_constant,mul_constant]
  change ((1:K)-(if 0=B-D then 1 else 0))*((if B-g∣0 then 1 else 0)*(if v-g∣0 then 1 else 0))=1
  rw [if_neg (by omega),if_pos (Nat.dvd_zero _),if_pos (Nat.dvd_zero _),sub_eq_add_neg,neg_zero,add_zero,mul_one,mul_one]

end MZV.ThakurGauss
