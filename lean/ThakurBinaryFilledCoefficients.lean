import ThakurBinaryFilledTaylor
import ThakurBinaryPositiveTailJets
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurVisibility ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K) (A:Alphabet K) (size:A.elems.length=2)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "I" => incl one hd
local instance : CutoffRing R := ambientRing one hd

def filledCoefficient (V B:Nat) : Series K := (1-X (V-B))*reciprocalGap V

include size in
private theorem theta_gap_product {V B:Nat} (bv:B≤V) :
    powK θ V*(I).cast (1-X (V-B))=powK θ V+powK θ B := by
  rw [map_sub,(I).one,mul_sub,mul_one,sub_eq_add_neg,BinaryPlace.neg_same one hd A size]
  have e:powK θ V=powK θ B*powK θ (V-B):=by rw [←FieldMoments.pow_add];congr 1;omega
  rw [e,mul_assoc,theta_exponents,mul_one]

include size in
theorem filled_coefficient_embedding {B V:Nat} (bv:B<V) (z:R)
    (eq:(1+powK θ V)*z=powK θ V+powK θ B) : z=(I).cast (filledCoefficient V B) := by
  let T:=powK θ V
  let Y:=powK θ B
  let u:=(I).cast (1-X V)
  let u':=(I).cast (reciprocalGap V)
  let f:=(I).cast (1-X (V-B))
  have tu:T*u=1+T:=by
    have e:=theta_gap_product one hd A size (Nat.zero_le V)
    simpa only [Nat.sub_zero,powK,add_comm] using e
  have tf:T*f=T+Y:=theta_gap_product one hd A size (Nat.le_of_lt bv)
  have uu:u*u'=1:=by dsimp only [u,u'];rw [←ScalarMap.mul,reciprocalGap_unit _ (by omega),(I).one]
  have coeff:(T*u)*z=T*f:=tu ▸ tf.symm ▸ eq
  let t':=(I).cast (X V)
  have tt:T*t'=1:=theta_exponents one hd V
  letI : Std.Associative (fun a b:R=>a*b):=⟨mul_assoc⟩
  letI : Std.Commutative (fun a b:R=>a*b):=⟨mul_comm⟩
  change z=(I).cast ((1-X (V-B))*reciprocalGap V)
  rw [(I).mul]
  calc
    _=(T*t')*((u*u')*z):=by rw [tt,uu,one_mul,one_mul]
    _=(t'*u')*((T*u)*z):=by ac_rfl
    _=(T*t')*(f*u'):=by rw [coeff];ac_rfl
    _=_:=by rw [tt,one_mul]

theorem filled_low {B V n:Nat} (pn:0<n) (nv:n<V) :
    (filledCoefficient (K:=K) V B).coeff n=if n=V-B then -1 else 0 := by
  unfold filledCoefficient;rw [sub_mul,one_mul]
  change (if V∣n then (1:K) else 0)-(Analytic.X (K:=K) (V-B)*reciprocalGap V).coeff n=_
  rw [if_neg (fun d=>by have:=Nat.le_of_dvd pn d;omega),Analytic.Xcoeff]
  by_cases e:n=V-B
  · rw [e,if_pos rfl,if_pos (Nat.le_refl _),Nat.sub_self]
    change 0-(if V∣0 then (1:K) else 0)= -1
    rw [if_pos (Nat.dvd_zero _),sub_eq_add_neg,zero_add]
  · rw [if_neg e]
    by_cases le:V-B≤n
    · rw [if_pos le];change 0-(if V∣n-(V-B) then (1:K) else 0)=0
      rw [if_neg (fun d=>by have:=Nat.le_of_dvd (show 0<n-(V-B) by omega) d;omega),sub_eq_add_neg,neg_zero,add_zero]
    · rw [if_neg le,sub_eq_add_neg,neg_zero,add_zero]

include one in
theorem filled_jet_distinct {B V g:Nat} (pb:0<B) (wide:2*B≤V) (gb:g<B) (s:Bool)
    (ex:s=true→0<B/2 ∧ B=2*(B/2) ∧ g<B/2)
    (agree:∀n,n≤V-B→(filledCoefficient (K:=K) V B).coeff n=
      (if s then exceptionalCoefficient B (B/2) V g else reciprocalGap (V-g)).coeff n) : False := by
  cases s with
  | false=>
    have atN:=agree (V-B) (Nat.le_refl _)
    change (filledCoefficient (K:=K) V B).coeff (V-B)=(reciprocalGap (K:=K) (V-g)).coeff (V-B) at atN
    rw [filled_low (by omega) (by omega),if_pos rfl] at atN
    change -(1:K)=(if V-g∣V-B then 1 else 0) at atN
    rw [if_neg (fun d=>by have:=Nat.le_of_dvd (show 0<V-B by omega) d;omega)] at atN
    exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg atN).trans neg_zero))
  | true=>
    obtain ⟨pd,half,gd⟩:=ex rfl
    let D:=B/2
    have atN:=agree (B-D) (by dsimp only [D];omega)
    change (filledCoefficient (K:=K) V B).coeff (B-D)=(exceptionalCoefficient (K:=K) B D V g).coeff (B-D) at atN
    have db:D<B:=by dsimp only [D];omega
    rw [filled_low (by omega) (by omega),if_neg (show B-D≠V-B by omega),exceptional_low gd db (by omega) (by omega)
      (by omega) (by omega) (by omega),if_neg (show B-D≠B-g by omega),if_pos rfl,sub_eq_add_neg,zero_add] at atN
    exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg atN.symm).trans neg_zero))

end MZV.ThakurGauss
