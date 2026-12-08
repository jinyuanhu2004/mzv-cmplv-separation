import ThakurBinaryFiniteErrors

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

noncomputable def main (A : Alphabet K) (b c : Nat) : R := xp c*baseTerm one dom A b*infinite one dom A c
noncomputable def errHead (A : Alphabet K) (b c n : Nat) : R :=
  powK θ (n*(b+c))*(xp c*remainder one dom A b n*finite one dom A c n)
noncomputable def errTail (A : Alphabet K) (b c n : Nat) : R :=
  powK θ (n*(b+c))*(xp c*baseTerm one dom A b*(infinite one dom A c-finite one dom A c n))

theorem main_order (A : Alphabet K) (b c : Nat) (bp : 0<b) :
    FractionOrder dom (main one dom A b c) (c:Int) := by
  simpa only [Int.add_zero] using fracOrder_mul one dom (fracOrder_mul one dom (xp_order one dom c)
    (base_order one dom A bp)) (unit_infinite one dom A c)

theorem head_zero (A : Alphabet K) (b c : Nat) : errHead one dom A b c 0=0 := by
  unfold errHead;rw [show finite one dom A c 0=0 from (incl one dom).zero,mul_zero,mul_zero]

theorem head_order (A : Alphabet K) (size : A.elems.length=2) (b c n : Nat)
    (bp : 0<b) (cp : 0<c) (np : 0<n) :
    FractionOrder dom (errHead one dom A b c n) ((c+b+degreeOrder A one dom b n:Nat)-(n*(b+c):Nat):Int) := by
  have r:=fracOrder_mul one dom (theta_power_order one dom (n*(b+c)))
    (fracOrder_mul one dom (fracOrder_mul one dom (xp_order one dom c) (remainder_order one dom A size b n bp))
      (unit_finite one dom A c n cp np))
  exact (show -((n*(b+c):Nat):Int)+((c:Int)+((b+degreeOrder A one dom b n:Nat):Int)+0)=((c+b+degreeOrder A one dom b n:Nat):Int)-((n*(b+c):Nat):Int) by omega) ▸ r

theorem tail_order (A : Alphabet K) (size : A.elems.length=2) (b c n : Nat) (bp : 0<b) (cp : 0<c) :
    FractionOrder dom (errTail one dom A b c n) ((c+degreeOrder A one dom c n:Nat)-(n*(b+c):Nat):Int) := by
  have r:=fracOrder_mul one dom (theta_power_order one dom (n*(b+c)))
    (fracOrder_mul one dom (fracOrder_mul one dom (xp_order one dom c) (base_order one dom A bp))
      (actual_tail one dom A size c n cp))
  exact (show -((n*(b+c):Nat):Int)+((c:Int)+0+(degreeOrder A one dom c n:Int))=((c+degreeOrder A one dom c n:Nat):Int)-((n*(b+c):Nat):Int) by omega) ▸ r

noncomputable def correction (A : Alphabet K) (b c n : Nat) : R :=
  powK θ (n*(b+c))*main one dom A b c+errHead one dom A b c n+errTail one dom A b c n

theorem degree_product (A : Alphabet K) (size : A.elems.length=2) (b c n : Nat) (bp : 0<b) (cp : 0<c) :
    Star one dom (degree one dom A b n*finite one dom A c n) (correction one dom A b c n) := by
  let B:=baseTerm one dom A b;let U:=remainder one dom A b n
  let Z:=infinite one dom A c;let F:=finite one dom A c n
  have pair:=(degree_reversal one dom A size b n bp).mul one dom (singleton_reversal one dom A size n c cp)
  change Star one dom _ ((powK θ (n*b)*(B+U))*(powK θ ((n-1)*c)*F)) at pair
  let L:=powK θ (n*(b+c))
  have split : correction one dom A b c n=L*(xp c*((B+U)*F)) := by
    change L*(xp c*B*Z)+L*(xp c*U*F)+L*(xp c*B*(Z-F))=_
    rw [←mul_add,←mul_add,sub_eq_add_neg,neg_same one dom A size,mul_add (xp c*B) Z F]
    have drop : xp c*B*Z+xp c*U*F+(xp c*B*Z+xp c*B*F)=(xp c*B*Z+xp c*B*Z)+(xp c*U*F+xp c*B*F) := by ac_rfl
    rw [drop,char_two one dom A size,zero_add,add_mul,mul_add (xp c)]
    congr 1;ac_rfl
  rw [split];dsimp only [L]
  cases n with
  | zero=>
    have f:F=0:=(incl one dom).zero
    rw [f,mul_zero,mul_zero,mul_zero];rwa [f,mul_zero,mul_zero] at pair
  | succ n=>
    have rel:powK θ ((n+1)*(b+c))*xp c=powK θ ((n+1)*b)*powK θ (n*c) := by
      rw [Nat.mul_add,FieldMoments.pow_add,Nat.succ_mul n c,FieldMoments.pow_add,mul_assoc,
        mul_assoc,show powK θ c*xp c=1 from theta_exponents one dom c,mul_one]
    rw [←mul_assoc,rel]
    change Star one dom _ ((powK θ ((n+1)*b)*(B+U))*(powK θ (n*c)*F)) at pair
    have e : powK θ ((n+1)*b)*powK θ (n*c)*((B+U)*F)=(powK θ ((n+1)*b)*(B+U))*(powK θ (n*c)*F) := by ac_rfl
    rw [e];exact pair

/-- Reversal of every finite double cutoff, decomposed into its singular
geometric term and two errors of precisely known order. -/
theorem double_reversal (A : Alphabet K) (size : A.elems.length=2) (b c n : Nat) (bp : 0<b) (cp : 0<c) :
    Star one dom ((incl one dom).cast (cutoff (powerSum A) n [b,c])) (degreeSum (correction one dom A b c) n) := by
  induction n with
  | zero=>exact Star.zeroV one dom
  | succ n ih=>
    rw [cutoff_succ_cons,(incl one dom).add,(incl one dom).mul,degreeSum]
    exact ih.add one dom (degree_product one dom A size b c n bp cp)

end MZV.ThakurVisibility.BinaryPlace
