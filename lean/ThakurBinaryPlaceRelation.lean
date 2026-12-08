import ThakurLocalSpecialization
import ThakurBinaryPoleProduct

namespace MZV.ThakurVisibility.BinaryPrime
open ValueAlgebra Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace TerminalLucas
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] {k : Nat}

theorem Place.alpha_unit (P : Place K k) (pk : 2≤k) : HasUnitInverse P.α := by
  apply unit_factor _ (P.lower 1 (by decide) pk)
  refine ⟨P.α+1,?_⟩
  change powK P.α 2+P.α=P.α*(P.α+1)
  simp only [powK,mul_one,mul_add]

noncomputable def Place.x (P : Place K k) (pk : 2≤k) := (P.alpha_unit pk).choose

theorem Place.alpha_x (P : Place K k) (pk : 2≤k) : P.α*P.x pk=1 := (P.alpha_unit pk).choose_spec

theorem Place.obstacle_unit (P : Place K k) (pk : 2≤k) (r : Nat) :
    HasUnitInverse (powK (powK P.α 2) r*((P.α+powK P.α 2)*(powK P.α 2+powK P.α 4))) := by
  have u:=P.lower 1 (by decide) pk
  change HasUnitInverse (powK P.α 2+P.α) at u
  rw [add_comm] at u
  have vv:=unit_pow u 2
  rw [(binary_frobenius P.characteristic).add,pow_iters] at vv
  exact unit_mul (unit_pow (unit_pow (P.alpha_unit pk) 2) r) (unit_mul u vv)

variable (one : (1:K)≠0) (hd : DomainLaw K)
local notation "S" => Coefficient one hd
local instance : CutoffRing S := ambientRing one hd
local notation "θ" => theta one hd

def sourceMap : ScalarMap (Poly K) S := map_comp (incl one hd) Polynomial.incl
noncomputable def targetMap (P : Place K k) (pk : 2≤k) : ScalarMap (Poly K) P.R :=
  map_comp (Polynomial.evaluate (P.x pk)) (ThakurGauss.coefficientMap P.constants)

noncomputable def Place.rel (P : Place K k) (pk : 2≤k) (a : S) (b : P.R) :=
  Regular (sourceMap one hd) (targetMap P pk) a b

theorem Place.laws (P : Place K k) (pk : 2≤k) : RingRelation (P.rel one hd pk) :=
  regular_rel _ _

theorem Place.functional (P : Place K k) (pk : 2≤k) {a : S} {z v : P.R}
    (az : P.rel one hd pk a z) (av : P.rel one hd pk a v) : z=v :=
  regular_functional _ _ (fun h=>Subtype.ext (ValueAlgebra.embed_injective one hd h)) az av

theorem Place.theta (P : Place K k) (pk : 2≤k) : P.rel one hd pk θ P.α := by
  have v:=regular_value (sourceMap one hd) (targetMap P pk) (Polynomial.Z : Poly K)
  change Regular _ _ ((incl one hd).cast (CarlitzSubspace.X 1)) ((Polynomial.evaluate _).cast ((ThakurGauss.coefficientMap _).cast Polynomial.Z)) at v
  rw [ThakurGauss.coefficientMap_Z,Polynomial.eval_Z] at v
  exact regular_inverse _ _ v ((mul_comm ..).trans (theta_x one hd)) ((mul_comm ..).trans (P.alpha_x pk))

theorem Place.inverse_bracket (P : Place K k) (pk : 2≤k) (i : Nat) (hi : i+1<k) :
    ∃z,P.rel one hd pk ((nodes one hd (by decide : 1<2)).inv i) z ∧
      factor P.α (i+1)*z=1 := by
  let N:=nodes one hd (by decide : 1<2)
  obtain ⟨z,eq⟩:=P.lower (i+1) (by omega) hi
  have relB : P.rel one hd pk (bracket 2 θ (i+1)) (factor P.α (i+1)):=by
    rw [bracket,iterate_power]
    exact BinaryPole.map_diff (P.laws one hd pk) (BinaryPole.map_pow (P.laws one hd pk) (P.theta one hd pk) _) (P.theta one hd pk) P.characteristic
  exact ⟨z,regular_inverse _ _ relB (N.unit i) eq,eq⟩

end MZV.ThakurVisibility.BinaryPrime
