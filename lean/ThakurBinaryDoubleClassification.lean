import ThakurBinaryPoleSpecialization
import ThakurBinaryPlaceRelation
import ThakurBinaryDoubleShapes

namespace MZV.ThakurVisibility.BinaryDouble
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzInterpolationAmbient ValueAlgebra BinaryPrime
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom
include one dom

/-- No odd-odd pair (2^k−1, 2^k+1) is Eulerian at binary level for k≥3.
The finite place, the normalized residue and its gauge obstruction are all derived. -/
theorem odd_obstruction (A : Alphabet K) (size : A.elems.length=2) : OddObstruction A := by
  intro k hk
  let r:=k-3
  have kr:k=r+3:=by dsimp [r];omega
  let P:=finite_place A one dom size k (by omega)
  have pk:2≤k:=by omega
  let u : Nat→P.R:=fun i=>if h:i+1<k then (P.inverse_bracket one dom pk i h).choose else 1
  have good (i : Nat) (hi:i<r+2) : P.rel one dom pk ((nodes one dom (by decide : 1<2)).inv i) (u i) ∧
        HasUnitInverse (u i) := by
    have small:i+1<k:=by omega
    dsimp only [u];rw [dif_pos small]
    obtain ⟨rel,unit⟩:=(P.inverse_bracket one dom pk i small).choose_spec
    exact ⟨rel,_,(mul_comm ..).trans unit⟩
  have fix:powK P.α (2^(r+3))=P.α:=by rw [←kr];exact P.fixed
  rw [kr]
  exact BinaryPole.exclude_at_place one dom A size r P.α u (P.laws one dom pk) (P.functional one dom pk)
    (P.theta one dom pk) P.characteristic fix (fun i hi=>(good i hi).1) (fun i hi=>(good i hi).2)
    (unit_nz P.nontrivial (P.obstacle_unit pk r))

/-- The five primitive patterns exhaust all positive binary Eulerian doubles,
up to multiplication of both entries by the same power of two. -/
theorem classification_necessity (A : Alphabet K) (size : A.elems.length=2) {b c : Nat}
    (bp : 0<b) (cp : 0<c) (eu : Weak.Eulerian A [b,c]) :
    ∃s b₀ c₀,b=2^s*b₀ ∧ c=2^s*c₀ ∧ PrimitiveShape b₀ c₀ :=
  strict_shapes one dom A size (odd_obstruction one dom A size) bp cp eu

end MZV.ThakurVisibility.BinaryDouble
