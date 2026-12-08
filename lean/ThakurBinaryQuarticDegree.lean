import ThakurBinaryQuarticQuotientReversal

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzResidues BinaryPrime BinaryShape
open Carlitz.Analytic (Bounded bounded_X bounded_add bounded_mul bounded_pow)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K]

private theorem relax {F:Series K} {m n:Nat} (b:Bounded F m) (le:m≤n) : Bounded F n:=
  fun i hi=>b i (by omega)

private theorem poly_power_bound (A:Poly K) {m:Nat} (bd:Bounded A.val m) (t:Nat) :
    Bounded (powK A t).val (t*m):=by
  change Bounded ((@Polynomial.incl K _).cast (powK A t)) _
  rw [Polynomial.incl.pow];change Bounded (powK A.val t) _;rw [←series_pow];exact bounded_pow bd t

theorem quartic_coefficient_degree (a b c:Poly K) (ba:Bounded a.val 1) (bb:Bounded b.val 2) (bc:Bounded c.val 4)
    (i:Nat):Bounded (quarticCoefficient a b c i).val (4*i):=by
  induction i using Nat.strongRecOn with
  | ind i ih=>
    cases i with
    | zero=>rw [quarticCoefficient];exact bounded_X 0
    | succ n=>
      have cap (j:Nat) (l:j<n+1):Bounded (quarticCoefficient a b c j).val (4*n):=relax (ih j l) (by omega)
      have decideBound (j:Nat) (l:j/2<n+1) : Bounded (if j%2=0 then quarticCoefficient a b c (j/2) else 0:Poly K).val (4*n):=by
        split <;> first | exact cap _ l | intro _ _;rfl
      have v:=decideBound (n+1) (by omega)
      have u:=decideBound n (by omega)
      have x:=decideBound (n-1) (by omega)
      have bx:Bounded (if 0<n then b*(if (n-1)%2=0 then quarticCoefficient a b c ((n-1)/2) else 0) else 0:Poly K).val (2+4*n):=by
        split <;> first | exact bounded_mul bb x | intro _ _;rfl
      have inn:=bounded_add (relax u (by omega : 4*n≤2+4*n)) bx
      rw [quarticCoefficient]
      apply bounded_add
      · apply bounded_add
        · exact relax (bounded_add (relax v (by omega : 4*n≤2+4*n)) (bounded_mul bb u)) (by omega)
        · exact relax (bounded_mul ba inn) (by omega)
      · exact relax (bounded_mul bc (cap n (by omega))) (by omega)

theorem quartic_test_degree (m:Nat):
    Bounded (quarticTest (Polynomial.Z:Poly K) m).val (8*(m-1)):=by
  let Z:Poly K:=Polynomial.Z
  have bz:Bounded Z.val 1:=bounded_X 1
  have b2:Bounded (powK Z 2).val 2:=poly_power_bound Z bz 2
  have b4:Bounded (powK (powK Z 2) 2).val 4:=poly_power_bound _ b2 2
  have b8:Bounded (powK Z 8).val 8:=poly_power_bound Z bz 8
  let g:=fun i=>quarticCoefficient Z (powK Z 2) (powK (powK Z 2) 2) (m-1-i)*powK (powK Z 8) i
  have cap (d:Nat) (le:d≤m):Bounded (degreeSum g d).val (8*(m-1)):=by
    induction d with
    | zero=>intro _ _;rfl
    | succ d ih=>
      have g':Bounded (g d).val (4*(m-1-d)+d*8):=bounded_mul
        (quartic_coefficient_degree Z _ _ bz b2 b4 _) (poly_power_bound _ b8 d)
      exact bounded_add (ih (by omega)) (relax g' (by omega))
  exact cap m (Nat.le_refl _)

end MZV.ThakurVisibility.BinaryPole
