import ThakurBinaryRankOneRetention
import ThakurExceptionalComparison

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
variable (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length
local notation "R" => Coefficient C.one C.domain
local notation "θ" => theta C.one C.domain
local instance {T:Type u} [CutoffRing T] (o:(1:T)≠0) (d:DomainLaw T) : CutoffRing (Coefficient o d) := ambientRing o d
include h sp zr lr

/-- Comparison at any Taylor index below the common weight, through the
full rank-one precision of the smaller forcing. -/
theorem binary_tail_jet_agreement {P I J:Word} {a b v:Nat}
    (pi:Positive I) (pj:Positive J) (ni:I≠[]) (nj:J≠[]) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (S T:Poly R)
    (rs:Represents C.one C.domain C.large I.sum (fun n=>cutoff (powerSum C.A) n I) S)
    (rt:Represents C.one C.domain C.large J.sum (fun n=>cutoff (powerSum C.A) n J) T)
    (above:v<a+1+I.sum) (col:FamilyCollision C P I J a b) (J1 J2:Series K)
    (ep:((firstChart C.one C.domain).cast (headPoly C.one C.domain C.large a*S)).coeff v=(incl C.one C.domain).cast J1)
    (eq:((firstChart C.one C.domain).cast (headPoly C.one C.domain C.large b*T)).coeff v=(incl C.one C.domain).cast J2) :
    ∀n,n<min (next (a+1)+level I) (next (b+1)+level J) → J1.coeff n=J2.coeff n := by
  let L:=min (next (a+1)+level I) (next (b+1)+level J)
  have chart {U:Word} {j:Nat} (pu:Positive U) (nu:U≠[]) (eu:Weak.Eulerian C.A U)
      (Q:Poly R) (rep:Represents C.one C.domain C.large U.sum (fun n=>cutoff (powerSum C.A) n U) Q)
      (le:L≤next (j+1)+level U) :
      ChartBound C.one C.domain ((dilate (powK θ q₀)).cast ((headPoly C.one C.domain C.large j).val*Q.val))
        ((L:Int)-(q₀*(j+1+U.sum):Nat)) := by
    have all (U' T':Word) (cut:U=U'++T') (_:T'≠[]):Weak.Eulerian C.A T' :=
      C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pu cut eu
    have left:=(binary_rank_one_head C.one C.domain C.A size j).1
    have right:=binary_rank_one_bound C.one C.domain C.A size nu pu all Q rep
    rw [ScalarMap.mul]
    apply chart_mono C.one C.domain (chart_mul C.one C.domain left right)
    change (L:Int)-(q₀*(j+1+U.sum):Nat)≤((next (j+1):Int)-(2*(j+1):Nat))+((level U:Int)-(2*U.sum:Nat))
    rw [size,Nat.mul_add];omega
  obtain ⟨lam,nz,line⟩:=col.forward
  have scalar:lam=1:=by
    have x:=fermat C.A C.one C.domain nz;rw [size] at x;change lam*1=1 at x;simpa only [mul_one] using x
  rw [scalar] at line
  have agr:=strict_jet_agreement_head C.one C.domain C.A prime_two (f:=1) size C.large a b I.sum J.sum v L I J ni nj S T
    rs rt col.weight above (chart pi ni ei S rs (Nat.min_le_left ..)) (chart pj nj ej T rt (Nat.min_le_right ..)) J1 J2 ep eq 1 C.one line
  intro n hn;simpa only [one_mul] using agr n hn

end MZV.ValueAlgebra.Context
