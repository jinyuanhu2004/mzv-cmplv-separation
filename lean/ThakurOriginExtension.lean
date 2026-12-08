import ThakurOriginGauge

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts CarlitzCutoffInterpolation
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

theorem origin_unit (P : Poly R) (bd : ChartBound one hd ((dilate θ).cast P.val) 0)
    (eq : (Polynomial.evaluate θ).cast P=1) : AtOrigin one hd P 0 :=
  ⟨bd,TaylorOrder.unit one hd (reflection_bound one hd (scaledPoly one hd θ P) bd) ((first_constant one hd P).trans eq)⟩

theorem origin_product {n : Nat} {U P : Poly R} (u : AtOrigin one hd U 0) (p : AtOrigin one hd P n) :
    AtOrigin one hd (U*P) n := by
  constructor
  · change ChartBound one hd ((dilate θ).cast (U.val*P.val)) 0
    rw [(dilate θ).mul];exact chart_mul one hd u.1 p.1
  · rw [(firstChart one hd).mul];exact TaylorOrder.multiply_unit one hd u.2 p.2

variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length

include hp size

theorem origin_head_unit (k : Nat) : AtOrigin one hd (headPoly one hd hq k) 0 := by
  apply origin_unit one hd
  · rw [head_val,chart_dilation]
    exact (origin_head one hd A hp size hq k).actual one hd
  · rw [head_at]
    have eq:=actual_interpolation one hd A hp size hq 0 k
    change interpolator (nodes one hd hq) θ k=powK (1:R) (k+1)*(incl one hd).cast (powerSum A 0 (k+1)) at eq
    rw [pow_one_base,powerSum_zero,(incl one hd).one,one_mul] at eq
    exact eq

theorem origin_extension (k t n : Nat) (S : Nat→Series K) (U : Poly R)
    (rep : Represents one hd hq t S U) (j : AtOrigin one hd U n) (v : Series K)
    (lim : Carlitz.Analytic.Weak.Limit (degreeSum (fun i=>powerSum A i (k+1)*S i)) v)
    (per : Carlitz.Analytic.Jets.PeriodLine q₀ (k+1+t) v) (dvd : q₀-1∣k+1+t) :
    let w:=k+1+t; let Xn:=fun i=>powerSum A i (k+1)*S i
    ∃ G H,Represents one hd hq w (degreeSum Xn) G ∧
      Represents one hd hq w (fun i=>degreeSum Xn (i+1)) H ∧
      (S 0=0 → AtOrigin one hd G n) ∧ (S 0=1 → AtOrigin one hd H 0) ∧
      (∀i,i<w→((firstChart one hd).cast G).coeff i=0) := by
  let w:=k+1+t
  let Xn:=fun i=>powerSum A i (k+1)*S i
  let F:=headPoly one hd hq k*U
  have fr:=origin_product one hd (origin_head_unit one hd A hp size hq k) j
  obtain ⟨⟨g,bg,rg,eq⟩,node⟩:=head_gauge one hd A hp size hq k t S U rep.1 rep.2.1 rep.2.2 v lim per
  let b:=w/(q₀-1)
  let P : Poly R:=⟨g,b,bg⟩
  let G:=strictPolynomial one hd w P
  let H : Poly R:=⟨spread q₀ g,q₀*b,spread_bound g bg⟩
  have wk : w=(q₀-1)*b:=(Nat.mul_div_cancel' dvd).symm
  have pw : 0<w:=by dsimp[w];omega
  have ghs:=finite_gauge_nodes one hd hq pw F Xn g bg rg eq node
  have cg:=origin_gauge one hd hq pw wk P F bg eq fr.1
  have eH : H=G+F:=by apply Subtype.ext;change spread q₀ g=G.val+F.val;rw [strict_series];exact eq
  have f0 : (Polynomial.evaluate θ).cast F=(incl one hd).cast (S 0) := by
    have h:=node 0
    change _=powK (1:R) w*(incl one hd).cast (powerSum A 0 (k+1)*S 0) at h
    rw [pow_one_base,one_mul,powerSum_zero,one_mul] at h;exact h
  refine ⟨G,H,ghs.1,ghs.2,?_,?_,first_strict_vanish one hd P⟩
  · intro z
    exact ⟨cg.1,TaylorOrder.transfer one hd (cg.2 (by rw [f0,z,(incl one hd).zero])) (fr.2.negate one hd)⟩
  · intro u
    apply origin_unit one hd
    · rw [eH];change ChartBound one hd ((dilate θ).cast (G.val+F.val)) 0
      rw [(dilate θ).add];exact chart_add one hd cg.1 fr.1
    · have h:=ghs.2.2.2 0
      change (Polynomial.evaluate θ).cast H=powK (1:R) w*(incl one hd).cast (0+powerSum A 0 (k+1)*S 0) at h
      simp only [pow_one_base,powerSum_zero,one_mul,zero_add,u,(incl one hd).one] at h
      exact h

end MZV.ThakurGauss
