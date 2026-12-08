import ThakurGaussTheorem
import CarlitzCanonicalGauss
import CarlitzPolynomialEvaluation
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient PacketCoefficients Packets ValueAlgebra CarlitzCanonical
variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd
local notation "R" => Coefficient one hd

noncomputable def chartPolynomial {q : Nat} (hq : 1<q) (d k : Nat) : Polynomial.Poly R :=
  interpolator (mapNodes Polynomial.consts (nodes one hd hq))
    (Polynomial.consts.cast (iterate q (theta one hd) d)*Polynomial.Z) k

theorem chartPolynomial_series {q : Nat} (hq : 1<q) (d k : Nat) :
    (chartPolynomial one hd hq d k).val=chart one hd hq d k := by
  change (@Polynomial.incl R _).cast _=_
  rw [chartPolynomial,map_interpolator]
  have eq (z : R) : constants.cast z*X 1=monomial 1 z := by
    apply Series.ext;funext n
    change (monomial 0 z*X 1).coeff n=_
    rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
    change z*(if n=1 then 1 else 0)=if n=1 then z else 0
    split <;> first | exact mul_one _ | exact mul_zero _
  change interpolator (mapNodes constants (nodes one hd hq)) (constants.cast _*X 1) k=_
  rw [eq];rfl

theorem chartPolynomial_one {q : Nat} (hq : 1<q) (d k : Nat) :
    (Polynomial.evaluate (1:R)).cast (chartPolynomial one hd hq d k)=interpolator (nodes one hd hq) (iterate q (theta one hd) d) k := by
  rw [chartPolynomial,map_interpolator,(Polynomial.evaluate _).mul,Polynomial.eval_const,Polynomial.eval_Z,mul_one]
  congr 1
  cases nodes one hd hq with
  | mk t iv u => simp only [mapNodes,Polynomial.eval_const]

theorem value_one_bound (G : Polynomial.Poly R) {v : Int} (hg : ChartBound one hd G.val v) :
    Lower one hd ((Polynomial.evaluate (1:R)).cast G) v := by
  obtain ⟨M,b⟩ := G.property
  change Lower one hd (Polynomial.chosenValue 1 G) v
  rw [Polynomial.value_eq 1 G b]
  change Lower one hd (degreeSum (fun i=>G.val.coeff i*powK (1:R) i) (M+1)) v
  simp only [pow_one_base,mul_one]
  have terms (m : Nat) : Lower one hd (degreeSum G.val.coeff m) v := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih => exact ih.add one hd (hg m)
  exact terms _

theorem all_charts_exact (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (d k : Nat) :
    let v : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree A.elems.length d*(k+1):Nat)
    LeastChart one hd (chart one hd hq d k) v ∧ FractionOrder hd
      ((Polynomial.evaluate (1:R)).cast (chartPolynomial one hd hq d k)) v := by
  let P := chartPolynomial one hd hq d k
  let v : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree A.elems.length d*(k+1):Nat)
  have atOne : FractionOrder hd ((Polynomial.evaluate (1:R)).cast P) v := by
    rw [chartPolynomial_one];exact evaluation_order one hd A hp size hq d k
  refine ⟨⟨all_charts one hd A hp size hq d k,?_⟩,atOne⟩
  apply Classical.byContradiction
  intro missing
  change ¬∃i,FractionOrder hd ((chart one hd hq d k).coeff i) v at missing
  have bound := all_charts one hd A hp size hq d k
  have more : ChartBound one hd P.val (v+1) := by
    rw [chartPolynomial_series];intro i
    rcases bound i with ze|⟨j,ord,le⟩
    · exact Or.inl ze
    · have ne : j≠v := fun eq=>missing ⟨i,eq ▸ ord⟩
      exact Or.inr ⟨j,ord,by change v≤j at le;omega⟩
  have imp := exact_le_lower one hd atOne (value_one_bound one hd P more)
  omega

end MZV.ThakurGauss
