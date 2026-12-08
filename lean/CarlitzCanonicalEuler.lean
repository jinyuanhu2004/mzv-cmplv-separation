import CarlitzCanonicalNumerators
import CarlitzCutoffLimits

/-! The canonical Thakur families are Eulerian over each finite field,
from their explicit finite cutoffs. -/
namespace MZV.CarlitzCanonical
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient ValueAlgebra Joint WordCuts OrdinaryGauge
open Carlitz.Analytic (Bounded bounded_mul)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local instance : CutoffRing R := ambientRing one dom

theorem canonical_word_sum {q B g : Nat} (hq : 0<q) (gb : g≤B) (r : Nat) :
    (word q B g r).sum=B*q^r-g := by
  have su (r B : Nat) : (suffix q B r).sum+B=B*q^r := by
    induction r generalizing B with
    | zero => simp [suffix]
    | succ r ih =>
      change q*B-B+(suffix q (q*B) r).sum+B=_
      have v:=ih (q*B);have :=Nat.le_mul_of_pos_left B hq
      rw [Nat.pow_succ,show B*(q^r*q)=q*B*q^r by ac_rfl];omega
  change B-g+(suffix q B r).sum=_;have :=su r B;omega

theorem canonical_positive {q B g : Nat} (hq : 1<q) (gb : g<B) (r : Nat) :
    Positive (word q B g r) := by
  have tail (r B : Nat) (pb : 0<B) : Positive (suffix q B r) := by
    induction r generalizing B with
    | zero => intro i h;simp [suffix] at h
    | succ r ih =>
      intro i hi
      have le : B<q*B := by simpa using Nat.mul_lt_mul_of_pos_right hq pb
      rcases List.mem_cons.mp hi with e|e
      · rw [e];omega
      · exact ih _ (by omega) i e
  intro i hi;rcases List.mem_cons.mp hi with e|e
  · rw [e];omega
  · exact tail r B (by omega) i e

private theorem strict_zero_term {S : Type v} [CutoffRing S] {q : Nat} (N : Nodes S q) (y : S) (k g : Nat) :
    strictTerm N y k g 0=powK (specialPolynomial N k y) g := by
  rw [strictTerm,interpolator,if_pos rfl,one_mul]

theorem canonical_numerator (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ d,g=p^d) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (r : Nat) :
    Numerator one dom hq (B*A.elems.length^r-g) (fun n=>cutoff (powerSum A) n (word A.elems.length B g r)) := by
  let q:=A.elems.length
  let N:=nodes one dom hq
  let θ:=theta one dom
  let V:=B*q^r
  let T:=powK θ V
  let d:=fixedProduct q B T θ r
  let I:=incl one dom
  let m:=removed q B (r+1)+g*ellDegree q k
  let H:=strictTermPoly N k g 0
  let W:=windowPoly q B T (r+1)
  have bv : B≤V := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp[q];omega))
  obtain ⟨c,inv,ev⟩ := canonical_polynomial_cutoff one dom A hp size hq hg k bg r
  change ((powK θ g-T)*d)*c=1 at inv
  let P:=Polynomial.consts.cast c*(W*H)
  have costW:=removed_weight hq B (r+1)
  change (q-1)*removed q B (r+1)+B=B*q^(r+1) at costW
  rw [Nat.pow_succ,show B*(q^r*q)=q*V by dsimp[V];ac_rfl] at costW
  have costH : (q-1)*(g*ellDegree q k)+q*g=B := by
    rw [bg,show (q-1)*(g*ellDegree q k)=(q-1)*ellDegree q k*g by ac_rfl,
      ←Nat.add_mul,CarlitzInterpolation.ell_cost hq,Nat.pow_succ']
  have me : (q-1)*m=q*(V-g) := by
    dsimp only [m];rw [Nat.mul_add,Nat.mul_sub];omega
  have hB : Bounded H.val (g*ellDegree q k) := by simpa [H,headBudget] using strictTerm_bounded hq N k g 0
  have bd : Bounded P.val (q*(V-g)/(q-1)) := by
    rw [←me,Nat.mul_div_cancel_left _ (by dsimp[q];omega)]
    have b := bounded_mul (bounded_window q B T (r+1)) hB
    intro i hi;change (Lift c*(W.val*H.val)).coeff i=0;rw [lift_coeff,b i hi,mul_zero]
  let C:=rational_closed one dom
  let CS:=coefficients_closed one dom
  have rt:=theta_rational one dom
  have rT:=C.pow rt V
  have rc:=inverse_rational one dom (C.mul (C.sub (C.pow rt g) rT) (C.fixed_val q B rT rt r)) inv
  have rW : rationalCoefficients one dom W.val := by
    dsimp only [W];rw [window_coeffs];exact CS.window_val q B (lift_rational one dom rT) (variable_rational one dom 1) _
  have rH : rationalCoefficients one dom H.val := by
    dsimp only [H];rw [strictTerm_coeffs,strict_zero_term];exact CS.pow (special_rational one dom hq k) g
  refine ⟨P,bd,CS.mul (lift_rational one dom rc) (CS.mul rW rH),?_⟩
  intro n
  let y:=iterate q θ n
  let E:=Polynomial.evaluate y
  change E.cast (Polynomial.consts.cast c*(W*H))=_
  rw [E.mul,E.mul,Polynomial.eval_const,show E.cast W=window q B T y (r+1) from window_eval ..,
    show E.cast H=strictTerm N y k g 0 from strictTerm_eval ..,strict_zero_term]
  exact (ev n).symm

include one dom in
theorem canonical_eulerian (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ d,g=p^d) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (gb : g<B) (r : Nat) : Thakur.Weak.Eulerian A (word A.elems.length B g r) := by
  let q:=A.elems.length
  let w:=word q B g r
  let v:=B*q^r
  have bv : B≤v:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp[q];omega))
  have weight : w.sum=v-g := canonical_word_sum (by dsimp[q];omega) (Nat.le_of_lt gb) r
  have first : q-1∣B-g:=bg ▸ power_gap_div hq (k+1) g
  have rest : q-1∣v-B:=by dsimp only [v];rw [Nat.mul_comm];exact power_gap_div hq r B
  have even : q-1∣w.sum := weight ▸ (show (v-B)+(B-g)=v-g by omega) ▸ Nat.dvd_add rest first
  have num:=canonical_numerator one dom A hp size hq hg k bg r
  change Numerator one dom hq (v-g) (fun n=>cutoff (powerSum A) n w) at num
  rw [←weight] at num
  refine ⟨even,CarlitzCutoffLimits.euler_of_numerator one dom A hp size hq even _ _ ?_ num⟩
  intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
  exact zeta_coefficient_stable A (suffix q B r) (by omega : 0<B-g) (by omega)

end MZV.CarlitzCanonical
