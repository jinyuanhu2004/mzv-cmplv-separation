import ThakurOriginOrder
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge CarlitzCutoffInterpolation
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

def AtOrigin (P : Poly R) (j : Nat) :=
  ChartBound one hd ((dilate θ).cast P.val) 0 ∧ TaylorOrder one hd ((firstChart one hd).cast P) j

theorem singleton_at_origin (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (C : Nat) (pos : 0<(A.elems.length-1)*C)
    (G : Poly R) (rep : Represents one hd hq ((A.elems.length-1)*C)
        (fun n=>cutoff (powerSum A) n [(A.elems.length-1)*C]) G) :
    AtOrigin one hd G (Terminal.terminalOrder p A.elems.length C) := by
  let q:=A.elems.length
  let c:=(q-1)*C
  let N:=nodes one hd hq
  let E:=comp (dilate θ) (@Polynomial.incl R _)
  have eq:=represented_singleton one hd A hp size hq pos (show q-1∣c from ⟨C,rfl⟩) G rep
  have cn : mapNodes E (mapNodes Polynomial.consts N)=mapNodes constants N := by
    cases N with
    | mk t iv u=>
      have fix (a:R) : E.cast (Polynomial.consts.cast a)=constants.cast a := dilate_lift θ a
      simp only [mapNodes,fix]
  have z : E.cast Polynomial.Z=scaledNode one hd q 0 := by
    change (dilate θ).cast (X 1)=monomial 1 θ
    rw [dilate_x];apply Series.ext;funext i;rw [lift_coeff]
    change θ*(if i=1 then 1 else 0)=(if i=1 then θ else 0)
    split <;> first | exact mul_one _ | exact mul_zero _
  have actual : (scaledPoly one hd θ G).val=cutoffCoeff (mapNodes constants N) (scaledNode one hd q 0) c := by
    change E.cast G=_;rw [eq,map_cutoffCoeff,cn,z]
  obtain ⟨P,_,ord,red⟩:=origin_singleton one hd A hp size hq C
  rw [←actual] at red
  refine ⟨red.actual one hd,?_⟩
  have h : AgreeAt one hd (scaledPoly one hd θ G).val ((translatedPolynomial one hd).cast P).val 0 := by
    rw [translatedPolynomial_val];exact red.same
  have c0:=reflection_agrees one hd _ _ h
  rw [reflect_translated] at c0
  exact TaylorOrder.transfer one hd c0 (TaylorOrder.of_scalar one hd ord)

private theorem strict_first_zero {w : Nat} (pw : 0<w) (g : Poly R) :
    (Polynomial.evaluate θ).cast (strictPolynomial one hd w g)=0 := by
  let E:=Polynomial.evaluate θ
  change E.cast (powK (lin θ) w*g)=_
  rw [E.mul,E.pow,lin_eval,sub_eq_add_neg,add_neg,pow_zero_base pw,zero_mul]

/-- At θX a lifted strict numerator is integral when its forcing is. If
the forcing vanishes at θ, its entire residue is the negative forcing residue. -/
theorem origin_gauge {q w k : Nat} (hq : 1<q) (pw : 0<w) (wk : w=(q-1)*k)
    (g F : Poly R) (bg : Bounded g.val k)
    (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (fb : ChartBound one hd ((dilate θ).cast F.val) 0) :
    let G:=strictPolynomial one hd w g
    ChartBound one hd ((dilate θ).cast G.val) 0 ∧
    ((Polynomial.evaluate θ).cast F=0 →
      AgreeAt one hd ((firstChart one hd).cast G) (-((firstChart one hd).cast F)) 0) := by
  let G:=strictPolynomial one hd w g
  let GP:=scaledPoly one hd θ G
  let FP:=scaledPoly one hd θ F
  let c:=powK θ (q*k)*g.val.coeff k
  let M:=monoPoly one hd (q*k) c
  have y0 : (Polynomial.evaluate θ).cast G=0 := strict_first_zero one hd pw g
  have l:=gauge_level_pos one hd hq (Q:=1) (by decide) wk g F bg eq 0
  simp only [show powK θ 1=θ by rw [powK,powK,mul_one]] at l
  obtain ⟨bound,shape⟩:=l (y0 ▸ Or.inl rfl) fb
  refine ⟨bound,?_⟩;intro f0
  have near : AgreeAt one hd GP.val (M-FP).val 0 := shape
  have ev:=value_one_bound one hd (GP-(M-FP)) near
  let V:=Polynomial.evaluate (1:R)
  change Lower one hd (V.cast (GP-(M-FP))) 1 at ev
  rw [map_sub,map_sub,mono_eval_one,scaled_eval,scaled_eval,y0,f0] at ev
  simp only [sub_eq_add_neg,neg_zero,add_zero,zero_add] at ev
  have small : Lower one hd c 1:=by simpa only [negneg] using ev.neg one hd
  have msmall : ChartBound one hd M.val 1 := by
    intro i;change Lower one hd (if i=q*k then c else 0) 1
    split
    · exact small
    · exact Or.inl rfl
  have step : AgreeAt one hd (M-FP).val (-FP).val 0 := by
    change AgreeAt one hd (monomial (q*k) c-FP.val) (-FP.val) 0
    rw [sub_eq_add_neg,add_comm];exact agree_add one hd msmall
  have h:=reflection_agrees one hd GP (-FP) (agree_trans one hd near step)
  rw [(reflectPoly one hd).neg] at h;exact h

end MZV.ThakurGauss
