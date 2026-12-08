import ThakurCriticalRootProfiles
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded bounded_mul)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

theorem order_respects_layer {P F : Series R} {v : Int} (h : AgreeAt one hd P F v) (i : Nat)
    (o : FractionOrder hd (P.coeff i) v) : FractionOrder hd (F.coeff i) v := by
  have t:=lower_sub one hd o (h i) (by omega : v<v+1)
  have flip : P.coeff i-(P.coeff i-F.coeff i)=F.coeff i := by
    have e:=sub_chain (P.coeff i) (F.coeff i) (P.coeff i)
    have neg : F.coeff i-P.coeff i= -(P.coeff i-F.coeff i) := by
      apply neg_unique;rw [add_comm,e,sub_eq_add_neg,add_neg]
    rw [sub_eq_add_neg,←neg,add_comm,sub_plus]
  change FractionOrder hd (P.coeff i-(P.coeff i-F.coeff i)) _ at t
  rwa [flip] at t

theorem root_scaled {P : Poly R} {y : R} {m : Nat} (div : HasRoot P y m) :
    ∃T : Series R,∃b,Bounded T b ∧ (dilate y).cast P.val=powK (nodeFactor 1 (1:R)) m*T := by
  obtain ⟨Q,eq⟩:=div
  let D:=dilate y
  let U : Poly R:=powK (Polynomial.consts.cast y) m*(scaledPoly one hd y Q)
  obtain ⟨b,bd⟩:=U.property
  refine ⟨U.val,b,bd,?_⟩
  rw [eq]
  change D.cast ((powK (lin y) m).val*Q.val)=_
  rw [D.mul,show (powK (lin y) m).val=powK (nodeFactor 1 y) m from (@Polynomial.incl R _).pow _ _,D.pow]
  have single : D.cast (nodeFactor 1 y)=nodeFactor 1 (1:R)*Lift y := by
    rw [nodeFactor,map_sub,dilate_lift,dilate_x,nodeFactor,sub_mul,show Lift (1:R)=(1:Series R) from rfl,one_mul,mul_comm (X 1)]
  rw [single,pow_mul,mul_assoc]
  congr 1
  change _=(powK (Polynomial.consts.cast y) m).val*_
  rw [show (powK (Polynomial.consts.cast y) m).val=powK (Lift y) m from (@Polynomial.incl R _).pow _ _]
  rfl

private theorem at_monomial {u i : Nat} (c : R) (x : Series R) (ne : i≠u) :
    (monomial u c-x).coeff i= -x.coeff i := by
  change (if i=u then c else 0)-_=_
  rw [if_neg ne,sub_eq_add_neg,zero_add]

/-- A shifted and rescaled critical head has the same terminal width
bound. Arbitrary factors in the mixed cutoff contribute one monomial
at their lowest valuation. -/
theorem shifted_head_width (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (d k u M m : Nat) (eu : (A.elems.length-1)*u=A.elems.length*(k+1))
    {c b : R} {β : Int} (cv : FractionOrder hd c β) (G : Series R) :
    let q:=A.elems.length
    let h:=chart one hd hq d k
    let s : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)+β
    ChartBound one hd G s →
    AgreeAt one hd G (monomial (M+u) b-monomial M c*h) s →
    (∃T : Series R, ∃B, Bounded T B ∧ G=powK (nodeFactor 1 (1:R)) m*T) →
      (q^d-1)*m≤degreeOrder A one hd (k+1) d := by
  dsimp only
  let q:=A.elems.length
  let h:=chart one hd hq d k
  let v : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)
  let s:=v+β
  let F:=monomial (M+u) b-monomial M c*h
  intro bound close root
  change AgreeAt one hd G F s at close
  have hb : q*k/(q-1)<u := by
    have lt : q*k<(q-1)*u := by dsimp only [q];rw [eu,Nat.mul_succ];omega
    exact (Nat.div_lt_iff_lt_mul (by dsimp [q];omega)).mpr (by simpa [Nat.mul_comm] using lt)
  have wh : Bounded h (q*k/(q-1)):=chart_degree_bound one hd hq d k
  have zero (i : Nat) (outside : i<M ∨ M+u<i) : F.coeff i=0 := by
    rw [show F=monomial (M+u) b-monomial M c*h from rfl,at_monomial one hd b (monomial M c*h) (show i≠M+u by omega),monomial_mul_coeff]
    by_cases le : M≤i
    · rw [if_pos le,wh _ (by omega),mul_zero,neg_zero]
    · rw [if_neg le,neg_zero]
  have inner (j : Nat) (e : j≠u) : F.coeff (M+j)= -(c*h.coeff j) := by
    rw [show F=monomial (M+u) b-monomial M c*h from rfl,at_monomial one hd b (monomial M c*h) (show M+j≠M+u by omega),monomial_mul_coeff,if_pos (by omega)]
    rw [show M+j-M=j by omega]
  have gs : LeastChart one hd G s := by
    refine ⟨bound,?_⟩
    obtain ⟨j,jo⟩:=(all_charts_exact one hd A hp size hq d k).1.attained
    have oo : FractionOrder hd (h.coeff j) v:=jo
    have jl : j<u := by
      by_cases le : j<u
      · exact le
      · exact False.elim (fracOrder_nonzero one hd oo (wh j (by omega)))
    have ord:=fracOrder_neg one hd (fracOrder_mul one hd cv oo)
    rw [Int.add_comm β v] at ord
    refine ⟨M+j,order_respects_layer one hd (agree_symm one hd close) (M+j) ?_⟩
    rw [inner j (by omega)];exact ord
  obtain ⟨T,b,bt,eg⟩:=root
  have trivial : AgreeAt one hd G (powK (nodeFactor 1 (1:R)) m*T) s := by
    unfold AgreeAt;rw [←eg,sub_eq_add_neg,add_neg];exact fun _=>Or.inl rfl
  obtain ⟨l,r,ol,orr,wide⟩:=multiplicity_width one hd gs bt trivial
  have ol':=order_respects_layer one hd close _ ol
  have or':=order_respects_layer one hd close _ orr
  have lim (i : Nat) (o : FractionOrder hd (F.coeff i) s) : M≤i ∧ i≤M+u := by
    by_cases e : i<M ∨ M+u<i
    · exact False.elim (fracOrder_nonzero one hd o (zero i e))
    · omega
  have ll:=lim l ol'
  have rr:=lim r or'
  let j:=l-M
  have lj : l=M+j:=by dsimp only [j];omega
  have jbounds : j+m≤u :=by omega
  have low : (q^d-1)*u≤degreeOrder A one hd (k+1) d+(q^d-1)*j := by
    by_cases eq : j=u
    · rw [eq];omega
    · rw [lj,inner j eq] at ol'
      have scal : Lower one hd c β:=Or.inr ⟨_,cv,Int.le_refl _⟩
      have bnd:=exact_le_lower one hd ol' ((scal.mul one hd (chart_index_lower one hd hq d k j)).neg one hd)
      change β+(-(((q^d-1)*j:Nat):Int))≤(degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)+β at bnd
      have D : ellDegree q d*(k+1)=(q^d-1)*u := by
        have cost:=ell_cost hq d
        have pos:=Nat.pow_pos (n:=d) (show 0<q by dsimp [q];omega)
        have e : (q-1)*ellDegree q d=q*(q^d-1) := by
          have s : q*(q^d-1)+q=q*q^d := by rw [←Nat.mul_succ,show (q^d-1).succ=q^d by omega]
          change (q-1)*ellDegree q d+q=q*q^d at cost;omega
        apply Nat.eq_of_mul_eq_mul_left (by dsimp [q];omega : 0<q-1)
        rw [←Nat.mul_assoc,e,Nat.mul_left_comm (q-1) (q^d-1),eu,Nat.mul_comm q (q^d-1),Nat.mul_assoc]
      rw [D] at bnd;omega
  have t:=Nat.mul_le_mul_left (q^d-1) jbounds;rw [Nat.mul_add] at t
  change (q^d-1)*m≤degreeOrder A one hd (k+1) d;omega

end MZV.ThakurGauss
