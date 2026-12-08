import ThakurSingletonMatched
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq one hd

/-- A strict residual period forces two arbitrary represented tail orders
to agree whenever their smaller Taylor order is below the common weight. -/
theorem strict_order_agreement (a b : Nat) {t u i j : Nat} (I J : Word) (ni : I≠[]) (nj : J≠[]) (c : K) (nz : c≠0)
    (P Q : Poly R) (rp : Represents one hd hq t (fun n=>cutoff (powerSum A) n I) P)
    (rq : Represents one hd hq u (fun n=>cutoff (powerSum A) n J) Q)
    (ip : AtOrigin one hd P i) (jq : AtOrigin one hd Q j) (wt : a+1+t=b+1+u)
    (per : Analytic.Jets.PeriodLine q₀ (a+1+t) (strictResidual A (a+1) (b+1) I J c)) :
    i=j ∨ (a+1+t≤i ∧ a+1+t≤j) := by
  let F:=headPoly one hd hq a*P
  let G:=headPoly one hd hq b*Q
  let z:=(base one hd).cast c
  let H:=F-Polynomial.consts.cast z*G
  let D:=dilate θ
  let E:=firstChart one hd
  have fO:=origin_product one hd (origin_head_unit one hd A hp size hq a) ip
  have gO:=origin_product one hd (origin_head_unit one hd A hp size hq b) jq
  have co:=constant_order one hd nz
  have lc : Lower one hd z 0:=Or.inr ⟨0,co,Int.le_refl _⟩
  have gc:=chart_mul one hd (chart_monomial one hd co 0) gO.1
  rw [Int.zero_add] at gc
  have integ : ChartBound one hd (D.cast H.val) 0 := by
    change ChartBound one hd (D.cast (F.val-Lift z*G.val)) 0
    rw [map_sub,D.mul,dilate_lift,sub_eq_add_neg];exact chart_add one hd fO.1 (chart_neg one hd gc)
  obtain ⟨gauge,zero⟩:=strict_difference_gauge one hd A hp size hq a b I J c P Q rp rq wt per
  have diff (k : Nat) (kw:k<a+1+t) : Lower one hd ((E.cast F).coeff k-z*(E.cast G).coeff k) 1 := by
    have h:=origin_forcing_small one hd hq (by omega:0<a+1+t) H gauge integ (zero ni nj) k kw
    change Lower one hd ((E.cast (F-Polynomial.consts.cast z*G)).coeff k) 1 at h
    have scalar : E.cast (Polynomial.consts.cast z)=Lift z := by
      change (reflectPoly one hd).cast ((scaleMap one hd θ).cast (Polynomial.consts.cast z))=_
      rw [scale_const];exact subst_const ..
    rw [map_sub,E.mul (Polynomial.consts.cast z) G,scalar] at h
    change Lower one hd ((E.cast F).coeff k-(Lift z*E.cast G).coeff k) 1 at h
    rwa [lift_coeff] at h
  by_cases eq : i=j
  · exact Or.inl eq
  right
  by_cases cmp : i<j
  · suffices ok:a+1+t≤i by omega
    apply Nat.le_of_not_lt;intro iw
    have small:=lc.mul one hd (gO.2.before i cmp)
    have ord:=lower_sub one hd fO.2.leading small (by decide:(0:Int)<0+1)
    have impossible:=exact_le_lower one hd ord (diff i iw);omega
  · suffices ok:a+1+t≤j by omega
    apply Nat.le_of_not_lt;intro jw
    have lead:=fracOrder_mul one hd co gO.2.leading
    have ord:=sub_lower one hd (fO.2.before j (by omega)) lead (by decide:(0:Int)+0<1)
    have impossible:=exact_le_lower one hd ord (diff j jw);omega

/-- The actual strict residual determines the full terminal order, for
arbitrary positive tails all of whose nonempty suffixes are Eulerian. -/
theorem strict_terminal_equality (a b C D : Nat) (U V : Word)
    (pi : Positive (U++[(q₀-1)*C])) (pj : Positive (V++[(q₀-1)*D]))
    (ei : ∀u T,U++[(q₀-1)*C]=u++T→T≠[]→Thakur.Weak.Eulerian A T)
    (ej : ∀u T,V++[(q₀-1)*D]=u++T→T≠[]→Thakur.Weak.Eulerian A T)
    (c : K) (nz : c≠0) :
    let I:=U++[(q₀-1)*C];let J:=V++[(q₀-1)*D]
    a+1+I.sum=b+1+J.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J c) →
    Terminal.terminalOrder p q₀ C=Terminal.terminalOrder p q₀ D := by
  dsimp only;intro wt per
  obtain ⟨P,rp,op⟩:=strict_origin one hd A hp size hq U C pi ei
  obtain ⟨Q,rq,oq⟩:=strict_origin one hd A hp size hq V D pj ej
  rcases strict_order_agreement one hd A hp size hq a b _ _ (by simp) (by simp) c nz P Q rp rq op oq wt per with o|lo
  · exact o
  have pf : 0<f := by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
  obtain ⟨k,ef⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
  have shift : p∣q₀:=⟨p^k,by rw [size,ef,Nat.pow_succ']⟩
  simp only [WordConvolution.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at wt lo
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt;intro lt
    have cut:=Terminal.terminalOrder_interval hp.1 (by omega:0<q₀) shift lt;omega
  · apply Nat.le_of_not_lt;intro lt
    have cut:=Terminal.terminalOrder_interval hp.1 (by omega:0<q₀) shift lt;omega

end MZV.ThakurGauss

