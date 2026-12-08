import ThakurRetainedPeriods
import ThakurCriticalRootProfiles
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
include one hd hp size hq

set_option maxHeartbeats 900000 in
theorem retained_gauges {I J : Word} (a b k c : Nat) (s : K) (P Q : Poly R)
    (rp : Represents one hd hq I.sum (fun n=>cutoff (powerSum A) n I) P)
    (rq : Represents one hd hq J.sum (fun n=>cutoff (powerSum A) n J) Q)
    (wt : a+1+I.sum=b+1+J.sum) (wc : c+1≤a+1+I.sum)
    (rP : HasRoot P θ (c+1)) (rQ : HasRoot Q θ (c+1))
    (first : Analytic.Jets.PeriodLine q₀ (a+1+I.sum) (strictResidual A (a+1) (b+1) I J s))
    (second : Analytic.Jets.PeriodLine q₀ (k+1+(a+1+I.sum))
      (strictResidual A (k+1) (k+1) ((a+1)::I) ((b+1)::J) s)) :
    let w:=a+1+I.sum;let u:=k+1+w
    let α:=headPoly one hd hq a*P-Polynomial.consts.cast ((base one hd).cast s)*(headPoly one hd hq b*Q)
    let S (n:Nat):=cutoff (powerSum A) n ((a+1)::I)-Lift s*cutoff (powerSum A) n ((b+1)::J)
    ∃g h : Poly R,
      Analytic.Bounded g.val (w/(q₀-1)) ∧ Analytic.Bounded h.val (u/(q₀-1)) ∧
      spread q₀ g.val=powK (nodeFactor 1 θ) w*g.val+α.val ∧
      spread q₀ h.val=powK (nodeFactor 1 θ) u*h.val+(headPoly one hd hq k*strictPolynomial one hd w g).val ∧
      Represents one hd hq w S (strictPolynomial one hd w g) ∧
      Represents one hd hq u (fun n=>cutoff (powerSum A) n ((k+1)::(a+1)::I)-Lift s*cutoff (powerSum A) n ((k+1)::(b+1)::J)) (strictPolynomial one hd u h) ∧
      RootsThrough q₀ θ c 2 (strictPolynomial one hd w g) ∧
      RootsThrough q₀ θ c 3 (strictPolynomial one hd u h) := by
  let w:=a+1+I.sum;let u:=k+1+w
  let F:=headPoly one hd hq a*P-Polynomial.consts.cast ((base one hd).cast s)*(headPoly one hd hq b*Q)
  let Xn:=fun n=>powerSum A n (a+1)*cutoff (powerSum A) n I-Lift s*(powerSum A n (b+1)*cutoff (powerSum A) n J)
  let S (n:Nat):=cutoff (powerSum A) n ((a+1)::I)-Lift s*cutoff (powerSum A) n ((b+1)::J)
  have sums : degreeSum Xn=S:=by
    funext n;dsimp only [Xn,S];rw [Analytic.Kernel.dsum_sub,←Analytic.Kernel.mul_dsum,strict_step,strict_step]
  obtain ⟨⟨g,gb,rg,eq⟩,node⟩:=strict_difference_with_nodes one hd A hp size hq a b I J s P Q rp rq wt first
  let G:Poly R:=⟨g,w/(q₀-1),gb⟩
  let T:=strictPolynomial one hd w G
  have rep0 : Represents one hd hq w S T:=by
    rw [←sums];exact (finite_gauge_nodes one hd hq (by dsimp[w];omega) F Xn g gb rg eq node).1
  let Y (n:Nat):=powerSum A n (k+1)*S n
  let D (n:Nat):=powerSum A n (k+1)*cutoff (powerSum A) n ((a+1)::I)-Lift s*(powerSum A n (k+1)*cutoff (powerSum A) n ((b+1)::J))
  have ys : Y=D:=by
    funext n;dsimp only [Y,S,D];rw [mul_sub,←mul_assoc (powerSum A n (k+1)),mul_comm _ (Lift s),mul_assoc]
  have lim : Analytic.Weak.Limit (degreeSum Y) (strictResidual A (k+1) (k+1) ((a+1)::I) ((b+1)::J) s):=by
    rw [ys];exact strict_diff_limit A _ _ (by omega) (by omega) _ _ _
  obtain ⟨⟨h,hb,rh,eq'⟩,node'⟩:=head_gauge one hd A hp size hq k w S T rep0.1 rep0.2.1 rep0.2.2 _ lim second
  let H:Poly R:=⟨h,u/(q₀-1),hb⟩
  let T1:=strictPolynomial one hd u H
  have rep1:= (finite_gauge_nodes one hd hq (by dsimp[u];omega:0<u) (headPoly one hd hq k*T) Y h hb rh eq' node').1
  have ysum : degreeSum Y=(fun n=>cutoff (powerSum A) n ((k+1)::(a+1)::I)-Lift s*cutoff (powerSum A) n ((k+1)::(b+1)::J)):=by
    funext n;rw [ys];dsimp only [D];rw [Analytic.Kernel.dsum_sub,←Analytic.Kernel.mul_dsum,strict_step,strict_step]
  rw [ysum] at rep1
  have froot : RootsThrough q₀ θ c 1 F:=by
    intro i lt
    have iz : i=0:=by omega
    subst i
    refine ⟨c+1,by simp,?_⟩
    change HasRoot F θ (c+1)
    have p1:=root_product rP (headPoly one hd hq a)
    have q1:=root_product (root_product rQ (headPoly one hd hq b)) (Polynomial.consts.cast ((base one hd).cast s))
    have qn : HasRoot (-(Polynomial.consts.cast ((base one hd).cast s)*(headPoly one hd hq b*Q))) θ (c+1):=by
      obtain ⟨Z,z⟩:=q1;exact ⟨-Z,by rw [z,mul_neg]⟩
    rw [show F=headPoly one hd hq a*P+ -(Polynomial.consts.cast ((base one hd).cast s)*(headPoly one hd hq b*Q)) from sub_eq_add_neg ..]
    exact root_add p1 qn
  have root0:=gauge_roots one hd (ambient_frobenius one hd A hp size hq).2 wc G F eq froot
  have rootF : RootsThrough q₀ θ c 2 (headPoly one hd hq k*T):=by
    intro n hn;obtain ⟨m,bm,rt⟩:=root0 n hn
    exact ⟨m,bm,root_product rt _⟩
  have root1:=gauge_roots one hd (ambient_frobenius one hd A hp size hq).2 (show c+1≤u by dsimp[u,w];omega) H _ eq' rootF
  exact ⟨G,H,gb,hb,eq,eq',rep0,rep1,root0,root1⟩

end MZV.ThakurGauss

