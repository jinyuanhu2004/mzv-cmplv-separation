import ThakurExceptionalCharts
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "C₀" => coefficientMap (base one hd)
local instance : CutoffRing R := ambientRing one hd

private theorem canonical_singleton_charts (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {B g:Nat} (hg:∃j,g=p^j) (k:Nat) (bg:B=A.elems.length^(k+1)*g) (gb:g<B)
    (P:Poly R) (rep:Represents one hd hq (B-g) (fun n=>cutoff (powerSum A) n [B-g]) P) :
    Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial (-1:K) B (g*ellDegree A.elems.length k))).val ∧
    ChartBound one hd ((dilate (powK θ A.elems.length)).cast P.val) (-((A.elems.length*(B-g):Nat):Int)) := by
  have h:=canonical_model one hd A hp size hq hg k bg gb 0 P (by simpa only [Nat.pow_zero,Nat.mul_one,word,suffix] using rep)
  have b:=canonical_first_bound one hd A hp size hq hg k bg gb 0 P (by simpa only [Nat.pow_zero,Nat.mul_one,word,suffix] using rep)
  refine ⟨?_,?_⟩
  · simpa only [Nat.pow_zero,Nat.mul_one,show powK (-1:K) 1= -1 from mul_one _] using h
  · simpa only [Nat.pow_zero,Nat.mul_one,Nat.sub_self,Int.ofNat_zero,Int.zero_sub] using b

private theorem product_first_chart (P G H : Poly R) {q Q g:Nat} (hq:1<q) (pQ:0<Q) (small:g<q*Q)
    (u:R) (inv:(powK θ g-powK θ (q*Q))*u=1) (r:Nat) (eq:P=upperFactor one hd q Q u*(powK G r*H))
    (s t:Nat) (gB:ChartBound one hd ((dilate (powK θ q)).cast G.val) (-((q*s:Nat):Int)))
    (hB:ChartBound one hd ((dilate (powK θ q)).cast H.val) (-((q*t:Nat):Int))) :
    ChartBound one hd ((dilate (powK θ q)).cast P.val) (-((q*(r*s+t):Nat):Int)) := by
  let T:=dilate (powK θ q)
  have ub:=(upper_charts one hd hq pQ small u inv).2
  have all:=chart_mul one hd ub (chart_mul one hd (chart_pow one hd gB r) hB)
  have id:T.cast P.val=T.cast (upperFactor one hd q Q u).val*(powK (T.cast G.val) r*T.cast H.val):=by
    rw [eq];change T.cast (_*(Polynomial.incl.cast (powK G r)*_))=_;rw [T.mul,T.mul,Polynomial.incl.pow,T.pow];rfl
  rw [id];rw [Int.zero_add,Int.neg_mul,←Int.neg_add,←Int.natCast_mul,←Int.natCast_add] at all
  have ar:q*s*r+q*t=q*(r*s+t):=by rw [Nat.mul_add,Nat.mul_comm r s,Nat.mul_assoc]
  rwa [ar] at all

/-- The primitive nondiagonal double has an explicit residue at y=θX.
At the next chart its bound is minus q times the singleton tail weight. -/
theorem exceptional_models (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (j:Nat) (P:Poly R) :
    let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1
    Represents one hd hq w (fun n=>cutoff (powerSum A) n [a,w-a]) P →
    Reduction one hd ((dilate θ).cast P.val)
      ((C₀).cast (tailMonomial ((-1:K)*(powK (-1:K) (q-1)*(-1))) (q*Q) (ellDegree q j))).val ∧
      ChartBound one hd ((dilate (powK θ q)).cast P.val) (-((q*(w-a):Nat):Int)) := by
  dsimp only;intro rep
  let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let e:=q-1;let a:=e*D;let w:=q*Q-1
  have pD:0<D:=Nat.pow_pos (by omega)
  have pQ:0<Q:=Nat.pow_pos (by omega)
  have dq:D<Q:=Nat.pow_lt_pow_of_lt hq (Nat.lt_succ_self j)
  have gQ:1<Q:=by omega
  have sQ:1<q*Q:=Nat.lt_of_lt_of_le gQ (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨u,G,H,inv,rg,rh,eq⟩:=exceptional_factorization one hd A hp size hq j P rep
  have hD:∃i,D=p^i:=⟨f*j,by dsimp only [D,q];rw [size,Nat.pow_mul]⟩
  have hG:=canonical_singleton_charts one hd A hp size hq hD 0 (B:=Q) (by dsimp only [Q,D,q];rw [Nat.pow_one,Nat.pow_succ']) dq G rg
  have hH:=canonical_singleton_charts one hd A hp size hq (g:=1) (B:=Q) ⟨0,rfl⟩ j (Nat.mul_one _).symm gQ H rh
  have iv:(powK θ 1-powK θ (q*Q))*u=1:=by rw [show powK θ 1=θ from mul_one _];exact inv
  have r:=chart_product_model one hd P G H q Q 1 Q (D*ellDegree q 0) Q (1*ellDegree q j) e hq pQ sQ u iv (-1) (-1) eq hG.1 hH.1
  have b:=product_first_chart one hd P G H hq pQ sQ u iv e eq _ _ hG.2 hH.2
  have ar:=exceptional_arithmetic hq j
  change Q-D=a ∧ e*a+(Q-1)=w-a ∧ _ at ar
  rw [ar.1,ar.2.1] at b
  have exp:Q*e+Q=q*Q:=by rw [←Nat.mul_succ,show e.succ=q from by dsimp only [e];omega,Nat.mul_comm]
  rw [exp,show ellDegree q 0=0 from rfl,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.one_mul] at r
  exact ⟨r,b⟩

/-- The diagonal exceptional double has no residual X-power. -/
theorem diagonal_models (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (P:Poly R) :
    let q:=A.elems.length;let e:=q-1
    Represents one hd hq (q*e) (fun n=>cutoff (powerSum A) n [e,e*e]) P →
    Reduction one hd ((dilate θ).cast P.val)
      ((C₀).cast (tailMonomial ((-1:K)*(powK (-1:K) (e-1)*(-1))) (q*e) 0)).val ∧
      ChartBound one hd ((dilate (powK θ q)).cast P.val) (-((q*(e*e):Nat):Int)) := by
  dsimp only;intro rep
  let q:=A.elems.length;let e:=q-1;let r:=e-1
  have re:r.succ=e:=by dsimp only [r,e];omega
  have qq:q<q*q:=by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hq (by omega : 0<q)
  obtain ⟨u,G,iv,rg,eq⟩:=diagonal_factorization one hd A hp size hq P rep
  have hG:=canonical_singleton_charts one hd A hp size hq (g:=1) (B:=q) ⟨0,rfl⟩ 0 (by rw [Nat.pow_one,Nat.mul_one]) hq G rg
  have pow:powK G e=powK G r*G:=by rw [←re,powK,mul_comm]
  have hh:P=upperFactor one hd q q u*(powK G r*G):=eq.trans (congrArg (_*·) pow)
  have m:=chart_product_model one hd P G G q q q q (1*ellDegree q 0) q (1*ellDegree q 0) r hq (by omega) qq u iv (-1) (-1) hh hG.1 hG.1
  have b:=product_first_chart one hd P G G hq (show 0<q by omega) qq u iv r hh e e hG.2 hG.2
  rw [←Nat.succ_mul,re] at b
  rw [←Nat.mul_succ,re,show ellDegree q 0=0 from rfl,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at m
  exact ⟨m,b⟩

end MZV.ThakurGauss

