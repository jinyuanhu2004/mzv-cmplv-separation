import ThakurExceptionalTaylor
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
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

theorem represented_frobenius (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (w:Word) (v i:Nat) (G P:Poly R)
    (baseRep:Represents one hd hq v (fun n=>cutoff (powerSum A) n w) G)
    (rep:Represents one hd hq (v*p^i) (fun n=>cutoff (powerSum A) n (w.map (p^i*·))) P) : P=powK G (p^i):=by
  apply node_equal one hd hq;intro n
  rw [rep.2.2 n,ScalarMap.pow,baseRep.2.2 n];dsimp only;rw [FrobeniusDescent.cutoff_frobenius A one hd hp size,ScalarMap.pow,pow_mul,pow_iters]

theorem modeled_frobenius (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (W:Word) (w v n j h:Nat) (c:K) (G P:Poly R)
    (baseRep:Represents one hd hq w (fun i=>cutoff (powerSum A) i W) G)
    (rep:Represents one hd hq (w*p^j) (fun i=>cutoff (powerSum A) i (W.map (p^j*·))) P)
    (rg:Reduction one hd ((dilate θ).cast G.val) ((C₀).cast (tailMonomial c v n)).val)
    (bd:ChartBound one hd ((dilate (powK θ A.elems.length)).cast G.val) (-((A.elems.length*h:Nat):Int))) :
    Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial (powK c (p^j)) (v*p^j) (n*p^j))).val ∧
    ChartBound one hd ((dilate (powK θ A.elems.length)).cast P.val) (-((A.elems.length*(h*p^j):Nat):Int)) := by
  let t:=p^j;let I:=@Polynomial.incl R _;let T:=C₀
  have eq:=represented_frobenius one hd A hp size hq W w j G P baseRep rep
  have lhs (s:R):(dilate s).cast P.val=powK ((dilate s).cast G.val) t:=by
    rw [eq];change (dilate s).cast (I.cast (powK G t))=_;rw [I.pow,(dilate s).pow];rfl
  have rhs:powK (tailMonomial c v n) t=tailMonomial (powK c t) (v*t) (n*t):=by simp only [tailMonomial,pow_mul,pow_iters,ScalarMap.pow]
  refine ⟨?_,?_⟩
  · rw [lhs,←rhs];change Reduction one hd _ (I.cast (T.cast (powK _ t)))
    rw [T.pow,I.pow];exact rg.pow one hd t
  · rw [lhs];have r:=chart_pow one hd bd t
    rw [Int.neg_mul,←Int.natCast_mul,Nat.mul_assoc] at r;exact r

theorem initial_factor_scale (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (W:Word) (w v j:Nat) (G P:Poly R)
    (baseRep:Represents one hd hq w (fun i=>cutoff (powerSum A) i W) G)
    (rep:Represents one hd hq (w*p^j) (fun i=>cutoff (powerSum A) i (W.map (p^j*·))) P)
    (a b:R) (factor:∃H:Poly R,G=powK (lin θ) v*H ∧ a*(Polynomial.evaluate θ).cast H=b) :
    ∃H:Poly R,P=powK (lin θ) (v*p^j)*H ∧ powK a (p^j)*(Polynomial.evaluate θ).cast H=powK b (p^j) := by
  let s:=p^j;let E:=Polynomial.evaluate θ
  obtain ⟨H,eq,iv⟩:=factor
  refine ⟨powK H s,?_,?_⟩
  · rw [represented_frobenius one hd A hp size hq W w j G P baseRep rep,eq,pow_mul,pow_iters]
  · rw [ScalarMap.pow,←pow_mul,iv]

theorem scaled_exceptional_models (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (j i:Nat) (P:Poly R) :
    let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1;let s:=p^i
    Represents one hd hq (w*s) (fun n=>cutoff (powerSum A) n ([a,w-a].map (s*·))) P →
    (Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial (powK ((-1:K)*(powK (-1:K) (q-1)*(-1))) s)
        ((q*Q)*s) (ellDegree q j*s))).val ∧
      ChartBound one hd ((dilate (powK θ q)).cast P.val) (-((q*((w-a)*s):Nat):Int))) ∧
    ∃H:Poly R,P=powK (lin θ) ((q*Q)*s)*H ∧
      ((powK θ s-powK θ (Q*s))*(powK θ s-powK θ ((q*Q)*s)))*(Polynomial.evaluate θ).cast H=powK θ (Q*s)-powK θ (D*s) := by
  dsimp only;intro rep
  let q:=A.elems.length;let D:=q^j;let Q:=q^(j+1);let a:=(q-1)*D;let w:=q*Q-1;let s:=p^i
  obtain ⟨x,z,u,_,_,_,repG⟩:=exceptional_representation one hd A hp size hq j
  obtain ⟨rg,bd⟩:=exceptional_models one hd A hp size hq j _ repG
  refine ⟨modeled_frobenius one hd A hp size hq [a,w-a] w (q*Q) _ i (w-a) _ _ P repG rep rg bd,?_⟩
  obtain ⟨H,eq,iv⟩:=initial_factor_scale one hd A hp size hq [a,w-a] w (q*Q) i _ P repG rep _ _
    (exceptional_taylor one hd A hp size hq j _ repG)
  refine ⟨H,eq,?_⟩
  simp only [pow_mul,pow_sub_scale one hd A hp size (g:=p^i) ⟨i,rfl⟩,pow_iters] at iv
  exact iv

theorem scaled_diagonal_models (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (i:Nat) (P:Poly R) :
    let q:=A.elems.length;let e:=q-1;let s:=p^i
    Represents one hd hq (q*e*s) (fun n=>cutoff (powerSum A) n ([e,e*e].map (s*·))) P →
    (Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial (powK ((-1:K)*(powK (-1:K) (e-1)*(-1))) s)
        ((q*e)*s) 0)).val ∧ ChartBound one hd ((dilate (powK θ q)).cast P.val) (-((q*(e*e*s):Nat):Int))) ∧
    ∃H:Poly R,P=powK (lin θ) (q*e*s)*H ∧
      (powK θ (q*s)-powK θ ((q*q)*s))*(Polynomial.evaluate θ).cast H=powK θ (q*s)-powK θ s := by
  dsimp only;intro rep;let q:=A.elems.length;let e:=q-1;let s:=p^i
  obtain ⟨x,u,_,_,repG⟩:=diagonal_representation one hd A hp size hq
  obtain ⟨rg,bd⟩:=diagonal_models one hd A hp size hq _ repG
  have m:=modeled_frobenius one hd A hp size hq [e,e*e] (q*e) (q*e) 0 i (e*e) _ _ P repG rep rg bd
  rw [Nat.zero_mul] at m
  refine ⟨m,?_⟩
  obtain ⟨H,eq,iv⟩:=initial_factor_scale one hd A hp size hq [e,e*e] (q*e) (q*e) i _ P repG rep _ _ (diagonal_taylor one hd A hp size hq _ repG)
  refine ⟨H,eq,?_⟩
  simp only [pow_sub_scale one hd A hp size (g:=p^i) ⟨i,rfl⟩,pow_iters] at iv;exact iv

end MZV.ThakurGauss
