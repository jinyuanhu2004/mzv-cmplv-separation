import ThakurCriticalMonomial
import ThakurOrdinaryNumerators
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

theorem actual_series_order {s : Series K} {n : Nat} (ord : HasXOrder s n) :
    FractionOrder hd ((incl one hd).cast s) (n:Int) :=
  ⟨s,1,seriesOne one,n,0,ord,one_order one,rfl,by omega⟩

theorem ell_node_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (d : Nat) :
    FractionOrder hd ((ell (nodes one hd hq) d):R) (-((ellDegree A.elems.length d:Nat):Int)) := by
  have un:=ell_inverse one hd A hp size hq d
  have ex:=actual_series_order one hd (invEll_order one hd A.elems.length d)
  have ze : ell (nodes one hd hq) d≠0 := by
    intro e;rw [e,zero_mul] at un;exact fracOrder_nonzero one hd (fracOrder_one one hd) un.symm
  obtain ⟨v,hv⟩:=fracOrder_exists one hd ze
  have s:=fracOrder_mul one hd hv ex
  rw [un] at s;have same:=order_unique s (fracOrder_one one hd)
  exact (show v= -((ellDegree A.elems.length d:Nat):Int) by omega) ▸ hv

theorem represented_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {w d s : Nat} {S : Nat→Series K} {P : Polynomial.Poly R}
    (rep : Represents one hd hq w S P) (ord : HasXOrder (S d) s) :
    FractionOrder hd ((Polynomial.evaluate (iterate A.elems.length θ d)).cast P)
      ((s:Int)-(ellDegree A.elems.length d*w:Nat)) := by
  rw [rep.2.2 d]
  have e:=fracOrder_mul one hd (fracOrder_pow one hd (ell_node_order one hd A hp size hq d) w)
    (actual_series_order one hd ord)
  exact (show -((ellDegree A.elems.length d:Nat):Int)*w+s=(s:Int)-(ellDegree A.elems.length d*w:Nat) by
    rw [Int.neg_mul,Int.natCast_mul];omega) ▸ e

def MonoAt {q : Nat} (d w s : Nat) (P : Polynomial.Poly R) : Prop :=
  let v : Int := (s:Int)-(ellDegree q d*w:Nat)
  ∃c : R,FractionOrder hd c v ∧ AgreeAt one hd ((dilate (iterate q θ d)).cast P.val) (monomial (q*(w/(q-1))) c) v

theorem monoAt_bound {q d w s : Nat} {P : Polynomial.Poly R} (m : MonoAt one hd (q:=q) d w s P) :
    ChartBound one hd ((dilate (iterate q θ d)).cast P.val) ((s:Int)-(ellDegree q d*w:Nat)) := by
  obtain ⟨c,cv,close⟩:=m
  exact agree_bound one hd close (chart_monomial one hd cv _)

theorem empty_mono (q d : Nat) : MonoAt one hd (q:=q) d 0 0 1 := by
  refine ⟨1,by simpa using fracOrder_one one hd,?_⟩
  have e : q*(0/(q-1))=0 := by simp
  rw [e];change ChartBound one hd ((dilate _).cast 1-(1:Series R)) _
  rw [(dilate _).one,sub_eq_add_neg,add_neg];exact fun _=>Or.inl rfl

/-- One head/tail step with a strictly higher forcing level. Both
choices of finite cutoff retain the actual node data and leading monomial. -/
theorem cutoff_monomial_step (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k t d s b : Nat) (pd : 0<d)
    (S : Nat→Series K) (P : Polynomial.Poly R) (prev : Represents one hd hq t S P)
    (headTail : MonoAt one hd (q:=A.elems.length) d t b P)
    (L : Series K) (lim : Carlitz.Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (k+1)*S n)) L)
    (per : Carlitz.Analytic.Jets.PeriodLine A.elems.length (k+1+t) L)
    (div : (A.elems.length-1)∣k+1+t)
    (order : HasXOrder (degreeSum (fun n=>powerSum A n (k+1)*S n) d) s)
    (less : s<degreeOrder A one hd (k+1) d+b) :
    let q:=A.elems.length
    let w:=k+1+t
    let B:=fun n=>powerSum A n (k+1)*S n
    (∃G,Represents one hd hq w (degreeSum B) G ∧ MonoAt one hd (q:=q) d w s G) ∧
    (∃H,Represents one hd hq w (fun n=>degreeSum B (n+1)) H ∧ MonoAt one hd (q:=q) d w s H) := by
  dsimp only
  let q:=A.elems.length
  let w:=k+1+t
  let Q:=q^d
  let E:=ellDegree q d
  let y:=iterate q θ d
  let F:=headPoly one hd hq k*P
  let B:=fun n=>powerSum A n (k+1)*S n
  have cg:=head_gauge one hd A hp size hq k t S P prev.1 prev.2.1 prev.2.2 L lim per
  obtain ⟨g,bg,rg,eg⟩:=cg.1
  let v:=w/(q-1)
  let G : Polynomial.Poly R:=⟨g,v,bg⟩
  let Z:=strictPolynomial one hd w G
  let H : Polynomial.Poly R:=⟨spread q g,q*v,spread_bound g bg⟩
  have ns:=finite_gauge_nodes one hd hq (show 0<w by dsimp [w];omega) F B g bg rg eg cg.2
  have repr : Represents one hd hq w (degreeSum B) Z:=ns.1
  have repH : Represents one hd hq w (fun n=>degreeSum B (n+1)) H:=ns.2
  have ord:=represented_order one hd A hp size hq repr order
  have hHead : (dilate y).cast (headPoly one hd hq k).val=chart one hd hq d k := by
    rw [head_val,chart_dilation];rfl
  have force:=chart_mul one hd (all_charts one hd A hp size hq d k) (monoAt_bound one hd headTail)
  have ff : (dilate y).cast F.val=chart one hd hq d k*((dilate y).cast P.val) := by
    change (dilate y).cast ((headPoly one hd hq k).val*P.val)=_;rw [(dilate y).mul,hHead]
  let level : Int := (s:Int)-(E*w:Nat)
  have fB : ChartBound one hd ((dilate y).cast F.val) (level+1) := by
    rw [ff];apply chart_mono one hd force
    change (s:Int)-(E*((k+1)+t):Nat)+1≤((degreeOrder A one hd (k+1) d:Int)-(E*(k+1):Nat))+((b:Int)-(E*t:Nat))
    rw [Nat.mul_add];omega
  have hQ : 1<Q := Nat.lt_of_lt_of_le hq (by dsimp only [Q];simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q by dsimp [q];omega) (show 1≤d by omega))
  have ex : w=(q-1)*v:=(Nat.mul_div_cancel' div).symm
  have val : FractionOrder hd ((Polynomial.evaluate (powK θ Q)).cast Z) level := by
    change FractionOrder hd ((Polynomial.evaluate (iterate q θ d)).cast Z) level at ord
    rwa [iterate_power] at ord
  have bound : ChartBound one hd ((dilate (powK θ Q)).cast F.val) (level+1) := by
    dsimp only [y] at fB;rwa [iterate_power] at fB
  obtain ⟨c,cc,cs,ch⟩:=gauge_monomial one hd hq hQ ex G F bg eg level val bound
  have sm : MonoAt one hd (q:=q) d w s Z := by
    refine ⟨c,cc,?_⟩;rw [iterate_power];exact cs
  have wm : MonoAt one hd (q:=q) d w s H := by
    refine ⟨c,cc,?_⟩;rw [iterate_power];exact ch
  exact ⟨⟨Z,repr,sm⟩,H,repH,wm⟩

end MZV.ThakurGauss
