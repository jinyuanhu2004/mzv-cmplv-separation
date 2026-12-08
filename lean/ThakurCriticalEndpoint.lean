import ThakurCriticalProducts
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

/-- Common root and leading layer extracted from an actual strict or mixed
period. Its first head factor is the genuine rank-d interpolator. -/
structure CriticalRoot (A : Alphabet K) (hq : 1<A.elems.length) (d k c : Nat) where
  u : Nat
  shift : Nat
  multiplicity : Nat
  top : R
  factor : R
  factorVal : Int
  chartValue : Series R
  topIndex : (A.elems.length-1)*u=A.elems.length*(k+1)
  factorOrder : FractionOrder hd factor factorVal
  bound : ChartBound one hd chartValue
    ((degreeOrder A one hd (k+1) d:Int)-(ellDegree A.elems.length d*(k+1):Nat)+factorVal)
  close : AgreeAt one hd chartValue
    (monomial (shift+u) top-monomial shift factor*chart one hd hq d k)
    ((degreeOrder A one hd (k+1) d:Int)-(ellDegree A.elems.length d*(k+1):Nat)+factorVal)
  root : ∃T : Series R, ∃B, Bounded T B ∧ chartValue=powK (nodeFactor 1 (1:R)) multiplicity*T
  lower : c+1≤A.elems.length^d*multiplicity

/-- The critical endpoint for either a strict period word (empty P)
or a shortest invisible extension with Eulerian strict tail. The
assumptions are period, divisibility and suffix assertions for the
original Thakur values; no local valuation or chart inputs occur. -/
theorem critical_root (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (P I : Word) (a c : Nat) (pp : Positive P) (pt : Positive (a::(I++[c])))
    (all : ∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T)
    (prefixPeriods : Thakur.Weak.PrefixPeriods A P) (mixed : Thakur.Weak.MixedPeriod A P a (I++[c]))
    (divP : A.elems.length-1∣P.sum) (divA : A.elems.length-1∣a) :
    Nonempty (CriticalRoot one hd A hq (I.length+1) (a-1) c) := by
  let q:=A.elems.length
  let E:=I++[c]
  let d:=I.length+1
  let D:=ellDegree q d
  let Q:=q^d
  let e:=q-1
  have pd : 0<d:=by dsimp [d];omega
  have he : 0<e:=by dsimp [e,q];omega
  have Qbig : 1<Q:=Nat.lt_of_lt_of_le hq (by dsimp only [Q];simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q by dsimp [q];omega) (show 1≤d by omega))
  have ed : E.length=d:=by simp [E,d]
  have pe : Positive E:=fun z hz=>pt z (List.mem_cons_of_mem _ hz)
  have en : E≠[]:=by simp [E]
  have de : e∣E.sum:=(all [] E rfl en).1
  have pa:=pt a (List.mem_cons_self ..)
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  let a:=k+1
  let t:=P.sum+E.sum
  let w:=a+t
  let nu:=degreeOrder A one hd
  let eta:=minChainOrder nu E
  let y:=iterate q θ d
  let dr:=dilate y
  let S:=fun n=>Thakur.Weak.inclusive A n P*cutoff (powerSum A) n E
  let Xn:=fun n=>powerSum A n a*S n
  obtain ⟨W,rW,mW⟩:=weak_monomial one hd A hp size hq P pp prefixPeriods d pd
  obtain ⟨T,rT,mT⟩:=strict_monomial one hd A hp size hq E pe all d pd (Nat.le_of_eq ed)
  let U:=W*T
  have rep:=represents_product one hd hq rW rT
  let F:=headPoly one hd hq k*U
  obtain ⟨z,L,line⟩:=mixed
  have l : Carlitz.Analytic.Weak.Limit (degreeSum Xn) z := by
    have same : Xn=fun n=>Thakur.Weak.inclusive A n P*(powerSum A n a*cutoff (powerSum A) n E) := by
      funext n;dsimp only [Xn,S];ac_rfl
    rw [same];exact L
  have pl : Carlitz.Analytic.Jets.PeriodLine q w z := by
    change Carlitz.Analytic.Jets.PeriodLine q (P.sum+a+E.sum) z at line
    simpa only [w,t,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using line
  have full:=head_gauge one hd A hp size hq k t S U rep.1 rep.2.1 rep.2.2 z l pl
  obtain ⟨g,bg,rg,gauge⟩:=full.1
  let gP : Poly R:=⟨g,w/e,bg⟩
  let G:=strictPolynomial one hd w gP
  have nrep : Represents one hd hq w (degreeSum Xn) G :=
    (finite_gauge_nodes one hd hq (show 0<w by dsimp [w,a];omega) F Xn g bg rg gauge full.2).1
  have prof:=Thakur.cutoff_sequence_profile_with (powerSum A) nu one hd E
    (fun s hs=>degreeOrder_spec A one hd (pe s hs)) (fun s hs=>SheatsExchange.degree_growth A hp size hq one hd s (pe s hs))
  have empty : degreeSum Xn d=0 := by
    rw [PacketCoefficients.degree_eq d (g:=fun _=>0) (fun j jl=>by
      dsimp only [Xn,S];rw [prof.before j (by omega),mul_zero,mul_zero]),ds_zero]
  have yn : (Polynomial.evaluate y).cast G=0:=by rw [nrep.2.2 d,empty,(incl one hd).zero,mul_zero]
  have divW : e∣w:=Nat.dvd_add divA (Nat.dvd_add divP de)
  have wk : w=e*(w/e):=(Nat.mul_div_cancel' divW).symm
  let v : Int := (nu a d:Int)-(D*a:Nat)
  let vP : Int := (0:Int)-(D*P.sum:Nat)
  let vE : Int := (eta:Int)-(D*E.sum:Nat)
  let beta:=vP+vE
  let s:=v+beta
  let jP:=q*(P.sum/e)
  let jE:=q*(E.sum/e)
  let u:=q*(a/e)
  let M:=jP+jE
  obtain ⟨b,bv,bc⟩:=mW
  obtain ⟨c0,cv,cc⟩:=mT
  have enc:=chart_mono_product one hd bv cv bc cc
  have sc : FractionOrder hd (b*c0) beta:=fracOrder_mul one hd bv cv
  have act : AgreeAt one hd (dr.cast U.val) (monomial M (b*c0)) beta := by
    change AgreeAt one hd (dr.cast (W.val*T.val)) _ _;rw [dr.mul];exact enc
  let head:=chart one hd hq d k
  have hhead : dr.cast (headPoly one hd hq k).val=head := by
    rw [head_val,chart_dilation];rfl
  have fchart : dr.cast F.val=head*dr.cast U.val := by
    change dr.cast ((headPoly one hd hq k).val*U.val)=_;rw [dr.mul,hhead]
  have hl : ChartBound one hd head v:=all_charts one hd A hp size hq d k
  have approx : AgreeAt one hd (dr.cast F.val) (monomial M (b*c0)*head) s := by
    rw [fchart,mul_comm (monomial M _)]
    exact agree_swap_mul one hd act hl
  have fb : ChartBound one hd (dr.cast F.val) s := by
    rw [fchart];exact chart_mul one hd hl (agree_bound one hd act (chart_monomial one hd sc M))
  have useEq : spread q gP.val=powK (nodeFactor 1 θ) w*gP.val+F.val:=gauge
  have fw : ChartBound one hd ((dilate (powK θ Q)).cast F.val) s := by
    change ChartBound one hd ((dilate (iterate q θ d)).cast F.val) s at fb
    rwa [iterate_power] at fb
  have nlow : Lower one hd ((Polynomial.evaluate (powK θ Q)).cast G) s := by
    apply Or.inl;change (Polynomial.evaluate (iterate q θ d)).cast G=0 at yn;rwa [iterate_power] at yn
  have gauges:=gauge_level one hd hq Qbig wk gP F bg useEq s nlow fw
  let lam:=powK y (q*(w/e))*g.coeff (w/e)
  have gb : ChartBound one hd (dr.cast G.val) s := by change ChartBound one hd ((dilate (iterate q θ d)).cast _) _;rw [iterate_power];exact gauges.1
  have ga : AgreeAt one hd (dr.cast G.val) (monomial (q*(w/e)) lam-dr.cast F.val) s := by
    dsimp only [dr,y,lam];rw [iterate_power];exact gauges.2
  have counts : q*(w/e)=M+u := by
    have ew (x : Nat) (h : e∣x) : e*(x/e)=x:=Nat.mul_div_cancel' h
    have split : w/e=a/e+P.sum/e+E.sum/e := by
      apply Nat.eq_of_mul_eq_mul_left he;rw [ew _ divW,Nat.mul_add,Nat.mul_add,ew _ divA,ew _ divP,ew _ de];dsimp [w,t];omega
    rw [split,Nat.mul_add,Nat.mul_add];dsimp only [M,jP,jE,u];omega
  have mixedChart:=agree_trans one hd ga (agree_correct one hd approx)
  rw [counts] at mixedChart
  have eulRoots:=strict_terminal_roots one hd A hp size hq I c pe all T rT
  have fRoots : RootsThrough q θ c d F := by
    intro j jb;obtain ⟨m,mb,rt⟩:=eulRoots j jb
    exact ⟨m,mb,root_product (root_product rt W) (headPoly one hd hq k)⟩
  have base : c≤E.sum := by
    have cv (L : Word) : c≤(L++[c]).sum := by
      induction L with
      | nil=>simp
      | cons i L ih=>change c≤i+(L++[c]).sum;omega
    exact cv I
  obtain ⟨m,rm,gm⟩:=gauge_roots one hd (ambient_frobenius one hd A hp size hq).2
    (show c+1≤w by dsimp [w,t,a];omega) gP F useEq fRoots d (by omega)
  have au : (q-1)*u=q*a := by
    dsimp [u];rw [Nat.mul_left_comm,Nat.mul_div_cancel' divA]
  change Nonempty (CriticalRoot one hd A hq d k c)
  exact ⟨⟨u,M,m,lam,b*c0,beta,dr.cast G.val,au,sc,gb,mixedChart,root_scaled one hd gm,rm⟩⟩

/-- The critical endpoint for either a strict period word (empty P)
or a shortest invisible extension with Eulerian strict tail. The
assumptions are period, divisibility and suffix assertions for the
original Thakur values; no local valuation or chart inputs occur. -/
theorem critical_endpoint (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (P I : Word) (a c : Nat) (pp : Positive P) (pt : Positive (a::(I++[c])))
    (all : ∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T)
    (prefixPeriods : Thakur.Weak.PrefixPeriods A P) (mixed : Thakur.Weak.MixedPeriod A P a (I++[c]))
    (divP : A.elems.length-1∣P.sum) (divA : A.elems.length-1∣a) :
    let q:=A.elems.length;let d:=I.length+1
    (q^d-1)*(c+1)≤q^d*degreeOrder A one hd a d := by
  obtain ⟨r⟩:=critical_root one hd A hp size hq P I a c pp pt all prefixPeriods mixed divP divA
  have a0:=pt a (List.mem_cons_self ..)
  have eq:a-1+1=a:=by omega
  have mw:=shifted_head_width one hd A hp size hq (I.length+1) (a-1) r.u r.shift r.multiplicity
    r.topIndex r.factorOrder r.chartValue r.bound r.close r.root
  rw [eq] at mw
  let Q:=A.elems.length^(I.length+1)
  calc (Q-1)*(c+1) ≤ (Q-1)*(Q*r.multiplicity) := Nat.mul_le_mul_left _ r.lower
       _ = Q*((Q-1)*r.multiplicity) := Nat.mul_left_comm ..
       _ ≤ Q*degreeOrder A one hd a (I.length+1) := Nat.mul_le_mul_left _ mw

end MZV.ThakurGauss
