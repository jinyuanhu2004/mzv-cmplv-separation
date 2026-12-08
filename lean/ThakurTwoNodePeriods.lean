import ThakurTwoNodeReversal
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts CarlitzCutoffInterpolation
open MZV.Carlitz.Analytic (Bounded bounded_mul bounded_pow)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

/-- At a canonical head the ordinary interpolator itself is the special
polynomial, up to Frobenius. This sharpens its generic degree estimate. -/
theorem canonical_head_degree (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k j h : Nat) (ph : ∃u,h=p^u) (head : k+1=A.elems.length^(j+1)*h-h) :
    Bounded (headPoly one hd hq k).val (h*ellDegree A.elems.length j) := by
  let q:=A.elems.length
  let N:=nodes one hd hq
  let T:=specialPolynomial (mapNodes Polynomial.consts N) j Polynomial.Z
  have eq : headPoly one hd hq k=powK T h := by
    apply node_equal one hd hq;intro n
    let y:=iterate q θ n
    have cn : mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N := by
      cases N with | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
    change (Polynomial.evaluate y).cast _=(Polynomial.evaluate y).cast (powK T h)
    rw [head_at,(Polynomial.evaluate _).pow]
    dsimp only [T];rw [map_special,Polynomial.eval_Z,cn]
    dsimp only [y,q];rw [actual_interpolation one hd A hp size hq]
    change normalized one hd A hq n (k+1)=_
    rw [head,normalized_polynomial one hd A hp size hq ph]
  have valT : T.val=specialPolynomial (mapNodes constants N) j (CarlitzSubspace.X 1) := by
    change (@Polynomial.incl R _).cast (specialPolynomial _ _ _)=_
    rw [map_special];rfl
  rw [eq]
  change Bounded ((@Polynomial.incl R _).cast (powK T h)) _
  rw [Polynomial.incl.pow]
  change Bounded (powK T.val h) _
  rw [valT,←series_pow]
  exact bounded_pow (special_bound N j) h

/-- A mixed double with a singleton strict tail produces a nonzero polynomial
gauge. Its forcing has the sharp ordinary degree coming from its canonical head.
Its first-node divisor comes from the explicit strict singleton numerator. -/
theorem mixed_forward_polynomials (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (P : Word) (pp : Positive P) (k c : Nat) (pc : 0<c)
    (pre : Thakur.Weak.PrefixPeriods A P) (strict : Thakur.Weak.Eulerian A [c])
    (mix : Thakur.Weak.MixedPeriod A P (k+1) [c]) (B r : Nat)
    (head : Bounded (headPoly one hd hq k).val B)
    (rootSize : A.elems.length*r≤c+1) :
    let q:=A.elems.length;let w:=k+1+(P.sum+c)
    ∃W E G : Poly R, Represents one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) W ∧
      Represents one hd hq c (fun n=>cutoff (powerSum A) n [c]) E ∧
      Bounded G.val (w/(q-1)) ∧ G.val≠0 ∧ HasRoot G (powK θ q) r ∧
      let F:=headPoly one hd hq k*(W*E)
      F≠0 ∧ Bounded F.val (B+q*(P.sum+c)/(q-1)) ∧ spreadPoly q G=powK (lin θ) w*G+F := by
  let q:=A.elems.length
  let t:=P.sum+c
  let w:=k+1+t
  let S:=fun n=>Thakur.Weak.inclusive A n P*cutoff (powerSum A) n [c]
  have suffixes : ∀u T,[c]=u++T→T≠[]→Thakur.Weak.Eulerian A T := by
    intro u T eg ne
    cases u with
    | nil=>change [c]=T at eg;exact eg ▸ strict
    | cons a u=>have z:=congrArg List.length eg;simp only [List.length_cons,List.length_append,List.length_nil] at z
                have l:T.length=0:=by omega
                exact False.elim (ne (List.length_eq_zero_iff.mp l))
  obtain ⟨W,rW⟩:=weak_cutoffs one hd A hp size hq P pp pre
  obtain ⟨E,rE⟩:=strict_cutoffs one hd A hp size hq [c] (by intro x hx;simpa only [List.mem_singleton.mp hx] using pc) suffixes
  have rep:=represents_product one hd hq rW rE
  change Represents one hd hq t S (W*E) at rep
  let F:=headPoly one hd hq k*(W*E)
  obtain ⟨z,L,line⟩:=mix
  have l : Carlitz.Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (k+1)*S n)) z := by
    have same : (fun n=>powerSum A n (k+1)*S n)=fun n=>Thakur.Weak.inclusive A n P*(powerSum A n (k+1)*cutoff (powerSum A) n [c]) := by
      funext n;dsimp only [S];ac_rfl
    rw [same];exact L
  have pl : Carlitz.Analytic.Jets.PeriodLine q w z := by
    change Carlitz.Analytic.Jets.PeriodLine q (P.sum+(k+1)+[c].sum) z at line
    simpa only [w,t,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using line
  obtain ⟨⟨g,bg,_,gauge⟩,_⟩:=head_gauge one hd A hp size hq k t S (W*E) rep.1 rep.2.1 rep.2.2 z l pl
  let G : Poly R:=⟨g,_,bg⟩
  have proj : (powK (lin θ) w).val=powK (nodeFactor 1 θ) w := by
    change (@Polynomial.incl R _).cast (powK (lin θ) w)=_
    rw [Polynomial.incl.pow];exact congrArg (powK · w) (lin_series θ)
  have ge : spreadPoly q G=powK (lin θ) w*G+F := by
    apply Subtype.ext;change spread q g=(powK (lin θ) w).val*g+F.val;rw [proj];exact gauge
  have nf : F≠0:=by
    intro z
    let y:=iterate q θ 1
    let ev:=Polynomial.evaluate y
    have van : ev.cast F=0 := by rw [z,ev.zero]
    have wo : HasXOrder (Thakur.Weak.inclusive A 1 P) 0:=⟨fun i hi=>False.elim (by omega),by rw [Thakur.Weak.inclusive_constant A P pp];exact one⟩
    have eo : HasXOrder (cutoff (powerSum A) 1 [c]) 0:=by
      have e : cutoff (powerSum A) 1 [c]=1:=by rw [cutoff_succ_cons,Carlitz.powerSum_zero];change 0+1*1=(1:Series K);rw [one_mul,zero_add]
      rw [e];exact one_order one
    have we:=fracOrder_nonzero one hd (represented_order one hd A hp size hq rW wo)
    have ee:=fracOrder_nonzero one hd (represented_order one hd A hp size hq rE eo)
    have he : ev.cast (headPoly one hd hq k)≠0:=by rw [head_at];exact fracOrder_nonzero one hd (evaluation_order one hd A hp size hq 1 k)
    change ev.cast (headPoly one hd hq k*(W*E))=0 at van
    rw [ev.mul,ev.mul] at van
    exact ambient_domain one hd _ _ he (ambient_domain one hd _ _ we ee) van
  have ng : g≠0:=by
    intro zero
    apply nf;apply Subtype.ext
    change spread q g=powK (nodeFactor 1 θ) w*g+F.val at gauge
    rw [zero,mul_zero,zero_add] at gauge
    rw [←gauge];apply Series.ext;funext n;change (if n%q=0 then (0:R) else 0)=0;simp
  have dc : q-1∣c:=by simpa using strict.1
  have rootE:=strict_singleton_root one hd A hp size hq pc dc E rE
  have rootF:=root_product (root_product rootE W) (headPoly one hd hq k)
  have le : c+1≤w := by dsimp [w,t];omega
  have rootG : HasRoot (powK (lin θ) w*G) θ (c+1):=root_lower (n:=w) ⟨G,rfl⟩ le
  have trans:=transport_root (ambient_frobenius one hd A hp size hq).2 (fracOrder_nonzero one hd (fracOrder_one one hd)) (ambient_domain one hd) G (ge ▸ root_add rootG rootF)
  obtain ⟨s,hs,rr⟩:=trans
  have rs : r≤s:=Nat.le_of_mul_le_mul_left (Nat.le_trans rootSize hs) (by omega)
  exact ⟨W,E,G,rW,rE,bg,ng,root_lower rr rs,nf,bounded_mul head rep.1,ge⟩

theorem mixed_forward_data (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (P : Word) (pp : Positive P) (k c : Nat) (pc : 0<c)
    (pre : Thakur.Weak.PrefixPeriods A P) (strict : Thakur.Weak.Eulerian A [c])
    (mix : Thakur.Weak.MixedPeriod A P (k+1) [c]) (B r : Nat)
    (head : Bounded (headPoly one hd hq k).val B)
    (rootSize : A.elems.length*r≤c+1) :
    let q:=A.elems.length;let w:=k+1+(P.sum+c)
    ∃g J : Series R, Bounded g (w/(q-1)) ∧ g≠0 ∧ isPoly J ∧
      g=powK (nodeFactor 1 (powK θ q)) r*J ∧
      ∀n,B+q*(P.sum+c)/(q-1)<n→(spread q g).coeff n=(powK (nodeFactor 1 θ) w*g).coeff n := by
  let q:=A.elems.length
  let w:=k+1+(P.sum+c)
  obtain ⟨W,E,G,_,_,bg,ng,⟨J,rJ⟩,_,bF,gauge⟩:=mixed_forward_polynomials one hd A hp size hq P pp k c pc pre strict mix B r head rootSize
  let F:=headPoly one hd hq k*(W*E)
  refine ⟨G.val,J.val,bg,ng,J.property,?_,?_⟩
  · have v:=congrArg Subtype.val rJ
    change G.val=(@Polynomial.incl R _).cast (powK (lin (powK θ q)) r)*J.val at v
    rw [Polynomial.incl.pow] at v
    change G.val=powK (lin (powK θ q)).val r*J.val at v
    rwa [lin_series] at v
  · intro n hi
    have bf:=bF n hi
    have hh:=congrArg (fun H : Poly R=>H.val.coeff n) gauge
    change (spread q G.val).coeff n=((powK (lin θ) w).val*G.val).coeff n+F.val.coeff n at hh
    have proj : (powK (lin θ) w).val=powK (nodeFactor 1 θ) w:=by
      change Polynomial.incl.cast (powK (lin θ) w)=_;rw [Polynomial.incl.pow];exact congrArg (powK · w) (lin_series θ)
    change F.val.coeff n=0 at bf
    rwa [bf,add_zero,proj] at hh

include one hd in
/-- For the original mixed period with a singleton tail, the gap below
qQ is a power of q. The only inputs are the actual period assertions, the
canonical-head shape, and the integer weight and endpoint bounds. -/
theorem mixed_gap_is_power (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (P : Word) (pp : Positive P) (k c N j h L : Nat) (pc : 0<c)
    (pre : Thakur.Weak.PrefixPeriods A P) (strict : Thakur.Weak.Eulerian A [c])
    (mix : Thakur.Weak.MixedPeriod A P (k+1) [c])
    (ppower : ∃u,h=p^u) (scale : A.elems.length^(j+1)*h=A.elems.length^(N+1))
    (head : k+1+h=A.elems.length^(N+1)) (lp : 0<L)
    (root : (A.elems.length-1)*A.elems.length^(N+1)≤c+1)
    (weights : L+(k+1+(P.sum+c))=A.elems.length^(N+2))
    (div : A.elems.length-1∣k+1+(P.sum+c)) :
    ∃b,L=A.elems.length^b := by
  let q:=A.elems.length
  let Q:=q^(N+1)
  let D:=q^N
  let e:=q-1
  let a:=k+1
  let t:=P.sum+c
  let w:=a+t
  let B:=h*ellDegree q j
  let m:=w/e
  let m0:=m-Q
  let r:=e*D
  have qgt : 2<q:=hq
  have hq' : 1<A.elems.length:=by omega
  have ep : 0<e := by dsimp [e];omega
  have qm : q=e+1 := by dsimp [e];omega
  have qD : q*D=Q := (Nat.pow_succ' ..).symm
  have qQ : q*Q=A.elems.length^(N+2) := (Nat.pow_succ' ..).symm
  have ah : a+h=Q:=head
  have eh : e*B+q*h=Q := by
    have count:=congrArg (·*h) (ell_cost (q:=q) (by omega) j)
    dsimp only at count
    rw [Nat.add_mul,←Nat.pow_succ'] at count
    change q^(j+1)*h=Q at scale
    dsimp only [B,e]
    rw [←scale,←count];ac_rfl
  have ew : e*m=w:=Nat.mul_div_cancel' div
  have rc : e*Q≤c+1:=root
  have eqL : L+w=q*Q:=weights.trans qQ.symm
  have wt : a+t=w:=rfl
  have lw : c+1≤w:=by dsimp [w,a,t];omega
  have Qm : Q≤m:=Nat.le_of_mul_le_mul_left (Nat.le_trans rc (Nat.le_trans lw (Nat.le_of_eq ew.symm))) ep
  have msp : m0+Q=m:=Nat.sub_add_cancel Qm
  have sum : e*m0+e*Q=w:=by rw [←Nat.mul_add,msp,ew]
  have eQ : e*Q+Q=q*Q:=by rw [qm,Nat.add_mul,Nat.one_mul]
  have bal : e*m0+L=Q:=by omega
  have hb : k+1=q^(j+1)*h-h:=by change q^(j+1)*h=Q at scale;rw [scale];change a=Q-h;omega
  have bd:=canonical_head_degree one hd A hp size hq' k j h ppower hb
  have qr : q*r=e*Q:=by dsimp only [r];rw [Nat.mul_left_comm,qD]
  obtain ⟨g,J,bg,nz,jpol,rJ,high⟩:=mixed_forward_data one hd A hp size hq' P pp k c pc pre strict mix B r bd (qr ▸ rc)
  have count : e*B+q*t=e*(w+m0):=by
    have wt':q*a+q*t=q*w:=by rw [←Nat.mul_add,wt]
    have ah':q*a+q*h=q*Q:=by rw [←Nat.mul_add,ah]
    have qw:e*w+w=q*w:=by rw [qm,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add e w m0];omega
  have deg : B+q*t/e≤w+m0:=by
    have mulLe : e*(B+q*t/e)≤e*(w+m0):=by
      rw [Nat.mul_add e B _,←count]
      exact Nat.add_le_add_left (by rw [Nat.mul_comm e];exact Nat.div_mul_le_self ..) _
    exact Nat.le_of_mul_le_mul_left mulLe ep
  exact ThakurVisibility.Reversed.power_of_forward_gauge one hd A hp size hq lp bal weights g J
    (by change Bounded g (m0+Q);rw [msp];exact bg) nz jpol rJ
    (fun n hi=>high n (by change B+q*t/e<n;omega))

end MZV.ThakurGauss
