import ThakurTwoNodeFactors
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

/-- The actual strict singleton numerator in a normalized mixed period is
a split product after coefficient Frobenius. Both endpoint multiplicities
are controlled with no additional polynomial hypotheses. -/
theorem mixed_singleton_factors (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (P : Word) (pp : Positive P) (k c N j h L : Nat) (pc : 0<c)
    (pre : Thakur.Weak.PrefixPeriods A P) (strict : Thakur.Weak.Eulerian A [c])
    (mix : Thakur.Weak.MixedPeriod A P (k+1) [c])
    (ppower : ∃u,h=p^u) (scale : A.elems.length^(j+1)*h=A.elems.length^(N+1))
    (head : k+1+h=A.elems.length^(N+1)) (lp : 0<L)
    (root : (A.elems.length-1)*A.elems.length^(N+1)≤c+1)
    (weights : L+(k+1+(P.sum+c))=A.elems.length^(N+2))
    (div : A.elems.length-1∣k+1+(P.sum+c)) (small : L<A.elems.length^(N+1)) :
    let q:=A.elems.length;let M:=N+1;let w:=k+1+(P.sum+c)
    let fr:=(ambient_frobenius one hd A hp size (by omega)).1
    ∃E:Poly R, Represents one hd (by omega : 1<q) c (fun n=>cutoff (powerSum A) n [c]) E ∧
      ∃α s J,L=q^α ∧ J.Sublist (List.replicate w 0++nodeIndices q L (M-α)) ∧
        (coefficientMap (fieldPowerMap fr M)).cast E=Polynomial.consts.cast s*indexedRoots (fun i=>powK θ (q^(M-i))) J ∧
        J.count 0=q^(N+2) ∧ J.count 1≤q*L := by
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
  obtain ⟨α,hα⟩:=mixed_gap_is_power one hd A hp size hq P pp k c N j h L pc pre strict mix ppower scale head lp root weights div
  let M:=N+1
  let n:=M-α
  have lα : L=q^α:=hα
  have ltα : α<M:=by
    by_cases u:α<M
    · exact u
    · have le : Q≤q^α:=Nat.pow_le_pow_right (by omega) (by omega : M≤α)
      change L<Q at small;omega
  have pn : 0<n:=by dsimp [n];omega
  have nα : n+α=M:=Nat.sub_add_cancel (Nat.le_of_lt ltα)
  have prod : q^n*q^α=Q:=by rw [←Nat.pow_add,nα]
  have mzero : q^α*geometricDigits q n=m0:=by
    have eq:=congrArg (·*q^α) (geometricDigits_mul q n hq')
    dsimp only at eq;rw [Nat.add_mul,Nat.one_mul,prod] at eq
    apply Nat.eq_of_mul_eq_mul_left ep
    have perm : e*(q^α*geometricDigits q n)=(q-1)*geometricDigits q n*q^α := by dsimp only [e];ac_rfl
    rw [perm];omega
  have rd : D+r=Q:=by rw [←qD,qm,Nat.add_mul,Nat.one_mul];dsimp only [r];omega
  have gt : m0<r:=by
    have ez : 2≤e:=by dsimp [e];omega
    have low : 2*m0≤e*m0:=Nat.mul_le_mul_right _ ez
    have big : 2*D≤r:=Nat.mul_le_mul_right _ ez
    omega
  have cut : q*m=m+w:=by rw [qm,Nat.add_mul,Nat.one_mul,ew,Nat.add_comm]
  obtain ⟨W,E,G,rW,rE,bg,ng,rr,nf,bF,ge⟩:=mixed_forward_polynomials one hd A hp size hq' P pp k c pc pre strict mix B r bd (qr ▸ rc)
  let H:=headPoly one hd hq' k
  let F:=H*(W*E)
  obtain ⟨fr,fs⟩:=ambient_frobenius one hd A hp size hq'
  obtain ⟨v,fact⟩:=forcing_factorization one hd fr n α M w m m0 r prod (by change w+q^α=q*Q;omega)
    cut msp mzero gt (by change r≤Q;omega) G F bg (fun i hi=>bF i (Nat.lt_of_le_of_lt deg hi)) rr ge
  let U:=H*W
  have eF : U*E=F:=mul_assoc H W E
  have unit : (Polynomial.evaluate θ).cast U≠0:=by
    dsimp only [U];rw [(Polynomial.evaluate _).mul]
    have headNe : (Polynomial.evaluate θ).cast H≠0:=by
      dsimp only [H];rw [head_at];exact fracOrder_nonzero one hd (evaluation_order one hd A hp size hq' 0 k)
    have weakO : HasXOrder (Thakur.Weak.inclusive A 0 P) 0 :=
      ⟨fun i hi=>False.elim (by omega),fun hz=>one ((Thakur.Weak.inclusive_constant A P pp 0).symm.trans hz)⟩
    exact ambient_domain one hd _ _ headNe (fracOrder_nonzero one hd (represented_order one hd A hp size hq' rW weakO))
  obtain ⟨s,J,sub,fac,zero,first⟩:=singleton_split one hd fr fs M n (q^α) w pn (by dsimp [n];omega)
    E U v (eF.trans fact) (eF ▸ nf) unit
  refine ⟨E,rE,α,s,J,hα,?_,fac,?_,?_⟩
  · rw [lα];exact sub
  · rw [zero,←lα,Nat.add_comm];exact weights
  · rw [lα];exact first

end MZV.ThakurGauss
