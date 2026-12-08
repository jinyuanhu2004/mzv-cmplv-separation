import ThakurNestedJets
import ThakurBinaryAffineWeak

namespace MZV.ThakurGauss
open ThakurVisibility.BinaryShape Thakur.FrobeniusDescent ThakurVisibility Thakur Carlitz CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage
open CarlitzPellarin CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace ValueAlgebra Joint WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A:Alphabet K) (size:A.elems.length=2)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {S : Type v} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S : Type v} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩
private local instance {S : Type v} [CutoffRing S] : Std.Associative (fun x y:S=>x+y):=⟨add_assoc⟩
private local instance {S : Type v} [CutoffRing S] : Std.Commutative (fun x y:S=>x+y):=⟨add_comm⟩

private theorem window_step {S:Type v} [CutoffRing S] (B:Nat) (T y:S) (r:Nat) :
    window 2 B T (powK y 2) r=window 2 (2*B) T y r := by
  induction r generalizing B with
  | zero=>rfl
  | succ r ih=>simp only [window,pow_iters,ih]

private theorem window_move {S:Type v} [CutoffRing S] (B:Nat) (T y:S) (r:Nat) :
    (T-powK y (2*B*2^r))*window 2 B T y (r+1)=
      (T-powK y B)*window 2 (2*B) T y (r+1) := by
  rw [window_last 2 (2*B) T y r,window]
  ac_rfl

include size in
private theorem affine_cleared (s d T Z : R) :
    let a := s+(1+T)*d;let b:=T*s;let D:=T*(1+T)
    (T+Z)*(a*Z+b)+D*(s+d*Z)=a*(Z*Z)+b := by
  intro a b D
  have da:T*a+b=D*d:=by
    dsimp only [a,b,D];rw [mul_add];calc
      _=(T*s+T*s)+(T*(1+T)*d):=by ac_rfl
      _=_:=by rw [BinaryPlace.char_two one hd A size,zero_add]
  have db:(1+T)*b=D*s:=by dsimp only [b,D];ac_rfl
  rw [mul_add D,mul_assoc D d Z|>.symm,←da,←db]
  simp only [add_mul,mul_add,one_mul]
  calc
    _=(a*(Z*Z)+b)+((T*(a*Z)+T*(a*Z))+((T*b+T*b)+(Z*b+Z*b))):=by ac_rfl
    _=_:=by simp only [BinaryPlace.char_two one hd A size,add_zero]

private theorem affine_center (s d T Y X:R) (oneAt:s+d*Y=1) (id:Y*(s+d)=X) :
    (s+(1+T)*d)*Y+T*s=T+X:=by
  calc
    _=T*(s+d*Y)+Y*(s+d):=by simp only [mul_add,add_mul,one_mul];ac_rfl
    _=_:=by rw [oneAt,mul_one,id]

private theorem candidate_values {q w:Nat} (hq:1<q) (pw:0<w) {i:Nat} {U:Word} (D:R)
    (G:Poly R)
    (step:∀ n,let y:=iterate q θ n;let N:=nodes one hd hq;let E:=Polynomial.evaluate y
      (Polynomial.evaluate (powK y q)).cast G=powK (θ-y) w*E.cast G+
        D*(powK (ell N n) w*(incl one hd).cast (powerSum A n i*cutoff (powerSum A) n U))) :
    ∀n,let y:=iterate q θ n;powK (θ-y) w*(Polynomial.evaluate y).cast G=
      D*(powK (ell (nodes one hd hq) n) w*(incl one hd).cast (cutoff (powerSum A) n (i::U))) := by
  let N:=nodes one hd hq
  let I:=incl one hd
  let y:=iterate q θ
  let L:=ell N
  let S:=fun n=>cutoff (powerSum A) n (i::U)
  have atN (n:Nat) : powK (θ-y n) w*(Polynomial.evaluate (y n)).cast G=D*(powK (L n) w*I.cast (S n)):=by
    induction n with
    | zero=>
      change powK (θ-θ) w*_ = D*(_*I.cast 0)
      rw [sub_eq_add_neg,add_neg,pow_zero_base pw,zero_mul,I.zero,mul_zero,mul_zero]
    | succ n ih=>
      have es:=step n
      change (Polynomial.evaluate (y (n+1))).cast G=powK (θ-y n) w*(Polynomial.evaluate (y n)).cast G+
        D*(powK (L n) w*I.cast (powerSum A n i*cutoff (powerSum A) n U)) at es
      have cut:S (n+1)=S n+powerSum A n i*cutoff (powerSum A) n U:=cutoff_succ_cons ..
      rw [ih,←mul_add,←mul_add,←I.add,←cut] at es
      have l:L (n+1)=(θ-y (n+1))*L n:=by
        change (-(y (n+1)-θ))*L n=_
        have neg : -(y (n+1)-θ)=θ-y (n+1) := by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
        rw [neg]
      rw [es,l,pow_mul];ac_rfl
  exact atN

include size in
private theorem special_affine (hq:1<A.elems.length) {g:Nat} (dy:∃i,g=2^i)
    (k:Nat) (small:k≤1) :
    let B:=2^k*g;let N:=nodes one hd hq
    ∃s d:R,(∀y,powK (specialPolynomial N k y) g=s+d*powK y B) ∧
      s+d*powK θ B=1 ∧ powK θ B*(s+d)=powK θ g := by
  let N:=nodes one hd hq
  cases k with
  | zero=>
    refine ⟨1,0,?_,?_,?_⟩
    · intro y;simp only [specialPolynomial,product,invL,mul_one,pow_one_base,zero_mul,add_zero]
    · rw [zero_mul,add_zero]
    · simp only [Nat.pow_zero,Nat.one_mul,add_zero,mul_one]
  | succ k=>
    have hk:k=0:=by omega
    subst k
    let u:=powK (invL N 1) g
    let X:=powK θ g
    let Y:=powK θ (2*g)
    have sq:X*X=Y:=by dsimp only [X,Y];rw [←FieldMoments.pow_add,show g+g=2*g by omega]
    have atY (y:R):powK (specialPolynomial N 1 y) g=X*u+u*powK y (2*g):=by
      change powK (((θ-iterate A.elems.length (powK y A.elems.length) 0)*1)*invL N 1) g=_
      rw [show iterate A.elems.length (powK y A.elems.length) 0=powK y 2 by change powK y A.elems.length=_;rw [size],
        mul_one,pow_mul,pow_sub_scale one hd A prime_two (f:=1) size dy,pow_iters,sub_eq_add_neg,
        BinaryPlace.neg_same one hd A size,add_mul]
      dsimp only [X,u];ac_rfl
    have h0:=atY θ
    have center:specialPolynomial N 1 θ=1:=(specialPolynomial_node N 1 0).trans (by change 1*1=1;rw [mul_one])
    rw [center,pow_one_base] at h0
    change ∃s d:R,(∀y,powK (specialPolynomial N 1 y) g=s+d*powK y (2*g)) ∧ s+d*Y=1 ∧ Y*(s+d)=X
    refine ⟨X*u,u,atY,h0.symm,?_⟩
    calc
      _=X*(X*u+u*Y):=by rw [mul_add,mul_add,←sq];ac_rfl
      _=X:=by rw [show X*u+u*Y=1 from h0.symm,mul_one]

include size in
private theorem filled_window_nodes (hq:1<A.elems.length) {g:Nat} (dy:∃i,g=2^i)
    (k r:Nat) (s d:R)
    (af:∀y,powK (specialPolynomial (nodes one hd hq) k y) g=s+d*powK y (2^k*g)) :
    let B:=2^k*g;let V:=2*B*2^r;let T:=powK θ V;let D:=T*(1+T)
    let W:=g::word 2 (2*B) g r
    ∃c,((powK θ g-T)*fixedProduct 2 (2*B) T θ r)*c=1 ∧ ∀n,
      let y:=iterate A.elems.length θ n
      D*(powK (ell (nodes one hd hq) n) V*(incl one hd).cast (cutoff (powerSum A) n W))=
        powK (θ-y) V*(c*(window 2 B T y (r+1)*((s+(1+T)*d)*powK y B+T*s))) := by
  intro B V T D W
  let q:=A.elems.length
  let N:=nodes one hd hq
  let I:=incl one hd
  let L:=ell N
  let y:=iterate q θ
  let Y:=powK θ B
  let X:=powK θ g
  let tail:=word 2 (2*B) g r
  have bg:2*B=q^(k+1)*g:=by dsimp only [q,B];rw [size,Nat.pow_succ',Nat.mul_assoc]
  have vg:g≤V:=by
    have gb:g≤B:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<2))
    have bv:2*B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide:0<2))
    omega
  obtain ⟨i,gi⟩:=dy
  have pv:∃e,V=2^e:=⟨k+i+1+r,by dsimp only [V,B];rw [gi,←Nat.pow_add,Nat.pow_add 2 (k+i+1) r,Nat.pow_succ']⟩
  have pg:0<g:=gi ▸ Nat.pow_pos (by decide)
  obtain ⟨c,inv,ev⟩:=canonical_polynomial_cutoff one hd A prime_two (f:=1) size hq ⟨i,gi⟩ k bg r
  change ((powK θ g-powK θ (2*B*q^r))*fixedProduct q (2*B) (powK θ (2*B*q^r)) θ r)*c=1 at inv
  rw [show q=2 from size] at inv
  change ((X-T)*fixedProduct 2 (2*B) T θ r)*c=1 at inv
  have summ (n:Nat):powK (L n) V*I.cast (powerSum A n g*cutoff (powerSum A) n tail)=
      window 2 (2*B) T (y n) (r+1)*(c*(s+d*powK (y n) B)):=by
    have e:=ev n
    change powK (L n) (2*B*q^r-g)*I.cast (cutoff (powerSum A) n (word q (2*B) g r))=
      c*(window q (2*B) (powK θ (2*B*q^r)) (y n) (r+1)*powK (specialPolynomial N k (y n)) g) at e
    have qs:q=2:=size
    rw [qs,af] at e
    have pure:=pure_head one hd A prime_two (f:=1) size hq ⟨i,gi⟩ n
    rw [show A.elems.length*g-g=g by rw [size];omega] at pure
    change powK (L n) g*I.cast (powerSum A n g)=1 at pure
    calc
      _=(powK (L n) g*I.cast (powerSum A n g))*(powK (L n) (V-g)*I.cast (cutoff (powerSum A) n tail)):=by
        rw [I.mul,show powK (L n) V=powK (L n) g*powK (L n) (V-g) by rw [←FieldMoments.pow_add];congr 1;omega];ac_rfl
      _=_:=by rw [pure,one_mul,e];dsimp only [T,V,B];ac_rfl
  let a:=s+(1+T)*d
  let b:=T*s
  let C:=@Polynomial.consts R _
  let M:=windowPoly 2 B T (r+1)
  let G:=C.cast c*(M*(C.cast a*powK Polynomial.Z B+C.cast b))
  have geval (z:R):(Polynomial.evaluate z).cast G=c*(window 2 B T z (r+1)*(a*powK z B+b)):=by
    let E:=Polynomial.evaluate z
    change E.cast (C.cast c*(M*(C.cast a*powK Polynomial.Z B+C.cast b)))=_
    simp only [E.mul,E.add,E.pow,show E.cast M=_ from window_eval ..];dsimp only [E,C];simp only [Polynomial.eval_const,Polynomial.eval_Z]
  have step (n:Nat) : (Polynomial.evaluate (powK (y n) q)).cast G=powK (θ-y n) V*(Polynomial.evaluate (y n)).cast G+
      D*(powK (L n) V*I.cast (powerSum A n g*cutoff (powerSum A) n tail)):=by
    let z:=y n
    let m:=window 2 B T z (r+1)
    let m':=window 2 (2*B) T z (r+1)
    let Z:=powK z B
    have mv:(T-powK z V)*m=(T-Z)*m':=window_move B T z r
    have yz:powK (powK z 2) B=Z*Z:=by dsimp only [Z];rw [pow_iters,←FieldMoments.pow_add];congr 1;omega
    have sol:=affine_cleared one hd A size s d T Z
    change (T+Z)*(a*Z+b)+D*(s+d*Z)=a*(Z*Z)+b at sol
    rw [show q=2 from size,geval,geval,window_step,summ,pow_sub_scale one hd A prime_two (f:=1) size pv]
    change c*(m'*(a*powK (powK z 2) B+b))=(T-powK z V)*(c*(m*(a*Z+b)))+D*(m'*(c*(s+d*Z)))
    rw [yz,←sol,mul_add,mul_add]
    congr 1
    · rw [show (T-powK z V)*(c*(m*(a*Z+b)))=c*(((T-powK z V)*m)*(a*Z+b)) by ac_rfl,
        mv,sub_eq_add_neg,BinaryPlace.neg_same one hd A size];ac_rfl
    · ac_rfl
  have val:=candidate_values one hd A hq (by omega:0<V) (i:=g) (U:=tail) D G step
  refine ⟨c,inv,?_⟩
  intro n
  have z:=val n
  dsimp only at z
  rw [geval] at z
  exact z.symm

include size in
theorem diagonal_window_nodes (hq:1<A.elems.length) (i r:Nat) :
    let B:=2^i;let V:=2*B*2^r;let T:=powK θ V;let W:=B::word 2 (2*B) B r
    ∃c,((powK θ B-T)*fixedProduct 2 (2*B) T θ r)*c=1 ∧ ∀n,
      let y:=iterate A.elems.length θ n
      (T*(1+T))*(powK (ell (nodes one hd hq) n) V*(incl one hd).cast (cutoff (powerSum A) n W))=
        powK (θ-y) V*(c*(window 2 B T y (r+1)*(powK y B+T))) := by
  have h:=filled_window_nodes one hd A size hq (g:=2^i) ⟨i,rfl⟩ 0 r 1 0 (fun y=>by
    simp only [specialPolynomial,product,invL,mul_one,pow_one_base,zero_mul,add_zero])
  simpa only [Nat.pow_zero,Nat.one_mul,mul_zero,add_zero,one_mul,mul_one] using h

include size in
/-- The two zero-deficit chains share their normalized initial Taylor coefficient. -/
theorem filled_head_coefficient (hq:1<A.elems.length) {g:Nat} (dy:∃i,g=2^i)
    (k:Nat) (small:k≤1) (r j:Nat) (P:Poly R) :
    let B:=2^k*g;let V:=2*B*2^r;let W:=g::word 2 (2*B) g r
    Represents one hd hq V (fun n=>cutoff (powerSum A) n W) P →
    (1+powK θ V)*(((firstChart one hd).cast (headPoly one hd hq j*P)).coeff V)=powK θ V+powK θ B := by
  intro B V W rep
  let q:=A.elems.length
  let y:=iterate q θ
  let I:=incl one hd
  let X:=powK θ g
  let T:=powK θ V
  let Y:=powK θ B
  let D:=T*(1+T)
  obtain ⟨s,d,af,atY,norm⟩:=special_affine one hd A size hq dy k small
  obtain ⟨c,inv,nodesEq⟩:=filled_window_nodes one hd A size hq dy k r s d af
  change ((X-T)*fixedProduct 2 (2*B) T θ r)*c=1 at inv
  let a:=s+(1+T)*d
  let b:=T*s
  let C:=@Polynomial.consts R _
  let M:=windowPoly 2 B T (r+1)
  let G:=C.cast c*(M*(C.cast a*powK Polynomial.Z B+C.cast b))
  have geval (z:R):(Polynomial.evaluate z).cast G=c*(window 2 B T z (r+1)*(a*powK z B+b)):=by
    let E:=Polynomial.evaluate z
    change E.cast (C.cast c*(M*(C.cast a*powK Polynomial.Z B+C.cast b)))=_
    simp only [E.mul,E.add,E.pow,show E.cast M=_ from window_eval ..];dsimp only [E,C];simp only [Polynomial.eval_const,Polynomial.eval_Z]
  have pf:C.cast D*P=powK (lin θ) V*G:=by
    apply node_equal one hd hq;intro n
    let E:=Polynomial.evaluate (y n)
    change E.cast (C.cast D*P)=E.cast (powK (lin θ) V*G)
    rw [E.mul,E.mul,E.pow,lin_eval,Polynomial.eval_const,rep.2.2,geval]
    exact nodesEq n
  let H:=headPoly one hd hq j
  have fact:C.cast D*(H*P)=powK (lin θ) V*(H*G):=by
    rw [show C.cast D*(H*P)=H*(C.cast D*P) by ac_rfl,pf];ac_rfl
  have coeff:=first_factor_value one hd (C.cast D*(H*P)) (H*G) V fact
  let E:=Polynomial.evaluate θ
  change (((firstChart one hd).cast (C.cast D*(H*P))).coeff V)=T*E.cast (H*G) at coeff
  rw [ScalarMap.mul,origin_scalar,lift_coeff,E.mul,show E.cast H=1 from chart_head_one one hd A prime_two (f:=1) size hq j,one_mul,geval] at coeff
  have bc:a*Y+b=T+X:=affine_center one hd s d T Y X atY norm
  have m0:window 2 B T θ (r+1)=(T+Y)*fixedProduct 2 (2*B) T θ r:=by
    rw [window,window_fixed,show (-1:R)=1 from BinaryPlace.neg_same one hd A size _,pow_one_base,one_mul,sub_eq_add_neg,BinaryPlace.neg_same one hd A size]
  rw [m0,bc] at coeff
  rw [sub_eq_add_neg,BinaryPlace.neg_same one hd A size,add_comm X T] at inv
  have normed:c*((T+Y)*fixedProduct 2 (2*B) T θ r*(T+X))=T+Y:=by
    rw [show c*((T+Y)*fixedProduct 2 (2*B) T θ r*(T+X))=(T+Y)*(((T+X)*fixedProduct 2 (2*B) T θ r)*c) by ac_rfl,inv,mul_one]
  rw [normed] at coeff
  let z:=((firstChart one hd).cast (H*P)).coeff V
  change (T*(1+T))*z=T*(T+Y) at coeff
  let invT:=I.cast (CarlitzSubspace.X V)
  have ut:T*invT=1:=theta_exponents one hd V
  calc
    (1+T)*z=(T*invT)*((1+T)*z):=by rw [ut,one_mul]
    _=invT*((T*(1+T))*z):=by ac_rfl
    _=T+Y:=by rw [coeff,←mul_assoc,mul_comm _ T,ut,one_mul]

end MZV.ThakurGauss
