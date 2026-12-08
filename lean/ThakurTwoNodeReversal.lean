import ThakurVisibilityRational
import ThakurCriticalPeriods

namespace MZV.ThakurVisibility.Reversed
open Thakur CutoffRing Carlitz FiniteFieldAverage FieldMoments CarlitzSubspace
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra Joint
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
variable {R : Type v} [CutoffRing R]

theorem even_sign {q : Nat} (fr : Frobenius R q) (k : Nat) :
    powK (-1:R) ((q-1)*k)=1 := by
  have eq := pow_neg fr (1:R)
  rw [pow_one_base] at eq
  have qq : q=(q-1)+1 := by have := fr.size;omega
  rw [qq,powK,neg_mul,one_mul] at eq
  have u := congrArg Neg.neg eq
  simp only [negneg] at u
  rw [←pow_iters,u,pow_one_base]

private theorem reverse_even {q : Nat} (fr : Frobenius (Series R) q) (t : R) (s k : Nat) :
    powK (reverseFactor 1 (powK t s)) ((q-1)*k)=powK (1-atom t 1 s) ((q-1)*k) := by
  have neg : reverseFactor 1 (powK t s)= (-1:Series R)*(1-atom t 1 s) := by
    rw [neg_mul,one_mul,reverseFactor];apply neg_unique;rw [atom,sub_chain,sub_eq_add_neg,add_neg]
  rw [neg,FieldMoments.pow_mul,even_sign fr,one_mul]

private theorem rev_bound (d : Nat) (F : Series R) : Bounded (reverseAt d F) d := by
  intro n hn;exact if_neg (by omega)

/-- The root at the first Frobenius node forces a full-degree gauge whenever
the remainder in its difference equation has degree at most w+m₀. -/
theorem large_root_full {q m w r m0 : Nat} (hq : 1<q) (balance : q*m=m+w)
    (θ t : R) (g J : Series R) (bd : Bounded g m) (nz : g≠0)
    (jpoly : isPoly J) (root : g=powK (nodeFactor 1 t) r*J) (gt : m0<r)
    (high : ∀ n,w+m0<n →(CarlitzCanonical.spread q g).coeff n=(powK (nodeFactor 1 θ) w*g).coeff n) :
    g.coeff m≠0 := by
  obtain ⟨i,im,bi,top⟩:=last_nonzero g m bd nz
  by_cases e:i=m
  · exact e ▸ top
  have ineq : q*i<i+w := by
    have dp : 0<m-i := by omega
    have larger : m-i<q*(m-i) := by simpa using Nat.mul_lt_mul_of_pos_right hq dp
    have sum : q*m=q*(m-i)+q*i := by rw [←Nat.mul_add,Nat.sub_add_cancel im]
    omega
  have nj : J≠0 := by intro e;rw [root,e,mul_zero] at nz;exact nz rfl
  obtain ⟨j,jb⟩:=jpoly
  obtain ⟨k,_,bk,nk⟩:=last_nonzero J j jb nj
  have rise:=last_power t J bk nk r
  rw [←root] at rise
  have ri : k+r≤i := by by_cases z:k+r≤i;exact z;exact False.elim (rise (bi _ (by omega)))
  have hh:=high (i+w) (by omega)
  rw [spread_bound g bi _ ineq] at hh
  exact False.elim (last_power θ g bi top w hh.symm)

local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- The first-node divisor and high coefficients of the actual forward
difference equation imply that the weight gap is a power of q. -/
theorem power_of_forward_gauge (A : Alphabet K) {p f N L w m0 : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length) (lp : 0<L)
    (bal : (A.elems.length-1)*m0+L=A.elems.length^(N+1))
    (weights : L+w=A.elems.length^(N+2))
    (g J : Series (Coefficient one dom))
    (bd : Bounded g (m0+A.elems.length^(N+1))) (nz : g≠0) (jpoly : isPoly J)
    (root : g=powK (nodeFactor 1 (powK (theta one dom) A.elems.length))
      ((A.elems.length-1)*A.elems.length^N)*J)
    (high : ∀ n,w+m0<n → (CarlitzCanonical.spread A.elems.length g).coeff n=
      (powK (nodeFactor 1 (theta one dom)) w*g).coeff n) : ∃b,L=A.elems.length^b := by
  let q:=A.elems.length
  let Q:=q^(N+1)
  let D:=q^N
  let e:=q-1
  let m:=m0+Q
  let r:=e*D
  let θ:=theta one dom
  have qm : q=e+1 := by dsimp [q,e];omega
  have qD : q*D=Q := (Nat.pow_succ' ..).symm
  have qQ : q*Q=A.elems.length^(N+2) := (Nat.pow_succ' ..).symm
  have rd : D+r=Q := by rw [←qD,qm,Nat.add_mul,Nat.one_mul];dsimp only [r];omega
  have qgt : 2<q:=hq
  have pd : 0<D:=Nat.pow_pos (by omega : 0<q)
  have b : e*m0+L=Q:=bal
  have ew : e*m=w := by
    change e*(m0+Q)=w
    rw [Nat.mul_add]
    have h : e*Q+Q=q*Q := by rw [qm,Nat.add_mul,Nat.one_mul]
    omega
  have trade : q*m=m+w:=by rw [qm,Nat.add_mul,Nat.one_mul,ew,Nat.add_comm]
  have gt : m0<r := by
    have ed : 2≤e:=by dsimp [e];omega
    have x : 2*m0≤e*m0:=Nat.mul_le_mul_right _ ed
    have y : 2*D≤r := Nat.mul_le_mul_right _ ed
    omega
  have top:=large_root_full (by omega : 1<q) trade θ (powK θ q) g J bd nz jpoly root gt high
  obtain ⟨c,hc⟩:=inverse_exists one dom (g.coeff m) top
  let G:=Lift c*g
  let T:=Lift c*J
  have topG : G.coeff m=1:=(lift_coeff c g m).trans ((mul_comm ..).trans hc)
  letI : Std.Associative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_comm⟩
  have bG : Bounded G m:=fun i hi=>by change (Lift c*g).coeff i=0;rw [lift_coeff,bd i hi,mul_zero]
  have rot : G=powK (nodeFactor 1 (powK θ q)) r*T := by
    change Lift c*g=powK (nodeFactor 1 (powK θ q)) r*(Lift c*J)
    change g=powK (nodeFactor 1 (powK θ q)) r*J at root
    rw [root];ac_rfl
  have nT : T≠0:=by
    intro z
    have v:=rot
    rw [z,mul_zero] at v
    have hh:=topG
    rw [v] at hh
    exact (ThakurGauss.fracOrder_nonzero one dom (ThakurGauss.fracOrder_one one dom)) hh.symm
  obtain ⟨j,jb⟩:=jpoly
  have bT : Bounded T j:=fun i hi=>by change (Lift c*J).coeff i=0;rw [lift_coeff,jb i hi,mul_zero]
  obtain ⟨k,_,bk,nk⟩:=last_nonzero T j bT nT
  have rise:=last_power (powK θ q) T bk nk r
  rw [←rot] at rise
  have kr : k+r≤m:=by by_cases le:k+r≤m;exact le;exact False.elim (rise (bG _ (by omega)))
  have boundT : Bounded T (m0+D):=fun i hi=>bk i (by dsimp [m] at kr;omega)
  have highG (n : Nat) (hn : w+m0<n) : (CarlitzCanonical.spread q G).coeff n=
      (powK (nodeFactor 1 θ) w*G).coeff n := by
    change (CarlitzCanonical.spread q (Lift c*g)).coeff n=_
    rw [spread_scale,lift_coeff,high n hn,←lift_coeff]
    congr 1;dsimp only [θ,G];ac_rfl
  let U:=reverseAt m G
  let V:=reverseAt (m0+D) T
  have unit : U.coeff 0=1:=by change (if 0≤m then G.coeff (m-0) else 0)=1;simp [topG]
  have fr := (ambient_frobenius one dom A hp size (by omega)).2
  have back (n : Nat) (hn:n<Q) : (CarlitzCanonical.spread q U).coeff n=(powK (1-atom θ 1 1) w*U).coeff n := by
    have decomp : m=m0+Q:=rfl
    have inside : n≤q*m := by omega
    have hh:=highG (q*m-n) (by omega)
    change (CarlitzCanonical.spread q (reverseAt m G)).coeff n=_
    rw [←reverse_spread (by omega)]
    change (if n≤q*m then _ else 0)=_
    rw [if_pos inside,hh,trade]
    have rev:=congrArg (fun F : Series (Coefficient one dom)=>F.coeff n) (powered_rev θ G bG w).2
    change (if n≤m+w then _ else 0)=_ at rev
    rw [if_pos (by omega)] at rev
    rw [rev]
    have z:=reverse_even fr θ 1 m
    change powK (reverseFactor 1 (θ*1)) (e*m)=_ at z
    rw [mul_one,ew] at z
    rw [z]
  have factor : U=powK (1-atom θ 1 q) r*V:=by
    have rev:=(powered_rev (powK θ q) T boundT r).2
    have mm : m0+D+r=m:=by dsimp [m];omega
    rw [mm,←rot,reverse_even fr θ q D] at rev
    exact rev
  by_cases small : L<Q
  · exact power_of_actual_quotient one dom A hp size hq lp small bal weights U V unit back factor (rev_bound _ _)
  · exact ⟨N+1,by change L=Q;omega⟩

end MZV.ThakurVisibility.Reversed
