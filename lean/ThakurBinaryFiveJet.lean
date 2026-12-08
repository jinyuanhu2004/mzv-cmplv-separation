import ThakurBinaryFiveGauge
import ThakurBinaryTripleJet

namespace MZV.ThakurGauss.BinaryFive
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical CarlitzCutoffInterpolation ValueAlgebra WordCuts OrdinaryGauge
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y:T=>x+y):=⟨CutoffRing.add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y:T=>x+y):=⟨CutoffRing.add_comm⟩
open ThakurVisibility.BinaryShape ThakurVisibility.BinaryPrime
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R:=ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y:T=>x*y):=⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y:T=>x*y):=⟨mul_comm⟩

private theorem cofactor_at {q:Nat} (hq:1<q) (y:R):
    (Polynomial.evaluate y).cast (cofactor (mapNodes Polynomial.consts (nodes one hd hq)) Polynomial.Z)=cofactor (nodes one hd hq) y:=by
  rw [map_cofactor,Polynomial.eval_Z]
  have m(N:Nodes R q):mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N:=by
    cases N with | mk t inv unit=>simp only [mapNodes,Polynomial.eval_const]
  rw [m]

/-- The explicit cofactor gives the actual finite strict cutoffs at every
Frobenius node, before passage to the limiting multizeta value. -/
theorem five_nodes (A:Alphabet K) (size:A.elems.length=2) (hq:1<A.elems.length) (n:Nat):
    let N:=nodes one hd hq
    (Polynomial.evaluate (iterate A.elems.length θ n)).cast (powK (lin θ) 8*cofactor (mapNodes Polynomial.consts N) Polynomial.Z)=
      powK (ell N n) 8*(incl one hd).cast (cutoff (powerSum A) n [3,5]):=by
  let q:=A.elems.length;let N:=nodes one hd hq;let y:=iterate q θ;let E:=incl one hd
  have ch:(1:R)+1=0:=by simpa only using ThakurVisibility.BinaryPlace.char_two one hd A size (1:R)
  have ns(x:R):-x=x:=(neg_unique (twice ch x)).symm
  have sz:A.elems.length=2^1:=by simpa using size
  have shift {s:Nat} (two:s=2) (V:Nodes R s) (u:R):cofactor V (powK u s)=powK (V.t-u) 8*cofactor V u+
      interpolator V u 2*cutoffCoeff V u 5:=by subst s;exact cofactor_step ch V u
  have node(n:Nat):powK (ell N n) 8*E.cast (cutoff (powerSum A) n [3,5])=powK (θ-y n) 8*cofactor N (y n):=by
    induction n with
    | zero=>change powK 1 8*E.cast 0=powK (θ-θ) 8*_;rw [E.zero,mul_zero,sub_eq_add_neg,add_neg,pow_zero_base (by decide:0<8),zero_mul]
    | succ n ih=>
      have pv:=actual_interpolation one hd A prime_two sz hq n 2
      have cv:=actual_cutoff one hd A prime_two sz hq n 4 (by rw [size];decide)
      change interpolator N (y n) 2=powK (ell N n) 3*E.cast (powerSum A n 3) at pv
      change cutoffCoeff N (y n) 5=powK (ell N n) 5*E.cast (cutoff (powerSum A) n [5]) at cv
      have p:=shift size N (y n)
      change cofactor N (y (n+1))=powK (θ-y n) 8*cofactor N (y n)+interpolator N (y n) 2*cutoffCoeff N (y n) 5 at p
      rw [←ih,pv,cv] at p
      have ell':ell N (n+1)=(θ-y (n+1))*ell N n:=by
        change (-(y (n+1)-θ))*ell N n=_;rw [sub_eq_add_neg,ns,ns,sub_eq_add_neg,ns,add_comm]
      rw [ell',pow_mul,p,cutoff_succ_cons,E.add,E.mul,mul_assoc];congr 1
      rw [mul_add];congr 1
      rw [show powK (ell N n) 8=powK (ell N n) 3*powK (ell N n) 5 from FieldMoments.pow_add _ 3 5];ac_rfl
  dsimp only
  rw [(Polynomial.evaluate _).mul,(Polynomial.evaluate _).pow,lin_eval,cofactor_at]
  exact (node n).symm

/-- Both exceptional primitive tails have the same exact first-node
cofactor. The identity is stated in cleared form over the coefficient field. -/
theorem exceptional_five_factor (A:Alphabet K) (size:A.elems.length=2) (hq:1<A.elems.length)
    (W:Word) (fam:W=[3,5] ∨ W=[1,2,5]) (D:Poly R)
    (rep:Represents one hd hq 8 (fun n=>cutoff (powerSum A) n W) D):
    let Δ:=powK θ 2+θ
    ∃Q:Poly R,D=powK (lin θ) 8*Q ∧ powK Δ 5*(Polynomial.evaluate θ).cast Q=1+Δ:=by
  let N:=nodes one hd hq;let Q:=cofactor (mapNodes Polynomial.consts N) Polynomial.Z;let Δ:=powK θ 2+θ
  have ch:(1:R)+1=0:=by simpa only using ThakurVisibility.BinaryPlace.char_two one hd A size (1:R)
  have ns(x:R):-x=x:=(neg_unique (twice ch x)).symm
  have at₀ {s:Nat} (V:Nodes R s) (two:s=2) : cofactor V V.t=powK (V.inv 0) 4*V.inv 1*(1+powK (powK V.t 2+V.t) 2):=by
    subst s;exact cofactor_at_node ch V
  have id:powK Δ 5*(Polynomial.evaluate θ).cast Q=1+Δ:=by
    dsimp only [Q];rw [cofactor_at];change powK Δ 5*cofactor N N.t=_
    rw [at₀ N size]
    let i:=N.inv 0;let j:=N.inv 1
    have un (u:Nat) : (iterate A.elems.length θ (u+1)-θ)*N.inv u=1:=N.unit u
    have di:Δ*i=1:=by
      have z:=un 0
      have eq:iterate A.elems.length θ (0+1)=powK θ 2:=by rw [size];rfl
      rw [eq,sub_eq_add_neg,ns] at z;exact z
    have h:=un 1
    have eq1:iterate A.elems.length θ 2=powK (powK θ 2) 2:=by rw [size];rfl
    change (iterate A.elems.length θ 2-θ)*j=1 at h
    rw [eq1,sub_eq_add_neg,ns] at h
    have delta:Δ*(1+Δ)=powK (powK θ 2) 2+θ:=by
      rw [mul_add Δ 1 Δ,mul_one,show Δ*Δ=powK Δ 2 by simp [powK,mul_one]]
      dsimp only [Δ];rw [(binary_frobenius ch).add]
      calc _=(powK (powK θ 2) 2+θ)+(powK θ 2+powK θ 2):=by ac_rfl
           _=_:=by rw [twice ch,add_zero]
    have dj:(Δ*(1+Δ))*j=1:=delta ▸ h
    have sq:1+powK Δ 2=(1+Δ)*(1+Δ):=by rw [show (1+Δ)*(1+Δ)=powK (1+Δ) 2 by simp [powK,mul_one],(binary_frobenius ch).add 1 Δ,pow_one_base]
    change powK Δ 5*(powK i 4*j*(1+powK Δ 2))=_
    rw [sq]
    calc _=powK (Δ*i) 4*((Δ*(1+Δ))*j)*(1+Δ):=by simp only [powK,mul_one];ac_rfl
         _=_:=by rw [di,dj,pow_one_base,mul_one,one_mul]
  let D':=powK (lin θ) 8*Q
  have rd:=five_nodes one hd A size hq
  rcases fam with rfl|rfl
  · refine ⟨Q,?_,id⟩;apply node_equal one hd hq;intro n;exact (rep.2.2 n).trans (rd n).symm
  · obtain ⟨U,hu,hv⟩:=binary_triple_jet_transfer one hd A size hq D' D rd rep Q rfl
    exact ⟨U,hu,by rw [hv];exact id⟩

end MZV.ThakurGauss.BinaryFive
