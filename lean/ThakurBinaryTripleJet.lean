import ThakurBinaryWeakCollapse
import ThakurBinaryExceptionalPeriod
import ThakurNestedJets

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open ThakurVisibility.BinaryShape
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R:=ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y:T=>x*y):=⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y:T=>x*y):=⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y:T=>x+y):=⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y:T=>x+y):=⟨add_comm⟩

include one hd in
/-- Finite convolution giving the exceptional triple in terms of the
exceptional double. It holds with every strict tail at every cutoff. -/
theorem binary_triple_identity (A:Alphabet K) (size:A.elems.length=2) (i n:Nat) (T:Word):
    let J:=2^i;let C:=cutoff (powerSum A) n
    C (J::(2*J)::T)=C ((3*J)::T)+C [J]*C ((2*J)::T):=by
  let J:=2^i
  have chK: (1:K)+1=0:=by
    have h:=characteristic_of_prime_power A one hd prime_two (f:=1) (by simpa using size)
    simpa only [PacketCoefficients.natScalar,zero_add] using h.vanishes
  have chS:(1:Series K)+1=0:=by rw [←constants.one,←constants.add,chK,constants.zero]
  have ch (x:Series K):x+x=0:=ThakurVisibility.BinaryPrime.twice chS x
  induction n with
  | zero=>change (0:Series K)=0+0*0;rw [zero_mul,add_zero]
  | succ n ih=>
    dsimp only at ih ⊢
    let C:=cutoff (powerSum A) n
    let f:=fun j=>powerSum A n j
    have inc:=dyadic_increment one hd A size (b:=i) (k:=i+1) (by omega) n
    have jj:2^(i+1)=2*J:=Nat.pow_succ' ..
    rw [jj,show 2*J-J=J by omega,show 2*(2*J)-J=3*J by omega,weak_singleton_cutoff,cutoff_succ_cons] at inc
    change f (2*J)*(C [J]+f J*1)=f (3*J) at inc;rw [mul_one] at inc
    simp only [cutoff_succ_cons,ih]
    change (C ((3*J)::T)+C [J]*C ((2*J)::T))+f J*C ((2*J)::T)=
      (C ((3*J)::T)+f (3*J)*C T)+(C [J]+f J*1)*(C ((2*J)::T)+f (2*J)*C T)
    rw [mul_one,←inc,mul_add (C [J]+f J) (C ((2*J)::T)),add_mul (C [J]) (f J) (C ((2*J)::T)),show (C [J]+f J)*(f (2*J)*C T)=(f (2*J)*(C [J]+f J))*C T by ac_rfl]
    let x:=(f (2*J)*(C [J]+f J))*C T
    change _=(C ((3*J)::T)+x)+(C [J]*C ((2*J)::T)+f J*C ((2*J)::T)+x)
    calc _=(C ((3*J)::T)+C [J]*C ((2*J)::T)+f J*C ((2*J)::T))+(x+x):=by rw [ch x,add_zero]
         _=_:=by ac_rfl

/-- Every strict numerator with Eulerian suffixes contains the first-node
factor to its full weight. -/
theorem strict_weight_factor (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (k:Nat) (T:Word) (pt:Positive T)
    (all:∀u V,(k+1)::T=u++V→V≠[]→Weak.Eulerian A V) (W:Poly R)
    (rep:Represents one hd hq (k+1+T.sum) (fun n=>cutoff (powerSum A) n ((k+1)::T)) W):
    HasRoot W θ (k+1+T.sum):=by
  obtain ⟨G,rg⟩:=strict_cutoffs one hd A hp size hq T pt
    (fun u V cut ne=>all ((k+1)::u) V (by rw [cut];rfl) ne)
  let S:=fun n=>cutoff (powerSum A) n T
  let z:=zeta A ((k+1)::T)
  have lim:Carlitz.Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (k+1)*S n)) z:=by
    intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
    dsimp only [S];rw [strict_step];exact zeta_coefficient_stable A T (by omega) (by omega)
  obtain ⟨⟨g,bg,rg',eq⟩,node⟩:=head_gauge one hd A hp size hq k T.sum S G rg.1 rg.2.1 rg.2.2 z lim
    (Or.inr (all [] _ rfl (by simp)))
  have s:=(finite_gauge_nodes one hd hq (by omega:0<k+1+T.sum) _ _ g bg rg' eq node).1
  let V:Poly R:=⟨g,_,bg⟩
  refine ⟨V,represents_unique one hd hq rep ?_⟩
  simpa only [S,strict_step] using s

set_option maxHeartbeats 1500000 in
/-- The two exceptional numerators have the same first-node cofactor
at weight eight. The correction is divisible by the ninth power of the
linear factor even though both values have weight eight. -/
theorem binary_triple_jet_transfer (A:Alphabet K) (size:A.elems.length=2) (hq:1<A.elems.length)
    (D T:Poly R) (rd:∀n,(Polynomial.evaluate (iterate A.elems.length θ n)).cast D=
      powK (ell (nodes one hd hq) n) 8*(incl one hd).cast (cutoff (powerSum A) n [3,5]))
    (rt:Represents one hd hq 8 (fun n=>cutoff (powerSum A) n [1,2,5]) T)
    (Q:Poly R) (shape:D=powK (lin θ) 8*Q):
    ∃U:Poly R,T=powK (lin θ) 8*U ∧ (Polynomial.evaluate θ).cast U=(Polynomial.evaluate θ).cast Q:=by
  have sz:A.elems.length=2^1:=by simpa using size
  have dom (c:Nat) (pc:0<c):∀u V,[c]=u++V→V≠[]→Weak.Eulerian A V:=by
    intro u V e ne
    cases u with
    | nil=>change [c]=V at e;subst V;exact EvenSingleton.singleton_eulerian one hd A prime_two sz hq pc (by rw [size];exact Nat.one_dvd _)
    | cons x u=>exact False.elim (ne (List.append_eq_nil_iff.mp (List.cons.inj e).2.symm).2)
  have db:∀u V,[2,5]=u++V→V≠[]→Weak.Eulerian A V:=by
    intro u V e ne
    cases u with
    | nil=>change [2,5]=V at e;subst V;exact exceptional_double_eulerian A one hd size (by decide:0<1)
    | cons x u=>exact dom 5 (by decide) u V (List.cons.inj e).2 ne
  obtain ⟨X,rx⟩:=strict_cutoffs one hd A prime_two sz hq [1] (by simp [Positive]) (dom 1 (by decide))
  obtain ⟨Y,ry⟩:=strict_cutoffs one hd A prime_two sz hq [2,5] (by simp [Positive]) db
  obtain ⟨U,hu⟩:=strict_singleton_root one hd A prime_two sz hq (by decide:0<1) (by rw [size];decide) X rx
  obtain ⟨V,hv⟩:=strict_weight_factor one hd A prime_two sz hq 1 [5] (by simp [Positive]) db Y ry
  have xy:T=D+X*Y:=by
    apply node_equal one hd hq;intro n
    let I:=incl one hd;let L:=ell (nodes one hd hq) n
    rw [(Polynomial.evaluate _).add,(Polynomial.evaluate _).mul,rt.2.2 n,rd n,rx.2.2 n,ry.2.2 n]
    have ident:=binary_triple_identity one hd A size 0 n [5]
    change cutoff (powerSum A) n [1,2,5]=cutoff (powerSum A) n [3,5]+cutoff (powerSum A) n [1]*cutoff (powerSum A) n [2,5] at ident
    dsimp only at *
    rw [ident,(incl one hd).add,(incl one hd).mul,mul_add];congr 1
    change powK L 8*(_*_)=powK L 1*_* (powK L 7*_)
    rw [show powK L 8=powK L 1*powK L 7 from FieldMoments.pow_add L 1 7];ac_rfl
  let l:=lin θ;let U':=Q+l*(U*V)
  refine ⟨U',?_,?_⟩
  · rw [xy,shape,hu,hv];dsimp only [U']
    rw [mul_add];congr 1
    change (powK l 2*U)*(powK l 7*V)=powK l 8*(l*(U*V))
    calc _=(powK l 2*powK l 7)*(U*V):=by ac_rfl
         _=(l*powK l 8)*(U*V):=by rw [←FieldMoments.pow_add];rfl
         _=_:=by ac_rfl
  · dsimp only [U',l];rw [(Polynomial.evaluate _).add,(Polynomial.evaluate _).mul,lin_eval,sub_eq_add_neg,add_neg,zero_mul,add_zero]

end MZV.ThakurGauss
