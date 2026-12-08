import ThakurBinaryGaugeTransfer
import ThakurBinaryPlaceGauge

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues PacketCoefficients TerminalLucas
open CarlitzInterpolationAmbient ValueAlgebra OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type u} [CutoffRing S]
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

theorem binary_spread_add (f g : Series S) : spread 2 (f+g)=spread 2 f+spread 2 g := by
  apply Series.ext;funext n
  change (if n%2=0 then f.coeff (n/2)+g.coeff (n/2) else 0)=
    (if n%2=0 then _ else 0)+(if n%2=0 then _ else 0)
  split <;> simp_all [add_zero]

theorem binary_spread_monomial (w : Nat) (a : S) : spread 2 (monomial w a)=monomial (2*w) a := by
  apply Series.ext;funext n
  change (if n%2=0 then (if n/2=w then a else 0) else 0)=if n=2*w then a else 0
  by_cases e:n=2*w
  · subst n;simp
  · rw [if_neg e];by_cases dv:n%2=0
    · rw [if_pos dv,if_neg (by omega)]
    · rw [if_neg dv]

private theorem twice {T : Type v} [CutoffRing T] (ch : (1:T)+1=0) (x : T) : x+x=0 := by
  have h:=congrArg (fun z:T=>z*x) ch;simpa only [add_mul,one_mul,zero_mul] using h

theorem diagonal_error (fr : Frobenius (Series S) 2) (ch : (1:S)+1=0) (w : Nat) (a : S) :
    let A:=(Lift a+X w : Series S)
    spread 2 A+A*A=Lift (a+powK a 2) := by
  have char : (1:Series S)+1=0 := by change (constants.cast 1+constants.cast 1:Series S)=0;rw [←constants.add,ch,constants.zero]
  have ss (x : Series S):powK x 2=x*x:=by change x*(x*1)=_;rw [mul_one]
  dsimp only;rw [binary_spread_add,show spread 2 (Lift a)=Lift a from binary_spread_monomial 0 a,binary_spread_monomial,←ss,fr.add,
    show powK (Lift a) 2=Lift (powK a 2) from (constants.pow a 2).symm,Xpow,Nat.mul_comm w 2]
  change _=constants.cast (a+powK a 2);rw [constants.add]
  calc _=(Lift a+Lift (powK a 2))+(X (2*w)+X (2*w)) := by ac_rfl
       _=_ := by rw [twice char,add_zero]

/-- For a dyadic diagonal multiplier the top gauge coefficient can be
removed at the cost of an additive constant, before clearing the bracket. -/
theorem reduce_degree (fr : Frobenius (Series S) 2) (ch : (1:S)+1=0) (w : Nat) (wp : 0<w)
    (a b : S) (g F : Series S) (bg : Bounded g w)
    (eq : spread 2 g=(Lift a+X w)*g+F) :
    ∃H : Series S,∃r:S,Bounded H (w-1) ∧ spread 2 H+(Lift a+X w)*H=Lift b*F+Lift r := by
  let A:=(Lift a+X w:Series S);let t:=g.coeff w;let U:=g+Lift t*A
  have char : (1:Series S)+1=0 := by change (constants.cast 1+constants.cast 1:Series S)=0;rw [←constants.add,ch,constants.zero]
  have bi : spread 2 A+A*A=Lift (a+powK a 2):=diagonal_error fr ch w a
  have inhom : spread 2 U+A*U=F+Lift (t*(a+powK a 2)) := by
    dsimp only [U];rw [binary_spread_add,spread_scale,mul_add,eq]
    change A*g+F+Lift t*spread 2 A+(A*g+A*(Lift t*A))=_
    have shuffle (c f x z:Series S) : c+f+x+(c+z)=(c+c)+(f+(x+z)):=by ac_rfl
    calc _=(A*g+A*g)+(F+Lift t*(spread 2 A+A*A)) := by rw [mul_add (Lift t) (spread 2 A) (A*A),show A*(Lift t*A)=Lift t*(A*A) by ac_rfl];exact shuffle _ _ _ _
         _=_ := by rw [twice char,zero_add,bi,←constants.mul]
  refine ⟨Lift b*U,b*(t*(a+powK a 2)),?_,?_⟩
  · intro i hi;rw [lift_coeff]
    have z:U.coeff i=0:=by
      change g.coeff i+(Lift t*A).coeff i=0;rw [lift_coeff]
      change g.coeff i+t*((if i=0 then a else 0)+(if i=w then 1 else 0))=0
      rw [if_neg (by omega),zero_add];by_cases iw:i=w
      · subst i;rw [if_pos rfl,mul_one];exact twice ch _
      · rw [if_neg iw,mul_zero,add_zero,bg i (by omega)]
    rw [z,mul_zero]
  · rw [spread_scale]
    change Lift b*spread 2 U+A*(Lift b*U)=_
    rw [show A*(Lift b*U)=Lift b*(A*U) by ac_rfl,←mul_add,inhom,mul_add,←constants.mul]

section
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local instance : CutoffRing R := ambientRing one dom

private theorem canonical_head (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    (k j : Nat) (head : k+1=A.elems.length^(j+1)-1) :
    headPoly one dom hq k=specialPolynomial (mapNodes Polynomial.consts (nodes one dom hq)) j Polynomial.Z := by
  let N:=nodes one dom hq
  have sz:A.elems.length=2^1:=by simpa using size
  apply node_equal one dom hq;intro i
  let y:=iterate A.elems.length θ i
  have cn : mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N:=by
    cases N with | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
  change (Polynomial.evaluate y).cast _=(Polynomial.evaluate y).cast _
  rw [head_at,map_special,Polynomial.eval_Z,cn]
  dsimp only [y];rw [actual_interpolation one dom A BinaryShape.prime_two sz hq]
  change normalized one dom A hq i (k+1)=_
  have v:=normalized_polynomial one dom A BinaryShape.prime_two sz hq (g:=1) (by exact ⟨0,rfl⟩) j i
  simp only [Nat.mul_one,powK,mul_one] at v
  rw [head];exact v

/-- The actual Eulerian assumption produces a strictly degree-bounded ordinary
gauge for the bracket-cleared product at indices (2^k−1,2^k+1). -/
theorem source_gauge (A : Alphabet K) (size : A.elems.length=2) (j : Nat) (large : 2≤j)
    (eu : Weak.Eulerian A [2^(j+1)-1,2^(j+1)+1]) :
    let N:=nodes one dom (by decide : 1<2)
    let M:=mapNodes constants N
    let C:=2^(j+1);let w:=2*C; let B:=bracket 2 θ (j+1)
    ∃H : Series R,∃r:R,Bounded H (w-1) ∧
      spread 2 H+(Lift (powK θ w)+X w)*H=
        Lift B*(specialPolynomial M j (X 1)*cutoffCoeff M (X 1) (C+1))+Lift r := by
  let C:=2^(j+1);let k:=C-2;let c:=C+1;let w:=2*C
  have cb:8≤C:=Nat.pow_le_pow_right (by decide : 0<2) (show 3≤j+1 by omega)
  have hk:k+1=C-1:=by dsimp [k];omega
  have weight:k+1+c=w:=by dsimp [k,c,w];omega
  have hq:1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  let N:=nodes one dom hq
  have div:A.elems.length-1∣c:=by rw [size];exact Nat.one_dvd _
  have cp:0<c:=by dsimp [c];omega
  have ce:=EvenSingleton.singleton_eulerian one dom A BinaryShape.prime_two sz hq cp div
  have suffix (u T : Word) (eq:[c]=u++T) (ne:T≠[]) : Weak.Eulerian A T:=by
    cases u with
    | nil=>change [c]=T at eq;exact eq ▸ ce
    | cons a u=>exact False.elim (ne (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2)
  obtain ⟨P,rep⟩:=strict_cutoffs one dom A BinaryShape.prime_two sz hq [c] (by simpa [Positive] using cp) suffix
  change Represents one dom hq (c+0) _ P at rep;rw [Nat.add_zero] at rep
  let S:=fun n=>cutoff (powerSum A) n [c]
  let z:=zeta A [k+1,c]
  have lim : Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (k+1)*S n)) z:=by
    have same (n : Nat) : degreeSum (fun n=>powerSum A n (k+1)*S n) n=cutoff (powerSum A) n [k+1,c]:=by
      induction n with | zero=>rfl | succ n ih=>rw [degreeSum,ih,cutoff_succ_cons]
    intro i;refine ⟨i+1,fun n hn l hl=>?_⟩;rw [same];exact zeta_coefficient_stable A [c] (by omega) (by omega)
  have line : Analytic.Jets.PeriodLine A.elems.length (k+1+c) z := by
    apply Or.inr;dsimp only [z];rw [hk];simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using eu
  obtain ⟨g,bg,_,sol⟩:=(head_gauge one dom A BinaryShape.prime_two sz hq k c S P rep.1 rep.2.1 rep.2.2 z lim line).1
  have Pid:=represented_singleton one dom A BinaryShape.prime_two sz hq cp div P rep
  have hid:=canonical_head one dom A size hq k j (by rw [size];exact hk)
  have oneNode : mapNodes (@Polynomial.incl R _) (mapNodes Polynomial.consts N)=mapNodes constants N:=by cases N;rfl
  have F : (headPoly one dom hq k*P).val=specialPolynomial (mapNodes constants N) j (X 1)*cutoffCoeff (mapNodes constants N) (X 1) c:=by
    rw [hid,Pid];change (@Polynomial.incl R _).cast (specialPolynomial (mapNodes Polynomial.consts N) j Polynomial.Z*cutoffCoeff (mapNodes Polynomial.consts N) Polynomial.Z c)=_
    rw [Polynomial.incl.mul,map_special,map_cutoffCoeff,oneNode];rfl
  rw [F,weight] at sol
  dsimp only [N] at sol;simp only [size] at sol
  rw [weight,size] at bg;simp only [Nat.reduceSub,Nat.div_one] at bg
  have fs:=(ambient_frobenius one dom A BinaryShape.prime_two sz hq).2
  have fr:Frobenius (Series R) 2:=size ▸ fs
  have cc : (1:R)+1=0:=by simpa only using BinaryPlace.char_two one dom A size (1:R)
  have pw (d : Nat) : powK (nodeFactor 1 θ) (2^d)=Lift (powK θ (2^d))+X (2^d):=by
    have base:=FieldFrobenius.series_characteristic (scalar_characteristic one dom (characteristic_of_prime_power A one dom BinaryShape.prime_two sz))
    have ccs : (1:Series R)+1=0:=by change (constants.cast 1+constants.cast 1:Series R)=0;rw [←constants.add,cc,constants.zero]
    rw [nodeFactor,sub_eq_add_neg,show -(X 1:Series R)=X 1 from (neg_unique (twice ccs (X 1))).symm]
    induction d with
    | zero=>change (_+_)*1=Lift (θ*1)+X 1;rw [mul_one,mul_one]
    | succ d ih=>rw [Nat.pow_succ,←pow_iters,ih,fr.add,←constants.pow,pow_iters,Xpow]
  have ww:w=2^(j+1+1):=(Nat.pow_succ' ..).symm
  rw [show powK (nodeFactor 1 θ) w=Lift (powK θ w)+X w from ww ▸ pw _] at sol
  have move {q : Nat} (hq₁:1<q) (eq:q=2) :
      let M:=mapNodes constants (nodes one dom hq₁);let M₂:=mapNodes constants (nodes one dom (by decide : 1<2))
      specialPolynomial M j (X 1)*cutoffCoeff M (X 1) c=specialPolynomial M₂ j (X 1)*cutoffCoeff M₂ (X 1) c:=by subst q;rfl
  rw [move hq size] at sol
  exact reduce_degree fr cc w (by dsimp [w];omega) _ (bracket 2 θ (j+1)) g _ bg sol

end
end MZV.ThakurVisibility.BinaryPole
