import ThakurBinaryGeneralPole
import ThakurBinaryEvenPrefix

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {S : Type v} [CutoffRing S] : Std.Associative (fun x y:S=>x*y) := ⟨mul_assoc⟩
private local instance {S : Type v} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y) := ⟨mul_comm⟩

theorem weak_singleton_poly (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {p : Nat} (pos : 0<p) (W : Poly R) (rep : Represents one hd hq p (fun n=>Weak.inclusive A n [p]) W) :
    let N:=mapNodes Polynomial.consts (nodes one hd hq)
    W=cutoffCoeff N Polynomial.Z p+interpolator N Polynomial.Z (p-1) := by
  let q:=A.elems.length;let N:=nodes one hd hq
  have sz:A.elems.length=2^1:=by simpa using size
  apply node_equal one hd hq;intro n
  have cn : mapNodes (Polynomial.evaluate (iterate q θ n)) (mapNodes Polynomial.consts N)=N := by
    cases N with | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
  rw [(Polynomial.evaluate _).add,map_cutoffCoeff,map_interpolator,Polynomial.eval_Z,cn]
  have pi:p-1+1=p:=by omega
  have pc:=actual_cutoff one hd A prime_two sz hq n (p-1) (by rw [size];exact Nat.one_dvd _)
  have ph:=actual_interpolation one hd A prime_two sz hq n (p-1)
  rw [pi] at pc ph
  have atn:=rep.2.2 n
  change (Polynomial.evaluate (iterate q θ n)).cast W=powK (ell N n) p*(incl one hd).cast (Weak.inclusive A n [p]) at atn
  rw [atn,weak_singleton_cutoff,cutoff_succ_cons]
  change powK (ell N n) p*(incl one hd).cast (cutoff (powerSum A) n [p]+powerSum A n p*1)=_
  rw [mul_one,(incl one hd).add,mul_add,pc,ph]

/-- The exact bounded source polynomial attached to a singleton-prefixed
mixed weak period, expressed directly in the two generating recurrences. -/
theorem mixed_source (A : Alphabet K) (size : A.elems.length=2)
    {p b c : Nat} (o : Obstruction A [p] b c) :
    let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    Solves one hd 2 (p+b+c) (interpolator M (X 1) (b-1)*
      ((cutoffCoeff M (X 1) p+interpolator M (X 1) (p-1))*cutoffCoeff M (X 1) c)) := by
  have pp:=o.data.positive p (by simp);have bp:=o.data.head;have cp:=o.data.terminal
  have hq:1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  have divA (a : Nat) : A.elems.length-1∣a:=by rw [size];exact Nat.one_dvd _
  have es:=EvenSingleton.singleton_eulerian one hd A prime_two sz hq cp (divA c)
  obtain ⟨C,rC⟩:=strict_cutoffs one hd A prime_two sz hq [c] (by simpa [Positive] using cp) (fun u T eq ne=>by
    cases u with
    | nil=>change [c]=T at eq;exact eq ▸ es
    | cons h u=>exact False.elim (ne (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2))
  obtain ⟨W,rW⟩:=weak_cutoffs one hd A prime_two sz hq [p] o.data.positive o.data.prefixPeriods
  change Represents one hd hq (p+0) _ W at rW;rw [Nat.add_zero] at rW
  change Represents one hd hq (c+0) _ C at rC;rw [Nat.add_zero] at rC
  let S:=fun n=>Weak.inclusive A n [p]*cutoff (powerSum A) n [c]
  have rep:=represents_product one hd hq rW rC
  change Represents one hd hq (p+c) S (W*C) at rep
  obtain ⟨z,lim,line⟩:=o.data.mixed
  have step:b-1+1=b:=by omega
  have cv:Carlitz.Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (b-1+1)*S n)) z:=by
    have eq:(fun n=>powerSum A n (b-1+1)*S n)=(fun n=>Weak.inclusive A n [p]*(powerSum A n b*cutoff (powerSum A) n [c])):=by
      funext n;dsimp only [S];rw [step];ac_rfl
    rw [eq];exact lim
  have wt:b-1+1+(p+c)=p+b+c:=by omega
  have el:Carlitz.Analytic.Jets.PeriodLine A.elems.length (b-1+1+(p+c)) z:=by
    change Carlitz.Analytic.Jets.PeriodLine _ ([p].sum+b+[c].sum) z at line
    rw [wt];simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using line
  have sol:=(head_gauge one hd A prime_two sz hq (b-1) (p+c) S (W*C) rep.1 rep.2.1 rep.2.2 z cv el).1
  have qW:=weak_singleton_poly one hd A size hq pp W rW
  have qC:=represented_singleton one hd A prime_two sz hq cp (divA c) C rC
  let N:=nodes one hd hq
  let M:=mapNodes constants N
  have oneNode : mapNodes (@Polynomial.incl R _) (mapNodes Polynomial.consts N)=M:=by dsimp only [M];cases N;rfl
  have force:(headPoly one hd hq (b-1)*(W*C)).val=interpolator M (X 1) (b-1)*
      ((cutoffCoeff M (X 1) p+interpolator M (X 1) (p-1))*cutoffCoeff M (X 1) c):=by
    rw [qW,qC]
    change (@Polynomial.incl R _).cast (_*(_*_))=_
    rw [Polynomial.incl.mul,Polynomial.incl.mul,Polynomial.incl.add,map_cutoffCoeff,map_interpolator,map_cutoffCoeff]
    have hv : (@Polynomial.incl R _).cast (headPoly one hd hq (b-1))=interpolator M (X 1) (b-1):=head_val one hd hq _
    rw [hv];change _*((cutoffCoeff (mapNodes Polynomial.incl (mapNodes Polynomial.consts N)) (X 1) p+_)*
      cutoffCoeff (mapNodes Polynomial.incl (mapNodes Polynomial.consts N)) (X 1) c)=_
    rw [oneNode];rfl
  rw [force,wt] at sol
  have transport {q : Nat} (hq':1<q) (eq:q=2) :
      let M':=mapNodes constants (nodes one hd hq')
      Solves one hd q (p+b+c) (interpolator M' (X 1) (b-1)*
        ((cutoffCoeff M' (X 1) p+interpolator M' (X 1) (p-1))*cutoffCoeff M' (X 1) c)) →
      let M₂:=mapNodes constants (nodes one hd (by decide : 1<2))
      Solves one hd 2 (p+b+c) (interpolator M₂ (X 1) (b-1)*
        ((cutoffCoeff M₂ (X 1) p+interpolator M₂ (X 1) (p-1))*cutoffCoeff M₂ (X 1) c)):=by subst q;exact id
  exact transport hq size sol

end MZV.ThakurVisibility.BinaryPole
