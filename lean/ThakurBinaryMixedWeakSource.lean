import ThakurBinaryWeakRegular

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

/-- A bounded equation with the prescribed inclusive numerator, for an arbitrary prefix. -/
theorem mixed_weak_source (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {P : Word} {b c : Nat} (o : Obstruction A P b c) (W : Poly R)
    (rW : Represents one hd hq P.sum (fun n=>Weak.inclusive A n P) W) :
    let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    Solves one hd 2 (P.sum+b+c) (interpolator M (X 1) (b-1)*(W.val*cutoffCoeff M (X 1) c)) := by
  have bp:=o.data.head;have cp:=o.data.terminal
  have sz:A.elems.length=2^1:=by simpa using size
  have divA (a : Nat) : A.elems.length-1∣a:=by rw [size];exact Nat.one_dvd _
  have es:=EvenSingleton.singleton_eulerian one hd A prime_two sz hq cp (divA c)
  obtain ⟨C,rC⟩:=strict_cutoffs one hd A prime_two sz hq [c] (by simpa [Positive] using cp) (fun u T eq ne=>by
    cases u with
    | nil=>change [c]=T at eq;exact eq ▸ es
    | cons h u=>exact False.elim (ne (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2))
  change Represents one hd hq (c+0) _ C at rC;rw [Nat.add_zero] at rC
  let S:=fun n=>Weak.inclusive A n P*cutoff (powerSum A) n [c]
  have rep:=represents_product one hd hq rW rC
  change Represents one hd hq (P.sum+c) S (W*C) at rep
  obtain ⟨z,lim,line⟩:=o.data.mixed
  have step:b-1+1=b:=by omega
  have cv:Carlitz.Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (b-1+1)*S n)) z:=by
    have eq:(fun n=>powerSum A n (b-1+1)*S n)=(fun n=>Weak.inclusive A n P*(powerSum A n b*cutoff (powerSum A) n [c])):=by
      funext n;dsimp only [S];rw [step];ac_rfl
    rw [eq];exact lim
  have wt:b-1+1+(P.sum+c)=P.sum+b+c:=by omega
  have el:Carlitz.Analytic.Jets.PeriodLine A.elems.length (b-1+1+(P.sum+c)) z:=by
    change Carlitz.Analytic.Jets.PeriodLine _ (P.sum+b+[c].sum) z at line
    rw [wt];simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using line
  have sol:=(head_gauge one hd A prime_two sz hq (b-1) (P.sum+c) S (W*C) rep.1 rep.2.1 rep.2.2 z cv el).1
  have qC:=represented_singleton one hd A prime_two sz hq cp (divA c) C rC
  let N:=nodes one hd hq
  let M:=mapNodes constants N
  have oneNode : mapNodes (@Polynomial.incl R _) (mapNodes Polynomial.consts N)=M:=by dsimp only [M];cases N;rfl
  have force:(headPoly one hd hq (b-1)*(W*C)).val=interpolator M (X 1) (b-1)*(W.val*cutoffCoeff M (X 1) c):=by
    rw [qC];change (@Polynomial.incl R _).cast (_*(_*_))=_
    rw [Polynomial.incl.mul,Polynomial.incl.mul,map_cutoffCoeff]
    have hv : (@Polynomial.incl R _).cast (headPoly one hd hq (b-1))=interpolator M (X 1) (b-1):=head_val one hd hq _
    rw [hv];change _*(W.val*cutoffCoeff (mapNodes Polynomial.incl (mapNodes Polynomial.consts N)) (X 1) c)=_
    rw [oneNode]
  rw [force,wt] at sol
  have transport {q : Nat} (hq':1<q) (eq:q=2) :
      let M':=mapNodes constants (nodes one hd hq')
      Solves one hd q (P.sum+b+c) (interpolator M' (X 1) (b-1)*(W.val*cutoffCoeff M' (X 1) c)) →
      let M₂:=mapNodes constants (nodes one hd (by decide : 1<2))
      Solves one hd 2 (P.sum+b+c) (interpolator M₂ (X 1) (b-1)*(W.val*cutoffCoeff M₂ (X 1) c)):=by subst q;exact id
  exact transport hq size sol

end MZV.ThakurVisibility.BinaryPole
