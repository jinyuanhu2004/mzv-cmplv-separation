import ThakurBinaryPlaceGauges

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape BinaryPrime TerminalLucas
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

def RegularNumerator {q n : Nat} (hq : 1<q) (D : Place K n) (big : 2≤n)
    (t : Nat) (S : Nat→Series K) :=
  ∃W : Poly R,Represents one hd hq t S W ∧ ∃T,EqCoeffs (D.rel one hd big) W.val T

private theorem extend_regular (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {n : Nat} (D : Place K n) (big : 2≤n) {a t : Nat} (pa : 0<a) (small : a+t<2^n-1)
    {S : Nat→Series K} (prev : RegularNumerator one hd hq D big t S)
    {x : Series K} (lim : Carlitz.Analytic.Weak.Limit (degreeSum (fun i=>powerSum A i a*S i)) x)
    (line : Carlitz.Analytic.Jets.PeriodLine A.elems.length (a+t) x) :
    RegularNumerator one hd hq D big (a+t) (fun i=>degreeSum (fun j=>powerSum A j a*S j) (i+1)):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨W,rW,V,rV⟩:=prev
  have sz:A.elems.length=2^1:=by simpa using size
  have ch:(1:R)+1=0:=by simpa only using BinaryPlace.char_two one hd A size (1:R)
  obtain ⟨⟨g,bd,rat,ge⟩,vals⟩:=head_gauge one hd A prime_two sz hq k t S W rW.1 rW.2.1 rW.2.2 x lim line
  let m:=k+1+t
  have pos:0<m:=by dsimp[m];omega
  have rr:=(finite_gauge_nodes one hd hq pos _ _ g bd rat ge vals).2
  obtain ⟨U,rU⟩:=heads_at_cardinality one hd hq size D big k (by omega)
  have force:=(series_rel (D.laws one hd big)).mul rU rV
  have bg : Bounded g m:=by simpa only [size,Nat.reduceSub,Nat.div_one] using bd
  have eq : spread 2 g=powK (nodeFactor 1 θ) m*g+(headPoly one hd hq k*W).val:=
    (congrArg (fun q=>spread q g) size.symm).trans ge
  have nr:¬(2^n-1)∣m:=fun h=>Nat.not_le_of_lt small (Nat.le_of_dvd pos h)
  obtain ⟨J,j,_,_⟩:=nonresonant_solution one hd D big ch nr g _ (U*V) bg eq force
  refine ⟨_,rr,spread A.elems.length J,?_⟩
  intro i;change D.rel one hd big (if _ then _ else 0) (if _ then _ else 0)
  split <;> first | exact j _ | exact (D.laws one hd big).zero

theorem weak_regular (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {n : Nat} (D : Place K n) (big : 2≤n) (P : Word) (pos : Positive P)
    (per : Thakur.Weak.PrefixPeriods A P) (small : P.sum<2^n-1) :
    RegularNumerator one hd hq D big P.sum (fun i=>Thakur.Weak.inclusive A i P):=by
  have rec (L : Word) : ∀ (P : Word), P=L.reverse → Positive P → Thakur.Weak.PrefixPeriods A P →
      P.sum<2^n-1 → RegularNumerator one hd hq D big P.sum (fun i=>Thakur.Weak.inclusive A i P) := by
    induction L with
    | nil =>
      rintro _ rfl _ _ _
      refine ⟨1,?_,1,(series_rel (D.laws one hd big)).one⟩
      exact ⟨by simp only [List.reverse_nil,List.sum_nil,Nat.mul_zero,Nat.zero_div];exact Carlitz.Analytic.bounded_X 0,
        (coefficients_closed one hd).one,
        fun i=>by rw [(Polynomial.evaluate _).one];change 1=powK _ 0*(incl one hd).cast 1;rw [powK,(incl one hd).one,mul_one]⟩
    | cons a L ih =>
      rintro _ rfl pos per small;rw [List.reverse_cons] at pos per small ⊢
      let P:=L.reverse
      change Thakur.Weak.PrefixPeriods A (P++[a]) at per
      change RegularNumerator one hd hq D big (P++[a]).sum (fun i=>Thakur.Weak.inclusive A i (P++[a]))
      have pp : Positive P:=fun i hi=>pos i (List.mem_append_left _ hi)
      have pa : 0<a:=pos a (List.mem_append_right _ (List.mem_singleton_self _))
      have sum (U : Word) : (U++[a]).sum=a+U.sum:=by
        induction U with
        | nil=>simp
        | cons b U ih=>simp only [List.cons_append,List.sum_cons,ih];omega
      have wt:=sum P
      change (P++[a]).sum<_ at small;rw [wt] at small
      have prev:=ih P rfl pp (fun u v eq ne=>per u (v++[a]) (by rw [eq,List.append_assoc]) ne) (by omega)
      obtain ⟨x,lim,line⟩:=per (P++[a]) [] (List.append_nil _).symm (by simp)
      have l : Carlitz.Analytic.Weak.Limit (degreeSum (fun i=>powerSum A i a*Thakur.Weak.inclusive A i P)) x := by
        intro j;obtain ⟨L,hh⟩:=lim j
        refine ⟨L+1,fun i hi z hz=>?_⟩
        cases i with
        | zero => omega
        | succ i=>rw [weak_step];exact hh i (by omega) z hz
      rw [wt] at line ⊢
      have h:=extend_regular one hd A size hq D big pa small prev l line
      simpa only [weak_step] using h
  exact rec P.reverse P (List.reverse_reverse _).symm pos per small

theorem weak_at_theta (A : Alphabet K) {q : Nat} (hq : 1<q) (P : Word) {W : Poly R}
    (rep : Represents one hd hq P.sum (fun i=>Thakur.Weak.inclusive A i P) W) :
    (Polynomial.evaluate θ).cast W=1:=by
  have e:=rep.2.2 0
  change (Polynomial.evaluate θ).cast W=powK 1 P.sum*(incl one hd).cast (Thakur.Weak.inclusive A 0 P) at e
  rwa [Thakur.Weak.inclusive_initial,(incl one hd).one,pow_one_base,mul_one] at e

end MZV.ThakurVisibility.BinaryPole
