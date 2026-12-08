import ThakurBinaryWeakRegular
import ThakurBinaryWeakPrimeFactor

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

private theorem strip_even {T : Type v} [CutoffRing T] (a : T) (unit : HasUnitInverse a) (k : Nat) (g : Series T)
    (ev : supported 2 0 (powK (nodeFactor 2 a) k*g)) : supported 2 0 g:=by
  induction k with
  | zero=>simpa only [powK,one_mul] using ev
  | succ k ih=>apply ih;rw [powK,mul_assoc] at ev;exact even_strip a unit _ ev (by decide : 0<1)

private def ShapedNumerator {q n : Nat} (hq : 1<q) (D : Place K n) (big : 2≤n)
    (t : Nat) (S : Nat→Series K) :=
  ∃W : Poly R,Represents one hd hq t S W ∧ ∃T,EqCoeffs (D.rel one hd big) W.val T ∧ supported 2 0 T ∧
    (¬2∣t → ∃H : Series D.R, Bounded H ((t-1)/2) ∧ T=spread 2 (nodeFactor 1 D.α*spread 2 H))

private theorem extend_shape (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {n : Nat} (D : Place K n) (big : 2≤n) {a t : Nat} (pa : 0<a) (small : a+t<2^n-1)
    {S : Nat→Series K} (prev : ShapedNumerator one hd hq D big t S)
    {x : Series K} (lim : Carlitz.Analytic.Weak.Limit (degreeSum (fun i=>powerSum A i a*S i)) x)
    (line : Carlitz.Analytic.Jets.PeriodLine A.elems.length (a+t) x) :
    ShapedNumerator one hd hq D big (a+t) (fun i=>degreeSum (fun j=>powerSum A j a*S j) (i+1)):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨W,rW,V,rV,evenV,_⟩:=prev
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
  obtain ⟨J,j,bj,ej⟩:=nonresonant_solution one hd D big ch nr g _ (U*V) bg eq force
  have support_head {q : Nat} (hq' : 1<q) (sz' : q=2) : supported 2 0 (headPoly one hd hq' k).val:=by
    subst q;rw [head_val];exact (even_interpolation _ _).1
  have evenU:=relation_support (D.laws one hd big).zero (D.functional one hd big) rU (support_head hq size)
  have evenF:supported 2 0 (U*V):=support_mul evenU evenV
  let L:=nodeFactor 1 D.α
  have evenJ:supported 2 0 (powK L m*J):=by
    intro i hi;have eq:=congrArg (fun X:Series D.R=>X.coeff i) ej
    change (spread 2 J).coeff i=(powK L m*J).coeff i+(U*V).coeff i at eq
    rw [evenF i hi,add_zero,even_spread J i hi] at eq;exact eq.symm
  refine ⟨_,rr,spread A.elems.length J,?_,by rw [size];exact even_spread _,?_⟩
  · intro i;change D.rel one hd big (if _ then _ else 0) (if _ then _ else 0)
    split <;> first | exact j _ | exact (D.laws one hd big).zero
  · intro odd
    have sq:powK L 2=nodeFactor 2 (powK D.α 2):=by
      change nodeFactor 1 D.α*(nodeFactor 1 D.α*1)=_;rw [mul_one,square_factor D.characteristic,binary_factor D.characteristic]
    have mn:m=2*(m/2)+1:=by omega
    have factor:powK L m=powK (nodeFactor 2 (powK D.α 2)) (m/2)*L:=by
      calc _=powK L (2*(m/2)+1):=congrArg (powK L) mn
           _=_:=by rw [powK,←pow_iters,sq,mul_comm]
    rw [factor,mul_assoc] at evenJ
    have base:=strip_even _ (unit_pow (D.alpha_unit big) 2) _ _ evenJ
    refine ⟨oddSection J,fun i hi=>bj (2*i+1) (by omega),?_⟩
    rw [size];exact congrArg (spread 2) (odd_factor D.characteristic D.α J base)

private theorem weak_shaped (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {n : Nat} (D : Place K n) (big : 2≤n) (P : Word) (pos : Positive P)
    (per : Thakur.Weak.PrefixPeriods A P) (small : P.sum<2^n-1) :
    ShapedNumerator one hd hq D big P.sum (fun i=>Thakur.Weak.inclusive A i P):=by
  have rec (L : Word) : ∀ (P : Word), P=L.reverse → Positive P → Thakur.Weak.PrefixPeriods A P →
      P.sum<2^n-1 → ShapedNumerator one hd hq D big P.sum (fun i=>Thakur.Weak.inclusive A i P) := by
    induction L with
    | nil =>
      rintro _ rfl _ _ _
      refine ⟨1,?_,1,(series_rel (D.laws one hd big)).one,support_one _,fun h=>False.elim (h (Nat.dvd_zero _))⟩
      exact ⟨by simp only [List.reverse_nil,List.sum_nil,Nat.mul_zero,Nat.zero_div];exact Carlitz.Analytic.bounded_X 0,
        (coefficients_closed one hd).one,
        fun i=>by rw [(Polynomial.evaluate _).one];change 1=powK _ 0*(incl one hd).cast 1;rw [powK,(incl one hd).one,mul_one]⟩
    | cons a L ih =>
      rintro _ rfl pos per small;rw [List.reverse_cons] at pos per small ⊢
      let P:=L.reverse
      change Thakur.Weak.PrefixPeriods A (P++[a]) at per
      change ShapedNumerator one hd hq D big (P++[a]).sum (fun i=>Thakur.Weak.inclusive A i (P++[a]))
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
      have h:=extend_shape one hd A size hq D big pa small prev l line
      simpa only [weak_step] using h
  exact rec P.reverse P (List.reverse_reverse _).symm pos per small

/-- The shape of any regular inclusive numerator of odd weight, independently
of its prefix length. The bound is for the fourth-power section. -/
theorem weak_odd_factor (A : Alphabet K) (size : A.elems.length=2) (hq : 1<A.elems.length)
    {n : Nat} (D : Place K n) (big : 2≤n) (P : Word) (pos : Positive P)
    (per : Weak.PrefixPeriods A P) (small : P.sum<2^n-1) (odd : ¬2∣P.sum)
    (W : Poly R) (U : Series D.R) (rep : Represents one hd hq P.sum (fun i=>Weak.inclusive A i P) W)
    (reg : EqCoeffs (D.rel one hd big) W.val U) :
    ∃H : Series D.R, Bounded H ((P.sum-1)/2) ∧ U=spread 2 (nodeFactor 1 D.α*spread 2 H):=by
  obtain ⟨Z,rz,T,rt,_,shape⟩:=weak_shaped one hd A size hq D big P pos per small
  have wz:W=Z:=node_equal one hd hq _ _ (fun i=>(rep.2.2 i).trans (rz.2.2 i).symm)
  subst Z
  have ut:U=T:=by apply Series.ext;funext i;exact D.functional one hd big (reg i) (rt i)
  rw [ut];exact shape odd

end MZV.ThakurVisibility.BinaryPole
