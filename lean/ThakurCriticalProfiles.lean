import ThakurCriticalCutoffStep
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded bounded_X)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length

private theorem rep_one :
    Represents one hd hq 0 (fun _=>1) 1 :=
  ⟨by simp only [Nat.mul_zero,Nat.zero_div];exact bounded_X 0,(coefficients_closed one hd).one,
    fun _=>by rw [(Polynomial.evaluate _).one,powK,(incl one hd).one,mul_one]⟩

private theorem strict_sum (a : Nat) (w : Word) (n : Nat) :
    degreeSum (fun i=>powerSum A i a*cutoff (powerSum A) i w) n=cutoff (powerSum A) n (a::w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degreeSum,ih,cutoff_succ_cons]

private theorem weak_sum (a : Nat) (P : Word) (n : Nat) :
    degreeSum (fun i=>powerSum A i a*Thakur.Weak.inclusive A i P) (n+1)=Thakur.Weak.inclusive A n (P++[a]) := by
  simp only [Thakur.Weak.inclusive,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,Thakur.Weak.descending]

include hp size

/-- At and above its depth, an actual Eulerian strict cutoff has a
monomial initial polynomial, with the true minimal-chain valuation. -/
theorem strict_monomial (I : Word) (pos : Positive I)
    (all : ∀u T,I=u++T→T≠[]→Thakur.Weak.Eulerian A T)
    (d : Nat) (pd : 0<d) (rank : I.length≤d) :
    ∃G,Represents one hd hq I.sum (fun n=>cutoff (powerSum A) n I) G ∧
      MonoAt one hd (q:=A.elems.length) d I.sum (minChainOrder (degreeOrder A one hd) I) G := by
  let nu:=degreeOrder A one hd
  have grow:=SheatsExchange.degree_growth A hp size hq one hd
  induction I with
  | nil => exact ⟨1,rep_one one hd A hq,empty_mono one hd q₀ d⟩
  | cons a T ih =>
    have pa:=pos a (List.mem_cons_self ..)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    let a:=k+1
    let E:=fun n=>cutoff (powerSum A) n T
    let S:=fun n=>powerSum A n (k+1)*E n
    let b:=minChainOrder nu T
    let s:=minChainOrder nu ((k+1)::T)
    have pe : Positive T:=fun x hx=>pos x (List.mem_cons_of_mem _ hx)
    have len : T.length<d := by simpa using rank
    obtain ⟨G,rg,gm⟩:=ih pe (fun u t e ne=>all ((k+1)::u) t (by rw [e];rfl) ne) (by omega)
    let z:=zeta A ((k+1)::T)
    have lim : Carlitz.Analytic.Weak.Limit (degreeSum S) z := by
      intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
      dsimp only [S,E];rw [strict_sum];exact zeta_coefficient_stable A T pa (by omega)
    have eul:=all [] ((k+1)::T) rfl (by simp)
    have ord0:=cutoff_exact_order A nu one hd ((k+1)::T)
      (fun x hx=>degreeOrder_spec A one hd (pos x hx)) (fun x hx=>grow x (pos x hx)) d rank
    have ord : HasXOrder (degreeSum S d) s:=by dsimp only [S,E];rw [strict_sum];exact ord0
    have small : s<nu (k+1) d+b := by
      change nu (k+1) T.length+b<nu (k+1) d+b;exact Nat.add_lt_add_right (grow _ pa _ _ len) _
    have h:=(cutoff_monomial_step one hd A hp size hq k T.sum d s b pd E G rg gm z lim
      (Or.inr eul) eul.1 ord small).1
    simpa only [E,strict_sum] using h

/-- For the inclusive weak prefix, the normalized initial polynomial at
every positive chart is a single monomial of level zero. -/
theorem weak_monomial (P : Word) (pos : Positive P) (per : Thakur.Weak.PrefixPeriods A P) (d : Nat) (pd : 0<d) :
    ∃G,Represents one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) G ∧
      MonoAt one hd (q:=A.elems.length) d P.sum 0 G := by
  have rec (L : Word) : ∀ (P : Word), P=L.reverse → Positive P → Thakur.Weak.PrefixPeriods A P →
    ∃G,Represents one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) G ∧
      MonoAt one hd (q:=A.elems.length) d P.sum 0 G := by
    induction L with
    | nil => rintro _ rfl _ _;exact ⟨1,rep_one one hd A hq,empty_mono one hd q₀ d⟩
    | cons a L ih =>
      rintro _ rfl pos per;rw [List.reverse_cons] at pos per ⊢
      let P:=L.reverse
      have pp : Positive P:=fun x hx=>pos x (List.mem_append_left _ hx)
      have pa : 0<a:=pos a (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      let a:=k+1
      change Thakur.Weak.PrefixPeriods A (P++[a]) at per
      change ∃G,Represents one hd hq (P++[a]).sum (fun n=>Thakur.Weak.inclusive A n (P++[a])) G ∧ MonoAt one hd (q:=A.elems.length) d (P++[a]).sum 0 G
      obtain ⟨G,rep,mono⟩:=ih P rfl pp (fun u v eq ne=>per u (v++[a]) (by rw [eq,List.append_assoc]) ne)
      obtain ⟨x,lim,line⟩:=per (P++[a]) [] (List.append_nil _).symm (by simp)
      have l : Carlitz.Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n a*Thakur.Weak.inclusive A n P)) x := by
        intro j;obtain ⟨M,hh⟩:=lim j
        refine ⟨M+1,fun n hn i hi=>?_⟩
        cases n with
        | zero => omega
        | succ n=>rw [weak_sum];exact hh n (by omega) i hi
      have wt0 (U : List Nat) : (U++[a]).sum=a+U.sum := by
        induction U with
        | nil=>simp
        | cons b U ih=>simp only [List.cons_append,List.sum_cons,ih];omega
      have wt:=wt0 P
      have pair : (q₀-1)∣a+P.sum := by
        rcases line with z|lp
        · obtain ⟨M,h⟩:=lim 0
          have nv:=h M (by omega) 0 (by omega)
          rw [Thakur.Weak.inclusive_constant A _ pos,z] at nv
          exact False.elim (one nv)
        · rw [wt] at lp;exact lp.1
      have ord : HasXOrder (degreeSum (fun n=>powerSum A n a*Thakur.Weak.inclusive A n P) d) 0 := by
        refine ⟨by omega,?_⟩
        obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
        rw [weak_sum,Thakur.Weak.inclusive_constant A _ pos];exact one
      have gr:=SheatsExchange.degree_growth A hp size hq one hd a pa 0 d pd
      rw [degreeOrder_zero A one hd pa] at gr
      rw [wt] at line ⊢
      have h:=(cutoff_monomial_step one hd A hp size hq k P.sum d 0 0 pd _ G rep mono x l line pair ord (by change 0<degreeOrder A one hd a d+0;omega)).2
      simpa only [weak_sum] using h
  exact rec P.reverse P (List.reverse_reverse _).symm pos per

end MZV.ThakurGauss
