import ThakurOriginExtension

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts CarlitzCutoffInterpolation
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size

theorem strict_origin (I : Word) (C : Nat) (pos : Positive (I++[(q₀-1)*C]))
    (all : ∀u T,I++[(q₀-1)*C]=u++T→T≠[]→Thakur.Weak.Eulerian A T) :
    let E:=I++[(q₀-1)*C]
    ∃P,Represents one hd hq E.sum (fun n=>cutoff (powerSum A) n E) P ∧
      AtOrigin one hd P (Terminal.terminalOrder p q₀ C) := by
  let c:=(q₀-1)*C
  let m:=Terminal.terminalOrder p q₀ C
  induction I with
  | nil =>
    obtain ⟨P,rP⟩:=strict_cutoffs one hd A hp size hq [c] pos all
    refine ⟨P,rP,?_⟩
    apply singleton_at_origin one hd A hp size hq C (pos c (by simp [c])) P
    simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using rP
  | cons a I ih =>
    let E:=I++[c]
    have pp : Positive E:=fun i hi=>pos i (List.mem_cons_of_mem _ hi)
    have sub (u T : Word) (eq : E=u++T) (ne : T≠[]) : Thakur.Weak.Eulerian A T :=
      all (a::u) T (by change a::E=a::(u++T);rw [eq]) ne
    obtain ⟨P,rP,ord⟩:=ih pp sub
    have pa:=pos a (List.mem_cons_self ..)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    let S:=fun n=>cutoff (powerSum A) n E
    let v:=zeta A ((k+1)::E)
    have full:=all [] ((k+1)::E) rfl (by simp)
    have lim : Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n (k+1)*S n)) v := by
      intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
      dsimp only [S];rw [OrdinaryGauge.strict_step];exact zeta_coefficient_stable A E pa (by omega)
    obtain ⟨G,_,rG,_,oG,_,_⟩:=origin_extension one hd A hp size hq k E.sum m S P rP ord v lim (Or.inr full) full.1
    have s0 : S 0=0 := by cases I <;> rfl
    refine ⟨G,?_,oG s0⟩
    simpa only [S,OrdinaryGauge.strict_step,List.sum_cons] using rG

omit hp size in
private theorem empty_rep_origin :
    Represents one hd hq 0 (fun _=>1) 1 ∧ AtOrigin one hd (1:Poly R) 0 := by
  constructor
  · exact ⟨by simp only [Nat.mul_zero,Nat.zero_div];exact Analytic.bounded_X 0,(coefficients_closed one hd).one,
      fun _=>by rw [(Polynomial.evaluate _).one,powK,(incl one hd).one,mul_one]⟩
  · apply origin_unit one hd _ _ (Polynomial.evaluate θ).one
    change ChartBound one hd ((dilate θ).cast 1) 0
    rw [(dilate θ).one];exact (Reduction.oneR one hd).integral

theorem weak_origin (P : Word) (pos : Positive P) (per : Thakur.Weak.PrefixPeriods A P) :
    ∃G,Represents one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) G ∧ AtOrigin one hd G 0 := by
  have rec (L : Word) : ∀ (P : Word), P=L.reverse → Positive P → Thakur.Weak.PrefixPeriods A P →
    ∃G,Represents one hd hq P.sum (fun n=>Thakur.Weak.inclusive A n P) G ∧ AtOrigin one hd G 0 := by
    induction L with
    | nil => rintro _ rfl _ _;exact ⟨1,empty_rep_origin one hd A hq⟩
    | cons a L ih =>
      rintro _ rfl pos per;rw [List.reverse_cons] at pos per ⊢
      let P:=L.reverse
      have pp : Positive P:=fun x hx=>pos x (List.mem_append_left _ hx)
      have pa : 0<a:=pos a (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      let a:=k+1
      change Thakur.Weak.PrefixPeriods A (P++[a]) at per
      change ∃G,Represents one hd hq (P++[a]).sum (fun n=>Thakur.Weak.inclusive A n (P++[a])) G ∧ AtOrigin one hd G 0
      obtain ⟨G,rep,ord⟩:=ih P rfl pp (fun u v eq ne=>per u (v++[a]) (by rw [eq,List.append_assoc]) ne)
      obtain ⟨v,lim,line⟩:=per (P++[a]) [] (List.append_nil _).symm (by simp)
      have l : Analytic.Weak.Limit (degreeSum (fun n=>powerSum A n a*Thakur.Weak.inclusive A n P)) v := by
        intro j;obtain ⟨M,hh⟩:=lim j
        refine ⟨M+1,fun n hn i hi=>?_⟩
        cases n with
        | zero => omega
        | succ n=>rw [OrdinaryGauge.weak_step];exact hh n (by omega) i hi
      have wt0 (U : List Nat) : (U++[a]).sum=a+U.sum := by
        induction U with
        | nil=>simp
        | cons b U ih=>simp only [List.cons_append,List.sum_cons,ih];omega
      have wt:=wt0 P
      have div : (q₀-1)∣a+P.sum := by
        rcases line with z|lp
        · obtain ⟨M,h⟩:=lim 0
          have nv:=h M (by omega) 0 (by omega)
          rw [Thakur.Weak.inclusive_constant A _ pos,z] at nv
          exact False.elim (one nv)
        · rw [wt] at lp;exact lp.1
      rw [wt] at line
      obtain ⟨_,H,_,rH,_,ordH,_⟩:=origin_extension one hd A hp size hq k P.sum 0 _ G rep ord v l line div
      refine ⟨H,?_,ordH (Thakur.Weak.inclusive_initial A P)⟩
      simpa only [OrdinaryGauge.weak_step,wt] using rH
  exact rec P.reverse P (List.reverse_reverse _).symm pos per

end MZV.ThakurGauss
