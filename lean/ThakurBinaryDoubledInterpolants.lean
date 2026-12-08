import ThakurBinaryResidueParity

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape BinaryPrime TerminalLucas
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- Doubling the weight squares both the actual binary head polynomial
and the actual strict cutoff polynomial as identities in their variable. -/
theorem doubled_interpolants (A : Alphabet K) (size : A.elems.length=2) (p : Nat) (pos : 0<p) :
    let N:=mapNodes constants (nodes one hd (by decide : 1<2))
    interpolator N (X 1) (2*p-1)=powK (interpolator N (X 1) (p-1)) 2 ∧
    cutoffCoeff N (X 1) (2*p)=powK (cutoffCoeff N (X 1) p) 2 := by
  let q:=A.elems.length;have hq:1<q:=by dsimp[q];omega
  let N:=nodes one hd hq;let M:=mapNodes Polynomial.consts N
  have sz:A.elems.length=2^1:=by simpa using size
  have small:p-1+1=p:=by omega
  have twice:2*p-1+1=2*p:=by omega
  let C:=incl one hd
  have mapp (n : Nat) (x y : Series K) (eq : y=powK x 2) :
      powK (ell N n) (2*p)*C.cast y=powK (powK (ell N n) p*C.cast x) 2:=by
    rw [eq,pow_mul,C.pow,pow_iters,Nat.mul_comm p 2]
  have cn (y : R) : mapNodes (Polynomial.evaluate y) (mapNodes Polynomial.consts N)=N:=by
    cases N with | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
  have h1:interpolator M Polynomial.Z (2*p-1)=powK (interpolator M Polynomial.Z (p-1)) 2:=by
    apply node_equal one hd hq;intro n
    let y:=iterate q θ n
    change (Polynomial.evaluate y).cast (interpolator M Polynomial.Z _)=_
    rw [(Polynomial.evaluate y).pow,map_interpolator,map_interpolator,Polynomial.eval_Z,cn]
    have big:=actual_interpolation one hd A prime_two sz hq n (2*p-1)
    have low:=actual_interpolation one hd A prime_two sz hq n (p-1)
    rw [twice] at big;rw [small] at low;rw [big,low]
    apply mapp;have pow:=powerSum_scale_prime_power A one hd prime_two sz n p 1
    simpa only [Nat.pow_one,Nat.mul_comm p 2] using pow
  have h2:cutoffCoeff M Polynomial.Z (2*p)=powK (cutoffCoeff M Polynomial.Z p) 2:=by
    apply node_equal one hd hq;intro n
    let y:=iterate q θ n
    change (Polynomial.evaluate y).cast (cutoffCoeff M Polynomial.Z _)=_
    rw [(Polynomial.evaluate y).pow,map_cutoffCoeff,map_cutoffCoeff,Polynomial.eval_Z,cn]
    have big:=actual_cutoff one hd A prime_two sz hq n (2*p-1) (by rw [size];exact Nat.one_dvd _)
    have low:=actual_cutoff one hd A prime_two sz hq n (p-1) (by rw [size];exact Nat.one_dvd _)
    rw [twice] at big;rw [small] at low;rw [big,low]
    apply mapp
    have pw:=FrobeniusDescent.cutoff_frobenius A one hd prime_two sz [p] n 1
    simpa only [List.map_cons,List.map_nil,Nat.pow_one] using pw
  have liftI:=congrArg (@Polynomial.incl R _).cast h1
  have liftC:=congrArg (@Polynomial.incl R _).cast h2
  have maps:mapNodes (@Polynomial.incl R _) M=mapNodes constants N:=by dsimp only [M];cases N;rfl
  rw [Polynomial.incl.pow,map_interpolator,map_interpolator,maps] at liftI
  rw [Polynomial.incl.pow,map_cutoffCoeff,map_cutoffCoeff,maps] at liftC
  have trans {q' : Nat} (hq':1<q') (eq:q'=2) :
    let N':=mapNodes constants (nodes one hd hq')
    (interpolator N' (X 1) (2*p-1)=powK (interpolator N' (X 1) (p-1)) 2 ∧
     cutoffCoeff N' (X 1) (2*p)=powK (cutoffCoeff N' (X 1) p) 2) →
    let N₂:=mapNodes constants (nodes one hd (by decide : 1<2))
    (interpolator N₂ (X 1) (2*p-1)=powK (interpolator N₂ (X 1) (p-1)) 2 ∧
     cutoffCoeff N₂ (X 1) (2*p)=powK (cutoffCoeff N₂ (X 1) p) 2):=by subst q';exact id
  exact trans hq size ⟨liftI,liftC⟩

/-- In characteristic two the square of an even-power polynomial has
only exponents divisible by four. -/
theorem fourth_support {T : Type v} [CutoffRing T] (ch : (1:T)+1=0) (F : Series T)
    (bf : isPoly F) (even : supported 2 0 F) : supported 4 0 (powK F 2):=by
  have cs:(1:Series T)+1=0:=by change constants.cast 1+constants.cast 1=(0:Series T);rw [←constants.add,ch,constants.zero]
  let trunc:=fun n=>degreeSum (fun i=>monomial i (F.coeff i)) n
  have cf (n j : Nat) : (trunc n).coeff j=if j<n then F.coeff j else 0:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      change (trunc n).coeff j+(if j=n then F.coeff n else 0)=_
      rw [ih];by_cases jt:j=n
      · subst j;rw [if_pos rfl,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _),zero_add]
      · rw [if_neg jt,add_zero];by_cases h:j<n <;> simp [h,show (j<n+1)↔j<n by omega]
  have supp (n : Nat) : supported 4 0 (powK (trunc n) 2):=by
    induction n with
    | zero=>rw [show trunc 0=0 from rfl,pow_zero_base (by decide : 0<2)];intro _ _;rfl
    | succ n ih=>
      change supported 4 0 (powK (trunc n+monomial n (F.coeff n)) 2)
      rw [(binary_frobenius cs).add];apply support_add ih
      change supported 4 0 (monomial n (F.coeff n)*(monomial n (F.coeff n)*1))
      rw [mul_one,Carlitz.Analytic.mono_mul]
      intro i hi;change (if i=n+n then _ else 0)=0
      by_cases eq:i=n+n
      · rw [if_pos eq,even n (by omega),mul_zero]
      · rw [if_neg eq]
  obtain ⟨d,bd⟩:=bf
  have eq:trunc (d+1)=F:=by
    apply Series.ext;funext i;rw [cf];by_cases small:i<d+1
    · rw [if_pos small]
    · rw [if_neg small,bd i (by omega)]
  exact eq ▸ supp (d+1)

theorem doubled_fourth_support (A : Alphabet K) (size : A.elems.length=2) (p : Nat) (pos : 0<p) :
    let N:=mapNodes constants (nodes one hd (by decide : 1<2))
    supported 4 0 (interpolator N (X 1) (2*p-1)) ∧ supported 4 0 (cutoffCoeff N (X 1) (2*p)):=by
  let N:=nodes one hd (by decide : 1<2)
  have cc:(1:R)+1=0:=by simpa only using BinaryPlace.char_two one hd A size (1:R)
  have h:=doubled_interpolants one hd A size p pos
  dsimp only;rw [h.1,h.2]
  exact ⟨fourth_support cc _ ⟨_,interpolator_bounded (by decide : 1<2) N _⟩ (even_interpolation N _).1,
    fourth_support cc _ ⟨_,cutoff_bounded (by decide : 1<2) N _⟩ (even_interpolation N _).2⟩

end MZV.ThakurVisibility.BinaryPole
