import ThakurBinaryOrbitMatrix
import ThakurBinaryPoleSpecialization
import ThakurOriginCoordinates

namespace MZV.ThakurVisibility.BinaryPole
open Thakur Carlitz CutoffRing Joint FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzCanonical
open ThakurGauss CarlitzResidues TerminalLucas CarlitzInterpolation PacketCoefficients
open Carlitz.Analytic (Bounded bounded_add bounded_mul bounded_X)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

/-- Finite evaluation into another coefficient algebra, with an explicit
degree bound. -/
theorem subst_sum (f : ScalarMap S T) (y : T) (P : Poly S) {d : Nat} (bd : Bounded P.val d) :
    (substitute f y).cast P=degreeSum (fun j=>f.cast (P.val.coeff j)*powK y j) (d+1) := by
  let Q:=(coefficientMap f).cast P
  have bound : Bounded Q.val d:=fun i hi=>by change f.cast (P.val.coeff i)=0;rw [bd i hi,f.zero]
  exact Polynomial.value_eq y Q bound

private theorem fiber_sum {E:S→T→Prop} (rel : RingRelation E) (f : Nat→S) (g : Nat→T) (n : Nat)
    (h : ∀i,i<n→E (f i) (g i)) : E (degreeSum f n) (degreeSum g n):=by
  induction n with
  | zero=>exact rel.zero
  | succ n ih=>exact rel.add (ih (fun i hi=>h i (by omega))) (h n (by omega))

/-- Any evaluation at a regular point has regular coefficients. -/
theorem subst_regular {E:S→T→Prop} (rel : RingRelation E) {P : Poly S}
    (pc : ∀i,∃v,E (P.val.coeff i) v) {y : Series S} {z : Series T} (yz : EqCoeffs E y z) :
    ∃W,EqCoeffs E ((substitute constants y).cast P) W:=by
  obtain ⟨d,bd⟩:=P.property
  let g:=fun i=>(pc i).choose
  refine ⟨degreeSum (fun j=>Lift (g j)*powK z j) (d+1),?_⟩
  rw [subst_sum constants y P bd]
  apply fiber_sum (series_rel rel)
  intro i _
  exact (series_rel rel).mul (mono_rel rel 0 (pc i).choose_spec) (map_pow (series_rel rel) yz i)

theorem subst_spread (P : Poly S) (y : Series S) :
    (substitute constants y).cast (spreadPoly 2 P)=(substitute constants (powK y 2)).cast P:=by
  let f : ScalarMap S (Series S):=constants
  have e : (coefficientMap f).cast (spreadPoly 2 P)=spreadPoly 2 ((coefficientMap f).cast P):=by
    apply Subtype.ext;apply Series.ext;funext i
    change f.cast (if i%2=0 then P.val.coeff (i/2) else 0)=(if i%2=0 then f.cast (P.val.coeff (i/2)) else 0)
    split <;> first | rfl | exact f.zero
  change (Polynomial.evaluate y).cast ((coefficientMap f).cast (spreadPoly 2 P))=_
  rw [e,spreadPoly_eval (by decide)]
  rfl

private theorem highest {a : S} (j : Nat) : ((powK (translate a) j).coeff j)=1:=by
  rw [shift_power_coeff,if_pos (Nat.le_refl _),Nat.sub_self,binom_zero,powK,mul_one]

/-- Every bounded polynomial admits an expansion of the same degree in
powers of y−a over an arbitrary coefficient ring. -/
theorem shifted_expansion (a : S) (P : Poly S) {w : Nat} (bd : Bounded P.val w) :
    ∃x : Nat→S,P=degreeSum (fun j=>Polynomial.consts.cast (x j)*powK (Polynomial.Z-Polynomial.consts.cast a) j) (w+1):=by
  let B:Poly S:=Polynomial.Z-Polynomial.consts.cast a
  have Bpow (j : Nat) : (powK B j).val=powK (translate a) j:=by
    change Polynomial.incl.cast (powK B j)=_;rw [Polynomial.incl.pow];change powK (Polynomial.incl.cast (Polynomial.Z-Polynomial.consts.cast a)) j=_;rw [map_sub];rfl
  induction w generalizing P with
  | zero=>
    refine ⟨fun _=>P.val.coeff 0,?_⟩
    change P=0+Polynomial.consts.cast (P.val.coeff 0)*1
    rw [zero_add,mul_one]
    apply Subtype.ext;apply Series.ext;funext i;cases i with
    | zero=>rfl
    | succ i=>exact bd _ (by omega)
  | succ w ih=>
    let k:=w+1
    let b:=P.val.coeff k
    let T:=Polynomial.consts.cast b*powK B k
    let Q:=P-T
    have tm (i : Nat) : T.val.coeff i=b*(powK (translate a) k).coeff i:=by
      change (Polynomial.incl.cast (Polynomial.consts.cast b*powK B k)).coeff i=_
      rw [Polynomial.incl.mul];change (Lift b*(powK B k).val).coeff i=_
      rw [lift_coeff,Bpow]
    have qb : Bounded Q.val w:=by
      intro i hi
      change P.val.coeff i+ -(T.val.coeff i)=0
      rw [tm]
      by_cases eq:i=k
      · subst i;rw [highest,mul_one];exact add_neg _
      · have gt:k<i:=by dsimp[k];omega
        rw [bd i gt,shift_power_coeff,if_neg (by omega),mul_zero,neg_zero,add_zero]
    obtain ⟨x,hx⟩:=ih Q qb
    let x':=fun i=>if i=k then b else x i
    have lower : degreeSum (fun j=>Polynomial.consts.cast (x' j)*powK B j) k=Q:=by
      rw [hx];apply degree_eq;intro j hj
      change Polynomial.consts.cast (if j=k then b else x j)*_=_
      rw [if_neg (by omega)]
    refine ⟨x',?_⟩
    change P=degreeSum (fun j=>Polynomial.consts.cast (x' j)*powK B j) k+Polynomial.consts.cast (x' k)*powK B k
    rw [lower,show x' k=b from if_pos rfl];exact (sub_plus P T).symm

theorem eval_shifted (a : S) (P : Poly S) (x : Nat→S) (w : Nat)
    (rep : P=degreeSum (fun j=>Polynomial.consts.cast (x j)*powK (Polynomial.Z-Polynomial.consts.cast a) j) w)
    (y : Series S) : (substitute constants y).cast P=degreeSum (fun j=>Lift (x j)*powK (y-Lift a) j) w:=by
  let f:=substitute constants y
  rw [rep]
  clear rep P
  induction w with
  | zero=>exact f.zero
  | succ k ih=>
    rw [degreeSum,f.add,degreeSum]
    rw [show f.cast (degreeSum _ k)=_ from ih,f.mul,f.pow,map_sub,subst_const,subst_const,subst_Z]

end MZV.ThakurVisibility.BinaryPole
