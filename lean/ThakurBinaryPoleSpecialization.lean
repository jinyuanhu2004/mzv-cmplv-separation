import ThakurBinaryPoleGauge
import ThakurLocalSpecialization

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues PacketCoefficients TerminalLucas
open CarlitzInterpolationAmbient ValueAlgebra OrdinaryGauge WordCuts BinaryResidue BinaryPrime
open MZV.Carlitz.Analytic (Bounded)
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]
variable {E : S→T→Prop} (rel : RingRelation E)
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun a b:U=>a*b) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun a b:U=>a*b) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun a b:U=>a+b) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun a b:U=>a+b) := ⟨add_comm⟩

include rel
private theorem sumBelow_rel (n : Nat) (f : Fin n→S) (g : Fin n→T) (h : ∀i,E (f i) (g i)) :
    E (sumBelow n f) (sumBelow n g) := by
  induction n with
  | zero=>exact rel.zero
  | succ n ih=>exact rel.add (h 0) (ih _ _ (fun i=>h i.succ))

theorem mono_rel (n : Nat) {a : S} {b : T} (ab : E a b) : EqCoeffs E (monomial n a) (monomial n b) := by
  intro i;change E (if i=n then a else 0) (if i=n then b else 0)
  split <;> first | exact ab | exact rel.zero

theorem series_rel : RingRelation (EqCoeffs E) where
  zero _:=rel.zero
  one:=mono_rel rel 0 rel.one
  add h g i:=rel.add (h i) (g i)
  neg h i:=rel.neg (h i)
  mul h g i:=sumBelow_rel rel (i+1) _ _ (fun j=>rel.mul (h j.val) (g (i-j.val)))
omit rel

theorem scalar_scale (u : Nat→T) (j : Nat) :
    poleScale (fun i=>Lift (u i)) j=Lift (poleScale u j) := by
  have iL (k : Nat) : invList (fun i=>Lift (u i)) k=Lift (invList u k) := by
    induction k with
    | zero=>rfl
    | succ k ih=>change Lift (u k)*invList _ k=Lift (u k*invList u k);rw [ih];exact (constants.mul ..).symm
  have iD (k : Nat) : invPowers (fun i=>Lift (u i)) k=Lift (invPowers u k) := by
    induction k with
    | zero=>rfl
    | succ k ih=>change Lift (u k)*powK (invPowers _ k) 2=Lift (u k*powK (invPowers u k) 2);rw [ih,←constants.pow];exact (constants.mul ..).symm
  unfold poleScale;rw [iL,iD,←constants.pow,←constants.pow,←constants.mul,←constants.mul]

theorem invertible_scale (u : Nat→T) {j : Nat} (pos : 0<j) (units : ∀i,i<j→HasUnitInverse (u i)) :
    HasUnitInverse (poleScale u j) := by
  have inv (i : Nat) (le:i≤j) : HasUnitInverse (invList u i) ∧ HasUnitInverse (invPowers u i):=by
    induction i with
    | zero=>exact ⟨unit_one,unit_one⟩
    | succ i ih=>have pd:=ih (by omega);exact ⟨unit_mul (units i (by omega)) pd.1,unit_mul (units i (by omega)) (unit_pow pd.2 _)⟩
  have h:=inv j (Nat.le_refl _)
  exact unit_mul (unit_mul h.1 (unit_pow h.2 _)) (unit_pow (units 0 pos) _)

private theorem series_char (ch : (1:T)+1=0) : (1:Series T)+1=0 :=
  ((constants.add 1 1).symm.trans ((congrArg constants.cast ch).trans constants.zero))

private theorem spr_shift (ch : (1:T)+1=0) (a : T) (k : Nat) (F : Series T) :
    spread 4 (shiftFactor a k*F)=shiftFactor a (4*k)*spread 4 F := by
  have same (k : Nat) : nodeFactor k a=shiftFactor a k := by
    rw [nodeFactor,sub_eq_add_neg]
    have h:=BinaryPrime.twice (series_char ch) (X k)
    rw [(neg_unique h).symm];rfl
  rw [←same,spread_node (by decide : 0<4),same]

/-- Return to the original y-chart from the y⁴ coefficient obstruction. -/
theorem scaled_product (ch : (1:T)+1=0) (a : T) (r : Nat) :
    let j:=r+2;let m:=2^(r+1)
    (Lift a+powK (X 1:Series T) (2^(j+1)))*(powK (Lift a) 4+powK (X 1) 4)*powK (linearFactors (Lift a) (X 1) j) 2=
      spread 4 (shiftFactor a m*(shiftFactor (powK a 4) 1*prod (powK a 2) j)) := by
  let fr:=binary_frobenius (series_char ch)
  have factors (j : Nat) : powK (linearFactors (Lift a) (X 1) j) 2=spread 4 (prod (powK a 2) j) := by
    induction j with
    | zero=>
      change powK (1:Series T) 2=spread 4 1;rw [pow_one_base]
      apply Series.ext;funext n;change (if n=0 then 1 else 0)=(if n%4=0 then (if n/4=0 then 1 else 0) else 0)
      by_cases z:n=0
      · subst n;rfl
      · rw [if_neg z];by_cases d:n%4=0
        · rw [if_pos d,if_neg (by omega)]
        · rw [if_neg d]
    | succ j ih=>
      rw [linearFactors,pow_mul,fr.add,←constants.pow,pow_iters,Xpow,Nat.one_mul,ih,prod,spr_shift ch]
      rw [Nat.pow_succ,show 2^j*2*2=4*2^j by omega];rfl
  dsimp only
  rw [factors,←constants.pow,Xpow,Xpow,Nat.one_mul,Nat.one_mul,spr_shift ch,spr_shift ch,Nat.mul_one]
  rw [show 2^(r+2+1)=4*2^(r+1) by rw [Nat.pow_succ 2 (r+2),Nat.pow_succ 2 (r+1)];omega]
  change (shiftFactor a _*shiftFactor _ _)*_=shiftFactor _ _*(shiftFactor _ _*_)
  rw [mul_assoc]

section
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local instance : CutoffRing R := ambientRing one dom

/-- Excludes the odd-odd family from the actual Eulerian locus, given a single
finite-place coefficient-ring specialization of the original rational field. -/
theorem exclude_at_place (A : Alphabet K) (size : A.elems.length=2) (r : Nat)
    (α : T) (u : Nat→T) {V : R→T→Prop} (laws : RingRelation V)
    (fn : ∀{x a b},V x a→V x b→a=b) (th : V θ α) (ch : (1:T)+1=0)
    (orbit : powK α (2^(r+3))=α)
    (lo : ∀i,i<r+2→V ((nodes one dom (by decide : 1<2)).inv i) (u i))
    (units : ∀i,i<r+2→HasUnitInverse (u i))
    (live : powK (powK α 2) r*((α+powK α 2)*(powK α 2+powK α 4))≠0) :
    ¬Weak.Eulerian A [2^(r+3)-1,2^(r+3)+1] := by
  intro eu
  let j:=r+2;let C:=2^(j+1);let m:=2^(r+1);let w:=2*C
  let N:=nodes one dom (by decide : 1<2)
  let M:=mapNodes constants N
  let B:=bracket 2 θ (j+1)
  let F:=Lift B*(specialPolynomial M j (X 1)*cutoffCoeff M (X 1) (C+1))
  let σ:=poleScale u j
  let R₀:=shiftFactor α m*(shiftFactor (powK α 4) 1*prod (powK α 2) j)
  have exp : w=8*m:=by dsimp only [w,C,m,j];rw [Nat.pow_succ 2 (r+2),Nat.pow_succ 2 (r+1)];omega
  obtain ⟨H,c,bh,eq⟩:=source_gauge one dom A size j (by dsimp [j];omega) eu
  change spread 2 H+(Lift (powK θ w)+X w)*H=F+Lift c at eq
  have ser:=series_rel laws
  have var : EqCoeffs V (X 1) (X 1):=mono_rel laws 1 laws.one
  have chr:=series_char ch
  have point : EqCoeffs V M.t (Lift α):=mono_rel laws 0 th
  have orb : powK (Lift α) (2^(j+1))=Lift α:=by rw [←constants.pow];exact congrArg Lift orbit
  have bracketLift : bracket 2 M.t (j+1)=Lift B:=by
    change bracket 2 (constants.cast θ) (j+1)=constants.cast (bracket 2 θ (j+1))
    rw [bracket,bracket,map_sub,map_iter]
  have red:=forcing_residue ser M (X 1) (Lift α) (X 1) point var chr (binary_frobenius chr)
    (fun i=>Lift (u i)) (j:=j) (by dsimp [j];omega) (fun i hi=>mono_rel laws 0 (lo i hi)) orb
  rw [bracketLift,scalar_scale,scaled_product ch α r] at red
  change EqCoeffs V F (Lift σ*spread 4 R₀) at red
  have atTop : V (powK θ w) (powK α 2) := by
    have p:=map_pow laws th w
    have e:powK α w=powK α 2:=by
      calc _=powK (powK α C) 2 := by rw [pow_iters];dsimp only [w];rw [Nat.mul_comm]
           _=_ := by rw [show powK α C=α from orbit]
    rwa [e] at p
  obtain ⟨J,d,bj,eg⟩:=transfer laws fn atTop (w:=w) (by dsimp [w,C];have:=Nat.pow_pos (by decide : 0<2) (n:=j+1);omega) H F _ c bh eq red
  have sc:HasUnitInverse σ:=invertible_scale u (j:=j) (by dsimp [j];omega) units
  obtain ⟨v,inv⟩:=sc
  let J':=Lift v*J
  have bj':Bounded J' (8*m-1):=by
    intro i hi;change (Lift v*J).coeff i=0;rw [lift_coeff,bj i (by rw [exp];exact hi),mul_zero]
  apply original_obstacle_of_coefficient α (powK α 2) (powK α 4) r live J' (v*d) bj'
  change spread 2 (Lift v*J)+(Lift (powK α 2)+X (8*m))*(Lift v*J)=spread 4 R₀+Lift (v*d)
  rw [←exp,spread_scale,show (Lift (powK α 2)+X w)*(Lift v*J)=Lift v*((Lift (powK α 2)+X w)*J) by ac_rfl,←mul_add,eg,mul_add,
    ←mul_assoc,←constants.mul,mul_comm v σ,inv,constants.one,one_mul,←constants.mul]

end
end MZV.ThakurVisibility.BinaryPole
