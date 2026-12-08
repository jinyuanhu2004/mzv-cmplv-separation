import ThakurBinaryThreeFiveClearing

namespace MZV.ThakurVisibility.BinaryShape.ThreeFive
open Thakur Carlitz Carlitz.Analytic CarlitzResidues CutoffRing Joint WordCuts FieldMoments FiniteFieldAverage
open CarlitzSubspace CarlitzPellarin Thakur.FrobeniusDescent CarlitzInterpolation CarlitzInterpolationAmbient ValueAlgebra ThakurGauss
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local notation "S" => Series K
local notation "R" => Coefficient one hd
local notation "I" => incl one hd
local notation "t" => theta one hd
local notation "xp" => BinaryFactors.xpower one hd
omit [CutoffRing K] in
private theorem binary_large (sz : A.elems.length=2) : 1<A.elems.length:=by omega
local notation "N₀" => nodes one hd (binary_large A size)
local instance : CutoffRing R := ambientRing one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩
private abbrev increment (p q n : Nat) := powerSum A n q*Thakur.Weak.inclusive A n [p]

/-- Explicit ordinary interpolation identities for the two increments. -/
structure IncrementIdentities : Prop where
  exceptional : ∀n,
    let E:=powK t 2+t
    let H:=E+1
    let B:=powK t 2*(H*H)+t*(E*E)
    let Z:=powK (iterate A.elems.length t n) 4
    let k:=powK (powK t 4+t) 2*powK E 3
    k*(powK (ell N₀ n) 8*(I).cast (increment A 3 5 n))=(powK t 2+Z)*(B+Z)*(t+Z)
  diagonal : ∀n,
    let Z:=powK (iterate A.elems.length t n) 4
    powK (powK t 2+t) 4*(powK (ell N₀ n) 8*(I).cast (increment A 4 4 n))=(powK t 2+Z)*(powK t 2+Z)

include one hd size
private theorem even_increment (data : IncrementIdentities one hd A size) (n : Nat) :
    supported 2 0 (scalarC*increment A 3 5 n+scalarD*increment A 4 4 n):=by
  let E:=powK t 2+t
  let H:=E+1
  let V:=H*H
  let B:=powK t 2*V+t*(E*E)
  let Y:=powK (iterate A.elems.length t n) 2
  let Z:=Y*Y
  let L:=ell N₀ n
  let L':=invL N₀ n
  let X:=xp 14
  let P:=powK (powK t 4+t) 2*powK E 3
  let b:=(I).cast (increment A 3 5 n)
  let e:=(I).cast (increment A 4 4 n)
  have yt : powK (iterate A.elems.length t n) 4=Z:=by
    change powK _ (2+2)=powK _ 2*powK _ 2
    exact FieldMoments.pow_add ..
  have eq35 : P*(powK L 8*b)=(powK t 2+Z)*(B+Z)*(t+Z):=by simpa only [←yt] using data.exceptional n
  have eq44 : powK E 4*(powK L 8*e)=(powK t 2+Z)*(powK t 2+Z):=by simpa only [←yt] using data.diagonal n
  obtain ⟨r,rep⟩:=three_five_polynomial_square one hd A size t Y
  have tt : powK t 2=t*t:=by simp only [powK,mul_one]
  have g : (powK t 2+Z)*(B+Z)*(t+Z)+(t*V)*((powK t 2+Z)*(powK t 2+Z))=r*r:=by
    simpa only [E,B,H,V,Z,tt] using rep
  rw [←eq35,←eq44] at g
  have inv : powK L' 8*powK L 8=1:=by
    rw [←pow_mul,mul_comm L',show L*L'=1 from unit_ell N₀ n,pow_one_base]
  have x7 : xp 14=xp 7*xp 7:=BinaryFactors.x_add one hd 7 7
  apply supported_of_ambient_square A one hd size (z:=((xp 7)*powK L' 4)*r)
  rw [ScalarMap.add,(I).mul scalarC (increment A 3 5 n),(I).mul scalarD (increment A 4 4 n),clear_C one hd,clear_D one hd]
  change (X*P)*b+(X*(t*powK H 2*powK E 4))*e=_
  have vh : powK H 2=V:=by dsimp only [V];simp only [powK,mul_one]
  rw [vh]
  calc
    _ = (X*(powK L' 8*powK L 8))*(P*b+(t*V)*(powK E 4*e)) := by rw [inv,mul_one,mul_add];ac_rfl
    _ = (X*powK L' 8)*(P*(powK L 8*b)+(t*V)*(powK E 4*(powK L 8*e))) := by simp only [mul_add];ac_rfl
    _ = _ := by rw [g,show X=xp 7*xp 7 from x7,show powK L' 8=powK L' 4*powK L' 4 from FieldMoments.pow_add L' 4 4];ac_rfl

/-- The two interpolation formulas exclude the entire [3,5] branch
for even terminal entries by extracting the odd coefficient part. -/
theorem exclude (data : IncrementIdentities one hd A size) {a c : Nat} (m : Minimal A [3,5] a c)
    (ea : 2∣a) (ec : 2∣c) : False:=by
  apply m.no_three_five_of_mixed_four A one hd size ea ec
  have d:=m.obstruction.data
  have pos : Positive [a,c]:=by
    intro j mem;rcases (show j=a ∨ j=c by simpa using mem) with rfl|rfl
    · exact d.head
    · exact d.terminal
  apply odd_cutoff_transfer A one hd size (Q:=[4,4]) (P:=[3,5]) rfl (by decide) (by simp [Positive])
    pos ea ec polynomial_C polynomial_D (nonzero_D one hd) (odd_D one hd A size) _ _ d.mixed
  · intro n
    have eq:=inclusive_frobenius A one hd prime_two (f:=1) (by simpa using size) [2,2] n 1
    change Thakur.Weak.inclusive A n [4,4]=_ at eq
    rw [eq];simpa only [powK,mul_one] using square_supported_even A one hd size (Thakur.Weak.inclusive A n [2,2])
  · intro n
    change supported 2 0 (scalarC*degreeSum (increment A 3 5) (n+1)+scalarD*degreeSum (increment A 4 4) (n+1))
    rw [←ThakurGauss.ds_times,←ThakurGauss.ds_times,←ThakurGauss.ds_add]
    exact even_degree_sum _ (even_increment one hd A size data) _

end MZV.ThakurVisibility.BinaryShape.ThreeFive
