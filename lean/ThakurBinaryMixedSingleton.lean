import ThakurBinaryMixedFinite
import ThakurBinaryFiniteBalance

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local notation "I" => incl one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

/-- The increment of a normalized degree sum has exactly the valuation of
the shifted preceding degree. -/
theorem normalized_increment (A : Alphabet K) (size : A.elems.length=2) (a j : Nat) :
    normalizedDegree one dom A a (j+1)+normalizedDegree one dom A a j=
      degree one dom A a (j+1)+xp a*degree one dom A a j := by
  unfold normalizedDegree
  let F:=finite one dom A a;let S:=degree one dom A a
  change (F (j+2)+xp a*F (j+1))+(F (j+1)+xp a*F j)=S (j+1)+xp a*S j
  have e (i : Nat) : F (i+1)=F i+S i:=finite_succ one dom A a i
  have inc (i : Nat) : F (i+1)+F i=S i:=by rw [e,add_comm (F i),add_assoc,char_two one dom A size,add_zero]
  calc _=(F (j+2)+F (j+1))+xp a*(F (j+1)+F j) := by rw [mul_add];ac_rfl
       _=_ := by rw [inc,inc]

theorem normalized_increment_order (A : Alphabet K) (size : A.elems.length=2) (a j : Nat) (ap : 0<a) :
    FractionOrder dom (normalizedDegree one dom A a (j+1)+normalizedDegree one dom A a j)
      ((a+degreeOrder A one dom a j:Nat):Int) := by
  rw [normalized_increment one dom A size,add_comm,Int.natCast_add]
  apply exact_add one dom (fracOrder_mul one dom (xp_order one dom a) (embed_order one dom (degreeOrder_spec A one dom ap j)))
  exact Or.inr ⟨_,embed_order one dom (degreeOrder_spec A one dom ap (j+1)),by have :=order_gap one dom A size a j ap;omega⟩

theorem normalized_unit (A : Alphabet K) (a j : Nat) (ap : 0<a) :
    FractionOrder dom (normalizedDegree one dom A a j) 0 := by
  apply exact_add one dom (unit_finite one dom A a _ ap (by omega))
  cases j with
  | zero=>left;rw [show finite one dom A a 0=0 from (incl one dom).zero,mul_zero]
  | succ j=>exact Or.inr ⟨_,fracOrder_mul one dom (xp_order one dom a) (unit_finite one dom A a _ ap (by omega)),by omega⟩

noncomputable def headPart (A : Alphabet K) (s b c j : Nat) : R :=
  (normalizedDegree one dom A b (j+1)+normalizedDegree one dom A b j)*finite one dom A c j*finite one dom A s (j+1)
noncomputable def tailPart (A : Alphabet K) (s b c j : Nat) : R :=
  normalizedDegree one dom A b (j+1)*degree one dom A c j*finite one dom A s (j+1)
noncomputable def prefixPart (A : Alphabet K) (s b c j : Nat) : R :=
  normalizedDegree one dom A b (j+1)*finite one dom A c (j+1)*degree one dom A s (j+1)

/-- The exact three finite-place terms in the discrete product rule for a
singleton prefix. All occur in the original coefficient field. -/
theorem singleton_split (A : Alphabet K) (size : A.elems.length=2) (s b c j : Nat) (sp : 0<s) :
    firstDiff one dom (window one dom A [s] b c) (j+1)=
      headPart one dom A s b c j+tailPart one dom A s b c j+prefixPart one dom A s b c j := by
  let T:=normalizedDegree one dom A b;let F:=finite one dom A c;let H:=finite one dom A s
  simp only [firstDiff,window,headPart,tailPart,prefixPart,singleton_prefix one dom A size sp]
  have inc (a j : Nat) : degree one dom A a j=finite one dom A a (j+1)+finite one dom A a j:=by
    rw [finite_succ,add_comm (finite one dom A a j),add_assoc,char_two one dom A size,add_zero]
  rw [inc c j,inc s (j+1)]
  change T (j+1)*F (j+1)*H (j+2)+T j*F j*H (j+1)=
    (T (j+1)+T j)*F j*H (j+1)+T (j+1)*(F (j+1)+F j)*H (j+1)+T (j+1)*F (j+1)*(H (j+2)+H (j+1))
  let x:=T (j+1)*F j*H (j+1);let y:=T (j+1)*F (j+1)*H (j+1)
  have z:(x+x)+(y+y)=0:=by rw [char_two one dom A size,char_two one dom A size,add_zero]
  calc _=_+((x+x)+(y+y)) := (show _+((x+x)+(y+y))=_ by rw [z,add_zero]).symm
       _=_ := by dsimp only [x,y];simp only [mul_add,add_mul];ac_rfl

theorem headPart_order (A : Alphabet K) (size : A.elems.length=2) (s b c j : Nat)
    (sp : 0<s) (bp : 0<b) (cp : 0<c) (jp : 0<j) :
    FractionOrder dom (headPart one dom A s b c j) ((b+degreeOrder A one dom b j:Nat):Int) := by
  have v:=fracOrder_mul one dom (fracOrder_mul one dom (normalized_increment_order one dom A size b j bp)
    (unit_finite one dom A c j cp jp)) (unit_finite one dom A s (j+1) sp (by omega))
  simpa only [Int.add_zero] using v

theorem tailPart_order (A : Alphabet K) (s b c j : Nat) (sp : 0<s) (bp : 0<b) (cp : 0<c) :
    FractionOrder dom (tailPart one dom A s b c j) (degreeOrder A one dom c j:Int) := by
  have v:=fracOrder_mul one dom (fracOrder_mul one dom (normalized_unit one dom A b (j+1) bp)
    (embed_order one dom (degreeOrder_spec A one dom cp j))) (unit_finite one dom A s (j+1) sp (by omega))
  simpa only [Int.add_zero,Int.zero_add] using v

theorem prefixPart_order (A : Alphabet K) (s b c j : Nat) (sp : 0<s) (bp : 0<b) (cp : 0<c) :
    FractionOrder dom (prefixPart one dom A s b c j) (degreeOrder A one dom s (j+1):Int) := by
  have v:=fracOrder_mul one dom (fracOrder_mul one dom (normalized_unit one dom A b (j+1) bp)
    (unit_finite one dom A c (j+1) cp (by omega))) (embed_order one dom (degreeOrder_spec A one dom sp (j+1)))
  simpa only [Int.zero_add] using v

end MZV.ThakurVisibility.BinaryPlace
