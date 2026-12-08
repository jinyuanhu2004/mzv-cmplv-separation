import ThakurBinaryThreeFiveReduction
namespace MZV.ThakurVisibility.BinaryShape
open Joint Thakur Carlitz CutoffRing FieldMoments CarlitzInterpolationAmbient ValueAlgebra
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩
include size
private theorem square_plus (x y:R) : (x+y)*(x+y)=x*x+y*y:=by
  simp only [mul_add,add_mul]
  calc
    _ = (x*x+y*y)+(x*y+x*y) := by ac_rfl
    _ = _ := by rw [BinaryPlace.char_two one hd A size,add_zero]

/-- The nonsquare component of the binary degree polynomial for [3,5]
is a constant multiple of the degree polynomial for [4,4]. -/
theorem three_five_polynomial_square (t Y : R) :
    let E:=t*t+t
    let H:=E+1
    let V:=H*H
    let D:=(t*t)*V
    let B:=D+t*(E*E)
    let Z:=Y*Y
    ∃r : R,(t*t+Z)*(B+Z)*(t+Z)+(t*V)*((t*t+Z)*(t*t+Z))=r*r := by
  dsimp only
  let E:=t*t+t
  let H:=E+1
  let V:=H*H
  let D:=(t*t)*V
  let B:=D+t*(E*E)
  let Z:=Y*Y
  have vs : V=E*E+1:=by dsimp only [V,H];rw [square_plus one hd A size,mul_one]
  have const : t*B+(t*V)*(t*t)=(t*E)*(t*E):=by
    dsimp only [B,D];rw [mul_add]
    calc
      _ = (t*E)*(t*E)+(t*(t*t*V)+t*(t*t*V)) := by ac_rfl
      _ = _ := by rw [BinaryPlace.char_two one hd A size,add_zero]
  have lin : B+t+t*V=D:=by
    change D+t*(E*E)+t+t*V=D
    rw [vs,mul_add t (E*E) 1,mul_one]
    calc
      _ = D+((t*(E*E)+t*(E*E))+(t+t)) := by ac_rfl
      _ = _ := by simp only [BinaryPlace.char_two one hd A size,add_zero]
  have inner : (B+Z)*(t+Z)+(t*V)*(t*t+Z)=(t*E+(t*H)*Y+Z)*(t*E+(t*H)*Y+Z):=by
    rw [square_plus one hd A size,square_plus one hd A size]
    calc
      _ = (t*B+(t*V)*(t*t))+(B+t+t*V)*Z+Z*Z := by simp only [mul_add,add_mul];ac_rfl
      _ = _ := by rw [const,lin];dsimp only [D,V,Z];ac_rfl
  refine ⟨(t+Y)*(t*E+(t*H)*Y+Z),?_⟩
  change (t*t+Z)*(B+Z)*(t+Z)+(t*V)*((t*t+Z)*(t*t+Z))=_
  calc
    _ = (t*t+Z)*((B+Z)*(t+Z)+(t*V)*(t*t+Z)) := by rw [mul_add (t*t+Z) ((B+Z)*(t+Z)) ((t*V)*(t*t+Z))];ac_rfl
    _ = _ := by rw [inner,show t*t+Z=(t+Y)*(t+Y) from (square_plus one hd A size t Y).symm];ac_rfl

end MZV.ThakurVisibility.BinaryShape
