import CarlitzCanonicalMixedGauge

/-! The bounded polynomial subring and finite evaluation at an arbitrary point. -/
namespace MZV.CarlitzCanonical.Polynomial
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
open MZV.Carlitz.Analytic (Bounded bounded_add bounded_mul bounded_X)

variable {R : Type u} [CutoffRing R]

private theorem value_lift (y a : R) (d : Nat) : valueAt y (Lift a) d=a := by
  induction d with
  | zero => change 0+a*1=a;rw [mul_one,zero_add]
  | succ d ih => change valueAt y (Lift a) d+(0*powK y (d+1))=a;rw [ih,zero_mul,add_zero]

private theorem value_smul (y a : R) (G : Series R) (d : Nat) :
    valueAt y (Lift a*G) d=a*valueAt y G d := by
  unfold valueAt;rw [←degree_scale];apply same_sum;intro i _
  rw [lift_coeff,mul_assoc]

private theorem value_x (y : R) (G : Series R) (d : Nat) :
    valueAt y (X 1*G) (d+1)=y*valueAt y G d := by
  letI : Std.Associative (fun a b : R => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : R => a*b) := ⟨mul_comm⟩
  induction d with
  | zero =>
    change (0+(X 1*G).coeff 0*1)+(X 1*G).coeff 1*powK y 1=y*(0+G.coeff 0*1)
    rw [monomial_mul_coeff,if_neg (by decide),monomial_mul_coeff,if_pos (Nat.le_refl _),Nat.sub_self,
      powK,powK,mul_one,one_mul];simp only [zero_add,mul_one];ac_rfl
  | succ d ih =>
    change valueAt y (X 1*G) (d+1)+(X 1*G).coeff (d+1+1)*powK y (d+1+1)=y*(valueAt y G d+_)
    rw [ih,mul_add,monomial_mul_coeff,if_pos (by omega : 1≤d+1+1),Nat.add_sub_cancel,one_mul]
    change _+(_*(y*powK y (d+1)))=_+(y*(G.coeff (d+1)*powK y (d+1)));ac_rfl

private def tail (F : Series R) : Series R := ⟨fun i => F.coeff (i+1)⟩

private theorem unroll (F : Series R) : F=Lift (F.coeff 0)+X 1*tail F := by
  apply Series.ext;funext n
  change F.coeff n=(Lift (F.coeff 0)).coeff n+(X 1*tail F).coeff n
  rw [monomial_mul_coeff]
  cases n with
  | zero => rw [if_neg (by decide),add_zero];rfl
  | succ n => rw [if_pos (by omega),Nat.add_sub_cancel,one_mul];change _=0+_;rw [zero_add];rfl

theorem value_mul (y : R) (F G : Series R) {m n : Nat} (bf : Bounded F m) (bg : Bounded G n) :
    valueAt y (F*G) (m+n)=valueAt y F m*valueAt y G n := by
  induction m generalizing F with
  | zero =>
    have eq : F=Lift (F.coeff 0) := by
      apply Series.ext;funext i;cases i with
      | zero => rfl
      | succ i => exact bf _ (by omega)
    rw [eq,Nat.zero_add,value_smul,value_lift]
  | succ m ih =>
    have tb : Bounded (tail F) m := fun i hi => bf (i+1) (by omega)
    have split : F*G=Lift (F.coeff 0)*G+X 1*(tail F*G) := by rw [←mul_assoc,←add_mul,←unroll]
    have ev : valueAt y F (m+1)=F.coeff 0+y*valueAt y (tail F) m :=
      (congrArg (fun f => valueAt y f (m+1)) (unroll F)).trans (by rw [value_add,value_lift,value_x])
    rw [split,value_add,value_smul,show m+1+n=m+n+1 by omega,value_x,ih _ tb,ev,add_mul,
      value_extend y G bg (by omega : n≤m+n+1),mul_assoc]

abbrev Poly (R : Type u) [CutoffRing R] := {F : Series R // ∃ m,Bounded F m}

private theorem sum_closed (F G : Poly R) : ∃ m,Bounded (F.val+G.val) m := by
  obtain ⟨a,ba⟩ := F.property;obtain ⟨b,bb⟩ := G.property
  exact ⟨a+b,bounded_add (fun i hi => ba i (by omega)) (fun i hi => bb i (by omega))⟩

private theorem minus_closed (F : Poly R) : ∃ m,Bounded (-F.val) m := by
  obtain ⟨m,bm⟩ := F.property;exact ⟨m,fun i hi => by change -(F.val.coeff i)=0;rw [bm i hi,neg_zero]⟩

instance polyRing : CutoffRing (Poly R) where
  zero := ⟨0,0,fun _ _ => rfl⟩
  ofNat := ⟨1,0,bounded_X 0⟩
  add f g := ⟨_,sum_closed f g⟩
  neg f := ⟨_,minus_closed f⟩
  sub f g := ⟨f.val+ -g.val,sum_closed f ⟨_,minus_closed g⟩⟩
  mul f g := ⟨f.val*g.val,by
    obtain ⟨m,hm⟩ := f.property;obtain ⟨n,hn⟩ := g.property;exact ⟨m+n,bounded_mul hm hn⟩⟩
  add_zero _ := Subtype.ext (add_zero _)
  zero_add _ := Subtype.ext (zero_add _)
  add_assoc _ _ _ := Subtype.ext (add_assoc ..)
  add_comm _ _ := Subtype.ext (add_comm ..)
  add_neg _ := Subtype.ext (add_neg _)
  sub_eq_add_neg _ _ := rfl
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)
  mul_assoc _ _ _ := Subtype.ext (mul_assoc ..)
  mul_comm _ _ := Subtype.ext (mul_comm ..)
  add_mul _ _ _ := Subtype.ext (add_mul ..)
  mul_add _ _ _ := Subtype.ext (mul_add ..)
  mul_one _ := Subtype.ext (mul_one _)

def incl : ScalarMap (Poly R) (Series R) where
  cast f := f.val
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul _ _ := rfl

def consts : ScalarMap R (Poly R) where
  cast c := ⟨Lift c,0,fun _ h => if_neg (by omega)⟩
  zero := Subtype.ext constants.zero
  one := rfl
  add _ _ := Subtype.ext (constants.add ..)
  mul _ _ := Subtype.ext (constants.mul ..)

def Z : Poly R := ⟨X 1,1,bounded_X _⟩

noncomputable def chosenValue (y : R) (P : Poly R) := valueAt y P.val P.property.choose

theorem value_eq (y : R) (P : Poly R) {m : Nat} (bd : Bounded P.val m) :
    chosenValue y P=valueAt y P.val m := by
  let d := P.property.choose
  have b := P.property.choose_spec
  by_cases le : m≤d
  · exact value_extend y P.val bd le
  · exact (value_extend y P.val b (by omega : d≤m)).symm

noncomputable def evaluate (y : R) : ScalarMap (Poly R) R where
  cast := chosenValue y
  zero := by rw [value_eq y 0 (m:=0) (fun _ _ => rfl)];change 0+0*1=0;rw [zero_mul,add_zero]
  one := by rw [value_eq y 1 (m:=0) (bounded_X 0)];change 0+1*1=1;rw [mul_one,zero_add]
  add F G := by
    obtain ⟨a,ba⟩ := F.property;obtain ⟨b,bb⟩ := G.property
    rw [value_eq y F (m:=a+b) (fun i hi => ba i (by omega)),value_eq y G (m:=a+b) (fun i hi => bb i (by omega)),
      value_eq y (F+G) (m:=a+b) (bounded_add (fun i hi => ba i (by omega)) (fun i hi => bb i (by omega)))]
    exact value_add .. 
  mul F G := by
    obtain ⟨m,bm⟩ := F.property;obtain ⟨n,bn⟩ := G.property
    rw [value_eq y F bm,value_eq y G bn,value_eq y (F*G) (bounded_mul bm bn)]
    exact value_mul y F.val G.val bm bn 

theorem eval_const (y c : R) : (evaluate y).cast (consts.cast c)=c := value_lift y c _ 

theorem eval_Z (y : R) : (evaluate y).cast Z=y := by
  change chosenValue y Z=y
  rw [value_eq y Z (bounded_X 1)]
  change (0+0*1)+1*(y*1)=y
  rw [zero_mul,add_zero,zero_add,one_mul,mul_one]

end MZV.CarlitzCanonical.Polynomial
