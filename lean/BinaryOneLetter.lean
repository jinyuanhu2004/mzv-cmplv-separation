import SubspacePolynomial
import BinaryGrowthExpansion
import CarlitzTerminal

namespace MZV.BinarySubspace

open Thakur CutoffRing Carlitz
open MZV.Thakur.Binary (alphabet)
open MZV.BinaryGrowth (sumOver sum_append sum_map sum_congr mul_sum)

local instance : Std.Associative (fun a b : S => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : S => a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : S => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : S => a*b) := ⟨mul_comm⟩

abbrev B := Fin 2
private abbrev tuples := monics alphabet
private def bit (a : B) : S := if a=0 then 0 else 1
def poly (t : S) : List B → S
  | [] => 0
  | a::as => bit a+t*poly t as

private theorem poly_snoc (t : S) (a : List B) (z : B) :
    poly t (a++[z])=poly t a+seriesPow t a.length*bit z := by
  induction a with
  | nil => simp [poly,seriesPow,mul_zero,add_zero,zero_add,one_mul]
  | cons i a ih =>
    simp only [List.cons_append,poly,ih,List.length_cons,seriesPow,mul_add,add_assoc,mul_assoc]

private theorem split_front (d : Nat) (f : List B → S) :
    sumOver (tuples (d+1)) f = sumOver (tuples d) (fun l => f (0::l))+
      sumOver (tuples d) (fun l => f (1::l)) := by
  change sumOver ((tuples d).map (List.cons 0)++((tuples d).map (List.cons 1)++[])) f=_
  rw [List.append_nil,sum_append,sum_map,sum_map]

private theorem split_end (d : Nat) (f : List B → S) :
    sumOver (tuples (d+1)) f = sumOver (tuples d) (fun l => f (l++[0]))+
      sumOver (tuples d) (fun l => f (l++[1])) := by
  induction d generalizing f with
  | zero => rw [split_front]; rfl
  | succ d ih =>
    rw [split_front,ih (fun l => f (0::l)),ih (fun l => f (1::l)),
        split_front d (fun l => f (l++[0])),split_front d (fun l => f (l++[1]))]
    exact (show ∀ x y z v : S, (x+y)+(z+v)=(x+z)+(y+v) by intros; ac_rfl) _ _ _ _

/-- Logarithmic derivative in cleared form, evaluated directly on the
project's enumeration of all coefficient tuples. -/
theorem partial_fractions (t : S) (d : Nat) (b c : S) (f : List B → S)
    (hinv : ∀ l∈tuples d, (b+c*poly t l)*f l=1) :
    P t d b c * sumOver (tuples d) f=deriv t c d := by
  induction d generalizing b f with
  | zero =>
    have hh := hinv [] (by simp [tuples,monics])
    simpa only [tuples,monics,sumOver,List.foldr_cons,List.foldr_nil,add_zero,
      poly,mul_zero,P,deriv] using hh
  | succ d ih =>
    have perm (i : B) {l : List B} (hl : l∈tuples d) : l++[i]∈tuples (d+1) :=
      (mem_monics ..).mpr (by simp [(mem_monics ..).mp hl])
    have h0 := ih b (fun l => f (l++[0])) (by
      intro l hl
      simpa only [poly_snoc,bit,if_pos rfl,if_true,mul_zero,add_zero] using hinv _ (perm 0 hl))
    have h1 := ih (b+c*seriesPow t d) (fun l => f (l++[1])) (by
      intro l hl
      have hh := hinv _ (perm 1 hl)
      rw [poly_snoc,(mem_monics ..).mp hl,bit,if_neg (by decide : (1:B)≠0),mul_one,mul_add] at hh
      have he : b+(c*poly t l+c*seriesPow t d)=(b+c*seriesPow t d)+c*poly t l := by ac_rfl
      rw [he] at hh
      exact hh)
    let A := P t d b c
    let C := P t d (b+c*seriesPow t d) c
    let U := sumOver (tuples d) (fun l => f (l++[0]))
    let V := sumOver (tuples d) (fun l => f (l++[1]))
    have hv : C+A=frob c d*D t d := by
      dsimp only [C,A]
      rw [P_add,P_scale]
      change (_+_)+_=_
      rw [add_comm (P t d b c),add_assoc,twice,add_zero]
      rfl
    rw [factor_split,split_end,mul_add]
    change (A*C)*U+(A*C)*V=_
    have swap : (A*C)*U+(A*C)*V=C*(A*U)+A*(C*V) := by
      rw [mul_assoc A C V,mul_comm A C,mul_assoc]
    rw [swap,show A*U=_ from h0,show C*V=_ from h1,←add_mul,hv]
    rfl

private def inv (l : List B) : S := ⟨inverseCoeff l⟩
private def U (d : Nat) : S := sumOver (tuples d) inv

private theorem lookup (l : List B) (n : Nat) : (poly (X 1) l).coeff n=l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    change (bit a).coeff n+(X 1*poly (X 1) l).coeff n=_
    rw [monomial_mul_coeff]
    have ab : a=0 ∨ a=1 := (by decide : ∀ a : B, a=0 ∨ a=1) a
    cases n with
    | zero => rcases ab with rfl|rfl <;> rfl
    | succ n =>
      have hb : (bit a).coeff (n+1)=0 := by
        rcases ab with rfl|rfl <;> simp [bit] <;> rfl
      simp only [hb,if_pos (by omega : 1≤n+1),Nat.add_sub_cancel,
        (by decide : ∀ c : B, 1*c=c),zero_add,List.getElem?_cons_succ,ih]

private theorem den_at (l : List B) : 1+X 1*poly (X 1) l=denominator l := by
  apply Series.ext
  funext n
  change (1:S).coeff n+(X 1*poly (X 1) l).coeff n=_
  rw [monomial_mul_coeff]
  cases n with
  | zero => rfl
  | succ n =>
    change (0:B)+(if 1≤n+1 then 1*(poly (X 1) l).coeff (n+1-1) else 0)=l[n]?.getD 0
    rw [if_pos (by omega),Nat.add_sub_cancel,(by decide : ∀ c : B, 1*c=c),zero_add,lookup]

theorem cleared_U (d : Nat) : den d*U d=deriv (X 1) (X 1) d :=
  partial_fractions _ _ _ _ _ (fun l _ => by rw [den_at]; exact denominator_mul_inverse l)

private theorem node_has_unit (d : Nat) :
    node (d+1)*(inv (nodeDenominator (2^(d+1))))=1 := by
  have hq : 2≤2^(d+1) := by
    have ht := Nat.pow_pos (by decide : 0<2) (n:=d)
    rw [Nat.pow_succ]; omega
  change (1+monomial (2^(d+1)-1) (-1:B))*_=_
  rw [←nodeDenominator_eq hq]
  exact denominator_mul_inverse _

private theorem den_has_unit (d : Nat) : ∃ a : S, den d*a=1 := by
  induction d with
  | zero => exact ⟨1,mul_one _⟩
  | succ d ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨inv (nodeDenominator (2^(d+1)))*sq v,?_⟩
    rw [den_step]
    calc
      _ = (node (d+1)*inv (nodeDenominator (2^(d+1))))*sq (den d*v) := by
        rw [sq_mul]; ac_rfl
      _ = _ := by rw [node_has_unit,h,sq,mul_one,mul_one]

private theorem cancel_den_sq (d : Nat) {f g : S} (h : sq (den d)*f=sq (den d)*g) : f=g := by
  obtain ⟨v,hv⟩ := den_has_unit d
  have e := congrArg (fun z : S => sq v*z) h
  change sq v*(sq (den d)*f)=sq v*(sq (den d)*g) at e
  have unit : sq v*sq (den d)=1 := by rw [←sq_mul,mul_comm v,hv,sq,mul_one]
  rw [←mul_assoc,←mul_assoc,unit,one_mul,one_mul] at e
  exact e

theorem U_step (d : Nat) : node (d+1)*U (d+1)=X (2^(d+1)-1)*U d := by
  apply cancel_den_sq d
  have hh := cleared_U (d+1)
  rw [den_step,deriv, ←cleared_U d, Xfrob,Nat.mul_one,norm_den] at hh
  have nz := Nat.pow_pos (by decide : 0<2) (n:=d)
  have eqn : 2^(d+1)-1=2^d+(2^d-1) := by rw [Nat.pow_succ]; omega
  rw [eqn,←Xadd (2^d) (2^d-1)]
  calc
    _ = (node (d+1)*sq (den d))*U (d+1) := by ac_rfl
    _ = _ := hh
    _ = _ := by unfold sq; ac_rfl

private theorem term_inv (l : List B) : reciprocalPower l 1=X l.length*inv l := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change (if l.length*1≤n then (seriesPow (inv l) 1).coeff (n-l.length*1) else 0)=_
  simp only [Nat.mul_one,seriesPow,mul_one,(by decide : ∀ c : B, 1*c=c)]

private theorem as_sum (ls : List (List B)) (f : List B → S) : seriesSum (ls.map f)=sumOver ls f := by
  induction ls with
  | nil => rfl
  | cons a ls ih => exact congrArg (fun y : S => f a+y) ih

theorem sum_one (d : Nat) : powerSum alphabet d 1=X d*U d := by
  unfold powerSum U
  rw [as_sum,mul_sum]
  exact sum_congr _ _ _ (fun l hl => by rw [term_inv,(mem_monics ..).mp hl])

/-- The actual binary degree-d sum over monic polynomials equals the d-th
reciprocal Carlitz denominator. Both sides are the project's formal series. -/
theorem powerSum_one (d : Nat) : powerSum alphabet d 1=degreeFactor (K:=B) 2 d 1 := by
  change _=invEll 2 d*1
  rw [mul_one,sum_one]
  induction d with
  | zero =>
    change (1:S)*(inv []+0)=1
    rw [one_mul,add_zero]
    have hi := denominator_mul_inverse ([] : List B)
    have hd : denominator ([] : List B)=(1:S) := by apply Series.ext; funext n; cases n <;> rfl
    rw [hd,one_mul] at hi
    exact hi
  | succ d ih =>
    let Q := 2^(d+1)
    let T := inv (nodeDenominator Q)
    have hunit : node (d+1)*T=1 := node_has_unit d
    have hu : U (d+1)=T*(X (Q-1)*U d) := by
      rw [←U_step,←mul_assoc,mul_comm T,hunit,one_mul]
    rw [invEll,nodeInverse_factored,←ih,hu]
    change X (d+1)*(T*(X (Q-1)*U d))=(X Q*T)*(X d*U d)
    have hQ : 0<Q := Nat.pow_pos (by decide)
    calc
      _ = (X (d+1)*X (Q-1))*(T*U d) := by ac_rfl
      _ = (X Q*X d)*(T*U d) := by rw [Xadd,Xadd,show d+1+(Q-1)=Q+d by omega]
      _ = _ := by ac_rfl

/-- Frobenius transfers the interpolation identity to every pure letter. -/
theorem powerSum_pow_two (d j : Nat) :
    powerSum alphabet d (2^j)=degreeFactor (K:=B) 2 d (2^j) := by
  induction j with
  | zero => exact powerSum_one _
  | succ j ih =>
    rw [Nat.pow_succ',Carlitz.Binary.powerSum_double,Carlitz.Binary.degreeFactor_double,ih]

def PureWord (w : List Nat) : Prop := ∀ a∈w, ∃ j, a=2^j

theorem pure_word_values (w : List Nat) (h : PureWord w) : zeta alphabet w=li 2 w := by
  apply zeta_eq_li_of_degreeFactors
  intro a ha d
  obtain ⟨j,rfl⟩ := h a ha
  exact powerSum_pow_two d j

/-- Concrete Thakur separation in arbitrary depth for pure-letter words
sharing their entire prefix. -/
theorem pure_snoc_separation (u : List Nat) (hu : PureWord u) (i j : Nat) (c : B)
    (rel : zeta alphabet (u++[2^i])=scale c (zeta alphabet (u++[2^j]))) :
    2^i=2^j ∧ c=1 := by
  have snoc (d : Nat) : PureWord (u++[2^d]) := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hu a h
    · exact ⟨d,List.mem_singleton.mp h⟩
  rw [pure_word_values _ (snoc i),pure_word_values _ (snoc j)] at rel
  apply Carlitz.snoc_separation (by decide : 0<2) (by decide) (by decide) u _ _ _ rel
  · intro t ht
    obtain ⟨k,rfl⟩ := hu t ht
    exact Nat.pow_pos (by decide)
  · exact Nat.pow_pos (by decide)
  · exact Nat.pow_pos (by decide)

end MZV.BinarySubspace

