import BinaryField
import OrderCancel

namespace MZV.Thakur.Binary

open CutoffRing

private abbrev S := Series (Fin 2)
private abbrev G : S := ⟨inverseCoeff [1]⟩

private theorem domain : ∀ x y : Fin 2, x ≠ 0 → y ≠ 0 → x*y ≠ 0 := by decide

private theorem twice (x : S) : x+x=0 :=
  Series.ext (funext (fun n => (show ∀ a : Fin 2, a+a=0 by decide) (x.coeff n)))

private theorem one_mul' (x : S) : 1*x=x := (mul_comm _ _).trans (mul_one _)

private theorem power_add (f : S) (a b : Nat) :
    seriesPow f (a+b) = seriesPow f a * seriesPow f b := by
  induction a with
  | zero => simpa [Nat.zero_add,seriesPow] using (one_mul' (seriesPow f b)).symm
  | succ a ih => rw [Nat.succ_add, seriesPow, ih, show seriesPow f (a+1) = f * seriesPow f a from rfl, mul_assoc]

private theorem G_const : G.coeff 0=1 := inverseCoeff.eq_1 _

private theorem pow_const (a : Nat) : (seriesPow G a).coeff 0 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [seriesPow, mul_constant, G_const, ih, mul_one]

private theorem G_first : HasXOrder (G+1) 1 := by
  constructor
  · intro n hn
    have : n=0 := by omega
    subst n
    change G.coeff 0 + 1 = 0
    rw [G_const]
    decide
  · change inverseCoeff ([1] : List (Fin 2)) 1 + 0 ≠ 0
    rw [inverseCoeff]
    change -((1 : Fin 2)* inverseCoeff [1] 0+0)+0 ≠ 0
    rw [inverseCoeff]
    decide

private theorem bin_sqr (x : S) : (x+1)*(x+1) = x*x+1 := by
  rw [add_mul, mul_add, one_mul', mul_one, add_assoc, ← add_assoc x x 1, twice, zero_add]

/-- An odd power minus one has the same first order as G−1. -/
private theorem odd_first (m : Nat) : HasXOrder (seriesPow G (2*m+1)+1) 1 := by
  have hOne (x : S) (hx : x.coeff 0 = 1) : HasXOrder x 0 :=
    ⟨fun n hn => by omega, fun h => (by decide : (1:Fin 2) ≠ 0) (hx.symm.trans h)⟩
  induction m with
  | zero => simpa [seriesPow,mul_one] using G_first
  | succ m ih =>
    let P := seriesPow G (2*m+1)
    have h2 : HasXOrder ((G+1)*(G+1)) (1+1) := hasXOrder_mul domain G_first G_first
    have hu := hasXOrder_mul domain (hOne P (pow_const _)) h2
    have hId : seriesPow G (2*(m+1)+1)+1 = (P+1) + P*((G+1)*(G+1)) := by
      rw [bin_sqr,mul_add,mul_one]
      have ex : ∀ x y : S, (x+1)+(y+x)=y+1 := by
        intro x y
        letI : Std.Associative (fun a b : S => a+b) := ⟨add_assoc⟩
        letI : Std.Commutative (fun a b : S => a+b) := ⟨add_comm⟩
        calc
          (x+1)+(y+x) = (x+x)+(y+1) := by ac_rfl
          _ = y+1 := by rw [twice,zero_add]
      rw [ex, show 2*(m+1)+1=(2*m+1)+2 by omega, power_add]
      simp only [seriesPow,mul_one]
      rfl
    rw [hId]
    exact hasXOrder_add_of_zero_through ih (fun n hn => hu.1 n (by omega))

theorem degreeOneUnit_order (j m : Nat) :
    HasXOrder (seriesPow G (2^j*(2*m+1))+1) (2^j) := by
  induction j with
  | zero => simpa using odd_first m
  | succ j ih =>
    let a := 2^j*(2*m+1)
    have hz : 2^(j+1)*(2*m+1) = a+a := by simp [a,Nat.pow_succ,Nat.mul_comm _ 2,Nat.succ_mul,Nat.add_mul]
    rw [hz,power_add,← bin_sqr]
    simpa only [Nat.pow_succ,Nat.mul_two] using hasXOrder_mul domain ih ih

end MZV.Thakur.Binary
