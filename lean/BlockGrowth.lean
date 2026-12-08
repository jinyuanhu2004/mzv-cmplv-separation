import BlockPlan
import CarlitzOneLetter

/-! Exact orders of the actual finite-field power sums at the letters
s = p^j(1+u q^h), 0 ≤ u < q. This includes impure letters in every
proper extension. The argument uses the weaker base-q carry constraints,
then verifies that their unique cheapest allocation has no base-p carry. -/
namespace MZV.BlockGrowth
open Thakur GeneralGrowth FieldMoments Packets Joint Carlitz CarlitzSubspace

theorem least_plan {p f u : Nat} (hp : 1<p) (hf : 0<f) (hu : u<p^f) (h d : Nat) :
    Least p (p^f) (1+(p^f)^h*u) d (plan (p^f) u h d) := by
  have hq : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  refine ⟨plan_len ..,plan_good hp hf hu h d,?_,?_⟩
  · intro ys len hg
    rw [←len]
    exact (plan_optimal hq hu h ys (relaxed hp hf (by omega) ys hg)).1
  · intro ys len hg tie
    subst d
    exact (plan_optimal hq hu h ys (relaxed hp hf (by omega) ys hg)).2 tie

def blockOrder (q u h j p d : Nat) : Nat :=
  (d*(1+q^h*u)+offsetCost 0 (plan q u h d))*p^j

theorem power_sum_order {K : Type v} [CutoffRing K] (A : Alphabet K)
    (hOne : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) {u : Nat} (hu : u<p^f) (h j d : Nat) :
    HasXOrder (powerSum A d ((1+(p^f)^h*u)*p^j)) (blockOrder (p^f) u h j p d) := by
  have hq : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp.1 hf
  have H : Least p A.elems.length (1+(p^f)^h*u) d (plan (p^f) u h d) := size ▸ least_plan hp.1 hf hu h d
  have base := order_from_least A hp.1 (size ▸ hq)
    (characteristic_of_prime_power A hOne hd hp size) hOne hd (by omega) H
  rw [powerSum_scale_prime_power A hOne hd hp size,←series_pow]
  exact pow_order hOne hd base (p^j)

private theorem order_eq {K : Type v} [CutoffRing K] {z : Series K} {i j : Nat}
    (hi : HasXOrder z i) (hj : HasXOrder z j) : i=j := by
  by_cases lt : i<j
  · exact False.elim (hi.2 (hj.1 _ lt))
  by_cases gt : j<i
  · exact False.elim (hj.2 (hi.1 _ gt))
  omega

theorem strict_growth {K : Type v} [CutoffRing K] (A : Alphabet K)
    (hOne : (1:K)≠0) (hd : DomainLaw K) {p f : Nat} (hp : PrimeBase p)
    (hf : 0<f) (size : A.elems.length=p^f) {u : Nat} (hu : u<p^f) (h j : Nat)
    {d e : Nat} (lt : d<e) :
    degreeOrder A hOne hd ((1+(p^f)^h*u)*p^j) d < degreeOrder A hOne hd ((1+(p^f)^h*u)*p^j) e := by
  have pj : 0<p^j := Nat.pow_pos (by have := hp.1; omega)
  have hs : 0<(1+(p^f)^h*u)*p^j := Nat.mul_pos (by omega) pj
  have identify (i : Nat) := order_eq (degreeOrder_spec A hOne hd hs i) (power_sum_order A hOne hd hp hf size hu h j i)
  rw [identify,identify,blockOrder,blockOrder]
  apply Nat.mul_lt_mul_of_pos_right _ pj
  have monotone (a b : Nat) (le : a≤b) :
      offsetCost 0 (plan (p^f) u h a) ≤ offsetCost 0 (plan (p^f) u h b) := by
    induction b with
    | zero => exact (show a=0 by omega) ▸ Nat.le_refl _
    | succ b ih =>
      by_cases eq : a=b+1
      · exact eq ▸ Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (by rw [plan,PrimeGrowth.cost_cons];exact Nat.le_add_left ..)
  have dt := Nat.mul_lt_mul_of_pos_right lt (show 0<1+(p^f)^h*u by omega)
  exact Nat.add_lt_add_of_lt_of_le dt (monotone d e (by omega))

end MZV.BlockGrowth
