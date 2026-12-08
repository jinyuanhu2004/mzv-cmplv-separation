import BinaryGrowthExpansion
import OrderCancel

namespace MZV.BinaryGrowth

open Thakur CutoffRing Carlitz

theorem sum_only {α R : Type} [CutoffRing R] {xs : List α}
    (nd : xs.Nodup) {j : α} (hj : j∈xs) (f : α → R) (h : ∀ i ∈ xs, i≠j → f i=0) :
    sumOver xs f = f j := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    change f i + sumOver xs f = _
    rcases List.mem_cons.mp hj with rfl | ht
    · have hh : sumOver xs f = 0 := (sum_congr xs f _ (fun k hk =>
        h k (by simp [hk]) (fun e => hn (e ▸ hk)))).trans (sum_zero xs)
      rw [hh, add_zero]
    · have hne : i≠j := fun e => hn (e ▸ ht)
      rw [h i (by simp) hne, zero_add, ih nd' ht (fun k hk => h k (by simp [hk]))]

theorem sum_all_zero {α R : Type} [CutoffRing R] (xs : List α) (f : α → R)
    (h : ∀ i ∈ xs, f i=0) : sumOver xs f=0 :=
  (sum_congr xs f (fun _ => 0) h).trans (sum_zero xs)

theorem digitDen_one (a : List B) : digitDen a 1 = denominator a := by
  apply Series.ext
  funext n
  rw [digitDen, sum_coeff]
  by_cases h : n<a.length+1
  · rw [sum_only List.nodup_range (j := n) (List.mem_range.mpr h) _ (by
      intro i hi hne
      change (if n=1*i then bitValue a i else 0)=0
      rw [Nat.one_mul, if_neg (Ne.symm hne)])]
    change (if n=1*n then bitValue a n else 0) = _
    rw [Nat.one_mul, if_pos rfl]
    cases n <;> rfl
  · rw [sum_all_zero _ _ (by
      intro i hi
      change (if n=1*i then bitValue a i else 0)=0
      have := List.mem_range.mp hi
      rw [Nat.one_mul, if_neg (by omega)])]
    cases n with
    | zero => omega
    | succ n =>
      change 0=(a[n]?).getD 0
      rw [List.getElem?_eq_none (by omega)]
      rfl

private theorem square_add (f g : S) : (f+g)*(f+g)=f*f+g*g := by
  have hc (z : S) : z+z=0 := Series.ext (funext (fun n =>
    (by decide : ∀ c : B, c+c=0) (z.coeff n)))
  rw [add_mul, mul_add, mul_add, mul_comm g f, add_assoc, ← add_assoc (f*g), hc, zero_add]

private theorem square_mul (f g : S) : (f*g)*(f*g) = (f*f)*(g*g) := by
  rw [mul_assoc, ← mul_assoc g f, mul_comm g f, mul_assoc, ← mul_assoc]

private theorem sum_square {α : Type} (l : List α) (f : α → S) :
    sumOver l f * sumOver l f = sumOver l (fun i => f i * f i) := by
  induction l with
  | nil => exact mul_zero _
  | cons a l ih =>
    change (f a+sumOver l f)*(f a+sumOver l f) = f a*f a + sumOver l (fun x => f x*f x)
    rw [square_add, ih]

theorem digitDen_square (a : List B) (w : Nat) :
    digitDen a w * digitDen a w = digitDen a (2*w) := by
  unfold digitDen
  rw [sum_square]
  apply sum_congr
  intro i _
  rw [monomial_mul, (by decide : ∀ c:B, c*c=c), Nat.mul_assoc,
    show 2*(w*i)=w*i+w*i by omega]

theorem product_square (a : List B) (ws : List Nat) :
    digitProduct a ws * digitProduct a ws = digitProduct a (ws.map (2*·)) := by
  induction ws with
  | nil => exact mul_one _
  | cons w ws ih =>
    change (digitDen a w * digitProduct a ws) * (digitDen a w * digitProduct a ws) =
      digitDen a (2*w) * digitProduct a (ws.map (2*·))
    rw [square_mul, digitDen_square, ih]

theorem pow_double (f : S) (n : Nat) : seriesPow f (2*n) = seriesPow f n * seriesPow f n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, seriesPow, seriesPow, ih, seriesPow, square_mul, mul_assoc]

theorem pow_add (f : S) (i j : Nat) : seriesPow f (i+j)=seriesPow f i * seriesPow f j := by
  induction i with
  | zero => simp only [Nat.zero_add, seriesPow, mul_comm (1:S), mul_one]
  | succ i ih => rw [Nat.succ_add, seriesPow, ih, seriesPow, mul_assoc]

/-- A finite positive exponent is a sum of strictly increasing binary digit weights. -/
theorem finite_digits_bounded (n : Nat) : ∃ ws : List Nat, ws.Pairwise (·<·) ∧
    (∀ w ∈ ws, 0<w) ∧ (∀ w ∈ ws, w≤n) ∧ (0<n → ws≠[]) ∧
    (∀ a : List B, seriesPow (denominator a) n = digitProduct a ws) := by
  by_cases hz : n=0
  · subst n; exact ⟨[],by simp, by simp, by simp, by simp, fun _ => rfl⟩
  obtain ⟨ws,hin,hp,hb,hn,he⟩ := finite_digits_bounded (n/2)
  let ws' := ws.map (2*·)
  have hinc : ws'.Pairwise (·<·) := by
    unfold ws'
    apply List.pairwise_map.mpr
    exact hin.imp (by intro x y h; omega)
  have hpos : ∀ w ∈ ws', 1<w := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    have := hp k hk
    omega
  have hnum (a : List B) : seriesPow (denominator a) (2*(n/2)) = digitProduct a ws' := by
    rw [pow_double, he, product_square]
  have hb' : ∀ w∈ws', w≤n := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    have := hb u hu
    omega
  by_cases hv : n%2=0
  · refine ⟨ws', hinc, fun w hw => Nat.lt_of_succ_lt (hpos w hw), hb', ?_, ?_⟩
    · intro _
      simpa [ws'] using hn (by omega)
    intro a
    have h := hnum a
    rwa [show 2*(n/2)=n by omega] at h
  · refine ⟨1::ws', List.pairwise_cons.mpr ⟨hpos,hinc⟩, ?_, ?_, by simp, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | h
      · decide
      · exact Nat.lt_of_succ_lt (hpos w h)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · omega
      · exact hb' _ hw
    · intro a
      calc seriesPow (denominator a) n = seriesPow (denominator a) (2*(n/2)+1) :=
             congrArg _ (by omega)
        _ = _ := by rw [seriesPow, hnum, ← digitDen_one]; rfl
termination_by n
decreasing_by omega

theorem finite_digits (n : Nat) : ∃ ws : List Nat, ws.Pairwise (·<·) ∧
    (∀ w ∈ ws, 0<w) ∧ (∀ a : List B, seriesPow (denominator a) n = digitProduct a ws) := by
  obtain ⟨ws,hi,hp,_,_,he⟩ := finite_digits_bounded n
  exact ⟨ws,hi,hp,he⟩

def Agree (N : Nat) (f g : S) : Prop := ∀ n < N, f.coeff n=g.coeff n

theorem agree_mul {N : Nat} {f g u v : S} (h : Agree N f g) (h' : Agree N u v) :
    Agree N (f*u) (g*v) := by
  intro n hn
  change sumBelow (n+1) (fun i => f.coeff i.val * u.coeff (n-i.val)) =
    sumBelow (n+1) (fun i => g.coeff i.val * v.coeff (n-i.val))
  apply congrArg (sumBelow _)
  funext i
  rw [h _ (by omega), h' _ (by omega)]

theorem digitDen_is_one (a : List B) (W : Nat) :
    Agree W (digitDen a W) 1 := by
  intro n hn
  rw [digitDen, sum_coeff]
  have h0 : 0 ∈ List.range (a.length+1) := List.mem_range.mpr (by omega)
  rw [sum_only List.nodup_range h0 _ (by
    intro i hi hne
    change (if n=W*i then bitValue a i else 0)=0
    have hbound := Nat.le_mul_of_pos_right W (by omega : 0<i)
    rw [if_neg (by omega)])]
  change (if n=W*0 then (1:B) else 0) = _
  rw [Nat.mul_zero]
  rfl

theorem dyadic_den (a : List B) (m : Nat) :
    seriesPow (denominator a) (2^m) = digitDen a (2^m) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero, show 1=0+1 by rfl, seriesPow, seriesPow, mul_one, digitDen_one]
  | succ m ih => rw [Nat.pow_succ', pow_double, ih, digitDen_square]

private theorem inverse_power (a : List B) (s : Nat) :
    seriesPow (denominator a) s * seriesPow (⟨inverseCoeff a⟩ : S) s = 1 := by
  induction s with
  | zero => exact mul_one _
  | succ s ih =>
    rw [seriesPow, seriesPow, mul_assoc, ← mul_assoc (seriesPow (denominator a) s) _,
      mul_comm (seriesPow (denominator a) s), mul_assoc _ (seriesPow (denominator a) s), ih,
      mul_one, denominator_mul_inverse]

theorem compare_positive (a : List B) {M s : Nat} (hs : s≤2^M) :
    Agree (2^M) (seriesPow (⟨inverseCoeff a⟩ : S) s) (seriesPow (denominator a) (2^M-s)) := by
  have hp : Agree (2^M) (seriesPow (denominator a) (2^M)) 1 := by
    rw [dyadic_den]
    exact digitDen_is_one a _
  let i : S := seriesPow ⟨inverseCoeff a⟩ s
  have h := agree_mul (u := i) (v := i) hp (fun _ _ => rfl)
  have he : 2^M=(2^M-s)+s := by omega
  have eq : seriesPow (denominator a) (2^M) * i = seriesPow (denominator a) (2^M-s) := by
    calc seriesPow (denominator a) (2^M) * i =
          seriesPow (denominator a) ((2^M-s)+s) * i :=
            congrArg (fun n => seriesPow (denominator a) n * i) he
      _ = _ := by rw [pow_add, mul_assoc, inverse_power, mul_one]
  rw [eq, mul_comm (1:S), mul_one] at h
  exact fun n hn => (h n hn).symm

end MZV.BinaryGrowth


