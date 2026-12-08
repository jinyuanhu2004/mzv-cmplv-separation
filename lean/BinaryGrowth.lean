import BinaryGrowthDigits
import BinaryGrowthMinimum
import JointOrders
import BinaryDoubles

/-! Sheats' binary degree-growth property directly from the concrete monic
power sums. Reciprocal powers are replaced by positive integer powers to
the required precision. Each surviving binary digit assignment covers every
coefficient variable, and the unique greedy assignment gives the first term. -/

namespace MZV.BinaryGrowth

open Thakur CutoffRing Carlitz Thakur.Binary Joint

def digitSum (d : Nat) (ws : List Nat) : S :=
  sumOver (monics alphabet d) (fun a => digitProduct a ws)

/-- All coefficients below the precision threshold are computed via the
same finite binary digit set, for every monic degree d. -/
theorem powerSum_jet {M s : Nat} (hM : s≤2^M) (ws : List Nat)
    (he : ∀ a : List B, seriesPow (denominator a) (2^M-s) = digitProduct a ws)
    (d j : Nat) (hj : j<2^M) :
    (powerSum alphabet d s).coeff (d*s+j) = (digitSum d ws).coeff j := by
  change (sumOver ((monics alphabet d).map (fun a => reciprocalPower a s)) id).coeff _ =
    (sumOver (monics alphabet d) (fun a => digitProduct a ws)).coeff j
  rw [sum_map, sum_coeff, sum_coeff]
  apply sum_congr
  intro a ha
  have hlen := (mem_monics alphabet d a).mp ha
  change (if a.length*s ≤ d*s+j then (seriesPow ⟨inverseCoeff a⟩ s).coeff (d*s+j-a.length*s)
    else 0) = _
  rw [hlen, if_pos (by omega), Nat.add_sub_cancel_left, ← he a]
  exact compare_positive a hM j hj

theorem enough_digits {d n : Nat} {ws : List Nat} (hn : (digitSum d ws).coeff n ≠ 0) :
    d≤ws.length := by
  classical
  apply Nat.le_of_not_gt
  intro h
  apply hn
  unfold digitSum
  rw [expand_monic_sum, sum_coeff]
  apply sum_all_zero
  intro ls hm
  have hl := ((mem_configs d _ ls).mp hm).1
  have hnc : ¬Covers d ls := fun hh => by have := (cover_bounds hh).1; omega
  rw [dif_neg hnc]
  change (if n=cost ws ls then (0:B) else 0)=0
  simp

private theorem digit_order {d : Nat} {ws : List Nat} (pw : ∀ w∈ws, 0<w)
    (inc : ws.Pairwise (·<·)) (hlen : d≤ws.length) :
    HasXOrder (digitSum d ws) (cost ws (greedy d ws.length)) := by
  classical
  let l := greedy d ws.length
  have hl : l ∈ configs d ws.length := greedy_mem_configs _ _
  have hc : Covers d l := greedy_covers hlen
  constructor
  · intro n hn
    unfold digitSum
    rw [expand_monic_sum, sum_coeff]
    apply sum_all_zero
    intro ls hm
    by_cases cov : Covers d ls
    · have hle := (cost_greedy_min pw inc hm cov).1
      change (if n=cost ws ls then _ else (0:B))=0
      rw [if_neg (by omega)]
    · rw [dif_neg cov]
      change (if n=cost ws ls then (0:B) else 0)=0
      simp
  · unfold digitSum
    rw [expand_monic_sum, sum_coeff]
    rw [sum_only (configs_nodup d ws.length) hl _ (by
      intro ls hm hne
      by_cases cov : Covers d ls
      · have hcost := (cost_greedy_min pw inc hm cov).2
        change (if cost ws (greedy d ws.length)=cost ws ls then _ else (0:B))=0
        rw [if_neg (fun eq => hne (hcost eq))]
      · rw [dif_neg cov]
        change (if _ then (0:B) else 0)=0
        simp)]
    rw [dif_pos hc]
    change (if cost ws l=cost ws l then (1:B) else 0) ≠ 0
    rw [if_pos rfl]
    decide

private theorem order_unique {f : S} {i j : Nat} (h : HasXOrder f i) (h' : HasXOrder f j) : i=j := by
  by_cases hi : i<j
  · exact False.elim (h.2 (h'.1 _ hi))
  by_cases hj : j<i
  · exact False.elim (h'.2 (h.1 _ hj))
  omega

/-- Exact finite-digit formula at any precision beyond the actual order.
The existence of the order already follows from polynomial nonvanishing. -/
theorem degree_order_formula {M s d k : Nat} (hM : s≤2^M) (hk : k<2^M)
    (ord : HasXOrder (powerSum alphabet d s) k) {ws : List Nat} (pw : ∀ w∈ws, 0<w)
    (inc : ws.Pairwise (·<·))
    (he : ∀ a : List B, seriesPow (denominator a) (2^M-s) = digitProduct a ws) :
    k = d*s + cost ws (greedy d ws.length) := by
  have hds : d*s ≤ k := Nat.le_of_not_gt (fun h => ord.2 (powerSum_low _ _ _ _ h))
  let r := k-d*s
  have hr : d*s+r=k := by dsimp [r]; omega
  have hrM : r<2^M := by omega
  have hjet := powerSum_jet hM ws he d r hrM
  rw [hr] at hjet
  have hnr : (digitSum d ws).coeff r ≠ 0 := fun hz => ord.2 (hjet.trans hz)
  have hdo : HasXOrder (digitSum d ws) r := by
    refine ⟨?_,hnr⟩
    intro j hj
    rw [← powerSum_jet hM ws he d j (by omega)]
    exact ord.1 _ (by omega)
  have hgreedy := digit_order pw inc (enough_digits hnr)
  exact hr.symm.trans (congrArg (d*s+·) (order_unique hdo hgreedy))

/-- Strict increase with monic degree for every positive binary weight,
proved here for the genuine power sums. -/
theorem binary_degree_growth (hOne : (1:B)≠0) (hd : DomainLaw B) :
    DegreeGrowth alphabet hOne hd := by
  intro s hs d e hde
  let v := degreeOrder alphabet hOne hd s
  let M := max s (max (v d) (v e))
  have hbig : M<2^M := Nat.lt_two_pow_self
  have hsM : s≤2^M := Nat.le_trans (Nat.le_max_left ..) (Nat.le_of_lt hbig)
  have hvd : v d<2^M := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hbig
  have hve : v e<2^M := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) hbig
  obtain ⟨ws,inc,pw,he⟩ := finite_digits (2^M-s)
  have fd := degree_order_formula hsM hvd (degreeOrder_spec alphabet hOne hd hs d) pw inc he
  have fe := degree_order_formula hsM hve (degreeOrder_spec alphabet hOne hd hs e) pw inc he
  change v d<v e
  rw [fd,fe]
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hde hs)
    (cost_greedy_mono ws (Nat.le_of_lt hde))

/-- No local order inputs remain for propagation of the unequal-head
binary double witness through an arbitrary common positive prefix. -/
theorem unequal_heads_with_prefix (U : List Nat) (hU : ∀ u∈U, 0<u)
    {a b s t : Nat} (ha : 0<a) (hb : 0<b) (hne : a≠b) (c : B) (hc : c≠0) :
    zeta alphabet (U++[a,s]) ≠ scale c (zeta alphabet (U++[b,t])) := by
  have hOne : (1:B)≠0 := by decide
  have hd : DomainLaw B := by decide
  exact Carlitz.Binary.Doubles.unequal_heads_after_prefix U hU ha hb hne c hc
    (degreeOrder alphabet hOne hd) (fun u hu => degreeOrder_spec _ _ _ (hU u hu))
    (fun u hu => binary_degree_growth hOne hd u (hU u hu))

end MZV.BinaryGrowth
