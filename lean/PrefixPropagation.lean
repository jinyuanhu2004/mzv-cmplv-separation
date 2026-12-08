import OrderProduct
import SeriesRing

/-!
# Propagating an exact residual order through every common prefix

This is the last paragraph of the simplified proof. The degree-wise input is
the strict increase of the infinity valuations of the power sums (Thakur,
*Power sums with applications to multizeta and zeta zero distribution for
F_q[t]*, proof of Theorem 4). The residual cutoff profile is a separate
hypothesis, obtained in the manuscript by its canonical-tail comparison.
-/

namespace MZV.Thakur

open CutoffRing

variable {K : Type u} [CutoffRing K]

def cutoffDifference (A : Alphabet K) (I J : List Nat) (D : Nat) : Series K :=
  cutoff (powerSum A) D I - cutoff (powerSum A) D J

/-- Cutoffs vanish below the first live bound, then have a fixed finite order. -/
structure CutoffProfile (A : Alphabet K) (I J : List Nat) (first k : Nat) : Prop where
  before : ∀ D < first, cutoffDifference A I J D = 0
  after : ∀ D, first ≤ D → HasXOrder (cutoffDifference A I J D) k

private theorem minus_self {R : Type v} [CutoffRing R] (x : R) : x-x = 0 := by
  rw [sub_eq_add_neg, add_neg]

private theorem cancel_right {R : Type v} [CutoffRing R] {a b c : R}
    (h : a+c=b+c) : a=b := by
  have h' := congrArg (fun x : R => x + -c) h
  simpa only [add_assoc, add_neg, add_zero] using h'

private theorem sub_plus {R : Type v} [CutoffRing R] (x y : R) : (x-y)+y=x := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-y), add_neg, add_zero]

theorem increment_sub {R : Type v} [CutoffRing R] (x y s u v : R) :
    (x+s*u) - (y+s*v) = (x-y) + s*(u-v) := by
  apply cancel_right (c := y+s*v)
  rw [sub_plus]
  have exchange (a b c d : R) : (a+b)+(c+d) = (a+c)+(b+d) := by
    rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]
  rw [exchange, sub_plus, ← mul_add, sub_plus]

theorem cutoffDifference_step (A : Alphabet K) (I J : List Nat) (a D : Nat) :
    cutoffDifference A (a::I) (a::J) (D+1) =
      cutoffDifference A (a::I) (a::J) D + powerSum A D a * cutoffDifference A I J D := by
  unfold cutoffDifference
  rw [cutoff_succ_cons, cutoff_succ_cons, increment_sub]

/-- A sequence is zero below its first live bound, then has fixed finite order. -/
structure SequenceProfile (f : Nat → Series K) (first k : Nat) : Prop where
  before : ∀ D < first, f D = 0
  after : ∀ D, first ≤ D → HasXOrder (f D) k

/-- The first nonzero increment determines the order of every later sum. -/
theorem SequenceProfile.stepWith {f F : Nat → Series K} {b k : Nat}
    (h : SequenceProfile f b k) (P : Nat → Series K) (v : Nat → Nat)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (hv : ∀ d, HasXOrder (P d) (v d))
    (hInc : ∀ d, b < d → v b < v d)
    (hInitial : F 0 = 0)
    (hStep : ∀ d, F (d+1) = F d + P d * f d) :
    SequenceProfile F (b+1) (v b+k) := by
  have early (d : Nat) (hd : d ≤ b) : F d = 0 := by
    induction d with
    | zero => exact hInitial
    | succ d ih =>
      rw [hStep, ih (by omega), h.before d (by omega), mul_zero, add_zero]
  constructor
  · intro D hD
    exact early D (by omega)
  · intro D hD
    induction D with
    | zero => omega
    | succ d ih =>
      rw [hStep]
      by_cases he : d = b
      · subst d
        rw [early b (Nat.le_refl b), zero_add]
        exact hasXOrder_mul hDomain (hv b) (h.after b (Nat.le_refl b))
      · have hbd : b < d := by omega
        apply hasXOrder_add_of_zero_through (ih (by omega))
        intro n hn
        have ho := hasXOrder_mul hDomain (hv d) (h.after d (by omega))
        have hlt := hInc d hbd
        exact ho.1 n (by omega)

theorem SequenceProfile.step {f F : Nat → Series K} {b k : Nat}
    (h : SequenceProfile f b k) (A : Alphabet K) (a : Nat) (v : Nat → Nat)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (hv : ∀ d, HasXOrder (powerSum A d a) (v d))
    (hInc : ∀ d, b < d → v b < v d)
    (hInitial : F 0 = 0)
    (hStep : ∀ d, F (d+1) = F d + powerSum A d a * f d) :
    SequenceProfile F (b+1) (v b+k) :=
  h.stepWith (fun d => powerSum A d a) v hDomain hv hInc hInitial hStep

/-- The first live cutoff moves from b to b+1. The new order is the old
order plus the order of the head power sum in degree b. -/
theorem CutoffProfile.prepend {A : Alphabet K} {I J : List Nat} {b k : Nat}
    (h : CutoffProfile A I J b k) (a : Nat) (v : Nat → Nat)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (hv : ∀ d, HasXOrder (powerSum A d a) (v d))
    (hInc : ∀ d, b < d → v b < v d) :
    CutoffProfile A (a::I) (a::J) (b+1) (v b+k) := by
  have hf : SequenceProfile (cutoffDifference A I J) b k := ⟨h.before, h.after⟩
  have hF := hf.step A a v hDomain hv hInc (F := cutoffDifference A (a::I) (a::J))
    (minus_self (0 : Series K)) (cutoffDifference_step A I J a)
  exact ⟨hF.before, hF.after⟩

/-- The sum of the orders along the smallest strict degree chain for a word. -/
def minChainOrder (v : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: tail => v a tail.length + minChainOrder v tail

theorem cutoff_sequence_profile_with (P : Nat → Nat → Series K) (v : Nat → Nat → Nat)
    (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (w : List Nat)
    (hv : ∀ a ∈ w, ∀ d, HasXOrder (P d a) (v a d))
    (hInc : ∀ a ∈ w, ∀ b d, b < d → v a b < v a d) :
    SequenceProfile (fun D => cutoff P D w) w.length (minChainOrder v w) := by
  induction w with
  | nil =>
    exact ⟨fun _ hd => by simp at hd, fun _ _ => ⟨fun _ hn => by simp [minChainOrder] at hn, hOne⟩⟩
  | cons a tail ih =>
    have ha : a ∈ a :: tail := List.mem_cons_self ..
    have hTail := ih (fun t ht => hv t (List.mem_cons_of_mem a ht))
      (fun t ht => hInc t (List.mem_cons_of_mem a ht))
    exact hTail.stepWith (fun d => P d a) (v a) hDomain (hv a ha) (hInc a ha tail.length)
      (F := fun D => cutoff P D (a :: tail)) rfl
      (fun d => cutoff_succ_cons P d a tail)

/-- Once a bound contains the smallest admissible chain, that chain gives
the exact order of the cutoff. -/
theorem cutoff_exact_order (A : Alphabet K) (v : Nat → Nat → Nat)
    (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (w : List Nat)
    (hv : ∀ a ∈ w, ∀ d, HasXOrder (powerSum A d a) (v a d))
    (hInc : ∀ a ∈ w, ∀ b d, b < d → v a b < v a d)
    (D : Nat) (hD : w.length ≤ D) :
    HasXOrder (cutoff (powerSum A) D w) (minChainOrder v w) :=
  (cutoff_sequence_profile_with (powerSum A) v hOne hDomain w hv hInc).after D hD

/-- Prefix propagation for the actual completed Thakur series. Each proof
input concerns either a single degree power sum, or the unprefixed pair. -/
theorem zeta_ne_after_every_prefix {A : Alphabet K} {I J : List Nat} {b k : Nat}
    (h : CutoffProfile A I J b k) (hI : HasPositiveHead I) (hJ : HasPositiveHead J)
    (p : List Nat) (hp : ∀ a ∈ p, 0 < a)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (v : Nat → Nat → Nat)
    (hv : ∀ a ∈ p, ∀ d, HasXOrder (powerSum A d a) (v a d))
    (hInc : ∀ a ∈ p, ∀ b d, b < d → v a b < v a d) :
    zeta A (p ++ I) ≠ zeta A (p ++ J) := by
  have profiles (ps : List Nat) (hs : ∀ a ∈ ps, a ∈ p) :
      ∃ b' k', CutoffProfile A (ps ++ I) (ps ++ J) b' k' := by
    induction ps with
    | nil => exact ⟨b,k,h⟩
    | cons a ps ih =>
      obtain ⟨b',k',h'⟩ := ih (fun a ha => hs a (by simp [ha]))
      have ha := hs a (List.mem_cons_self ..)
      exact ⟨b'+1,v a b'+k',h'.prepend a (v a) hDomain (hv a ha)
        (fun d => hInc a ha b' d)⟩
  obtain ⟨b',k',h'⟩ := profiles p (fun _ ha => ha)
  let D := max b' (k'+1)
  have hD : k' < D := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hc := (h'.after D (Nat.le_max_left _ _)).2
  intro heq
  apply hc
  change (cutoff (powerSum A) D (p ++ I)).coeff k' -
    (cutoff (powerSum A) D (p ++ J)).coeff k' = 0
  have stable (W : List Nat) (hw : HasPositiveHead W) :
      (cutoff (powerSum A) D W).coeff k' = (zeta A W).coeff k' := by
    cases W with
    | nil => exact False.elim hw
    | cons a tail => exact zeta_coefficient_stable A tail hw hD
  rw [stable _ (hI.prefix p hp), stable _ (hJ.prefix p hp), heq, minus_self]

end MZV.Thakur
