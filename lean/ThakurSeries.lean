import Stabilization

/-!
# Strict Thakur multizeta values as coefficient functions

Write x = 1/θ. A monic polynomial of degree d is specified by the d
coefficients of 1 + a₁x + ... + a_d x^d. Its inverse s-th power has
the factor x^(d*s). We sum the resulting series over strict degree chains.
The definition of the power sums and the strict order of degrees are those
of Hu–Huang–Lai–Li, arXiv:2608.26636, Introduction.
-/

namespace MZV.Thakur

open CutoffRing

/-- A list of all field elements, each occurring once. The series construction
also works over finite commutative rings. Only the laws it uses are required. -/
structure Alphabet (K : Type u) where
  elems : List K
  nodup : elems.Nodup
  complete : ∀ x : K, x ∈ elems

@[ext] structure Series (K : Type u) where
  coeff : Nat → K

variable {K : Type u} [CutoffRing K]

def sumBelow : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => f 0 + sumBelow n (fun i => f i.succ)

private theorem sumBelow_zero (n : Nat) (f : Fin n → K) (h : ∀ i, f i = 0) :
    sumBelow n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, h, ih _ (fun i => h i.succ), add_zero]

instance : Zero (Series K) := ⟨⟨fun _ => 0⟩⟩
instance : OfNat (Series K) 1 := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
instance : Add (Series K) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
instance : Mul (Series K) := ⟨fun f g => ⟨fun n =>
  sumBelow (n+1) (fun i => f.coeff i.val * g.coeff (n-i.val))⟩⟩

theorem mul_constant (f g : Series K) :
    (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := add_zero _

private theorem mul_low (f g : Series K) {n : Nat}
    (h : ∀ i ≤ n, f.coeff i = 0) : (f*g).coeff n = 0 := by
  apply sumBelow_zero
  intro i
  rw [h i.val (by omega), zero_mul]

def denominator (a : List K) : Series K :=
  ⟨fun n => match n with
    | 0 => 1
    | j+1 => a[j]?.getD 0⟩

/-- Coefficients of the inverse unit denominator, determined from its
positive-degree coefficients. The coefficient at n uses only smaller indices. -/
def inverseCoeff (a : List K) (n : Nat) : K :=
  match n with
  | 0 => 1
  | j+1 => -sumBelow (j+1) (fun i =>
      (denominator a).coeff (i.val+1) * inverseCoeff a (j-i.val))
termination_by n
decreasing_by omega

theorem denominator_mul_inverse (a : List K) :
    denominator a * (⟨inverseCoeff a⟩ : Series K) = 1 := by
  apply Series.ext
  funext n
  cases n with
  | zero =>
    change (1 : K) * inverseCoeff a 0 + 0 = 1
    rw [inverseCoeff, mul_one, add_zero]
  | succ n =>
    change 1 * inverseCoeff a (n+1) +
      sumBelow (n+1) (fun i => (denominator a).coeff (i.val+1) *
        inverseCoeff a (n+1-(i.val+1))) = 0
    rw [mul_comm (1 : K), mul_one, inverseCoeff]
    simp only [Nat.add_sub_add_right]
    rw [add_comm, add_neg]

def seriesPow (f : Series K) : Nat → Series K
  | 0 => 1
  | s+1 => f * seriesPow f s

private theorem inversePow_constant (a : List K) (s : Nat) :
    (seriesPow ⟨inverseCoeff a⟩ s).coeff 0 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [seriesPow, mul_constant, ih, mul_one]
    exact inverseCoeff.eq_1 a

/-- The reciprocal power of the monic polynomial represented by a. -/
def reciprocalPower (a : List K) (s : Nat) : Series K :=
  ⟨fun n => if a.length*s ≤ n then
    (seriesPow ⟨inverseCoeff a⟩ s).coeff (n-a.length*s) else 0⟩

/-- Enumerate coefficient tuples, with the coefficient of x first. -/
def monics (A : Alphabet K) : Nat → List (List K)
  | 0 => [[]]
  | d+1 => A.elems.flatMap (fun c => (monics A d).map (List.cons c))

omit [CutoffRing K] in
theorem mem_monics (A : Alphabet K) (d : Nat) (a : List K) :
    a ∈ monics A d ↔ a.length = d := by
  induction d generalizing a with
  | zero => simp [monics]
  | succ d ih =>
    cases a with
    | nil => simp [monics]
    | cons c cs => simp [monics, ih, A.complete]

def seriesSum (xs : List (Series K)) : Series K := xs.foldr (· + ·) 0

def powerSum (A : Alphabet K) (d s : Nat) : Series K :=
  seriesSum ((monics A d).map (fun a => reciprocalPower a s))

omit [CutoffRing K] in
theorem monics_nodup (A : Alphabet K) (d : Nat) : (monics A d).Nodup := by
  induction d with
  | zero => simp [monics]
  | succ d ih =>
    change List.Pairwise (· ≠ ·) (A.elems.flatMap _)
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      apply List.pairwise_map.mpr
      exact ih.imp (fun hne heq => hne (List.cons.inj heq).2)
    · apply A.nodup.imp
      intro c c' hcc xs hx ys hy heq
      obtain ⟨as, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hy
      exact hcc (List.cons.inj heq).1

private theorem seriesSum_zero_at (xs : List (Series K)) (n : Nat)
    (h : ∀ x ∈ xs, x.coeff n = 0) : (seriesSum xs).coeff n = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.coeff n + (seriesSum xs).coeff n = 0
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), add_zero]

theorem powerSum_low (A : Alphabet K) (d s n : Nat) (h : n < d*s) :
    (powerSum A d s).coeff n = 0 := by
  apply seriesSum_zero_at
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have hlen := (mem_monics A d a).mp ha
  simp [reciprocalPower, hlen, Nat.not_le_of_gt h]

theorem powerSum_degree_zero_constant (A : Alphabet K) (s : Nat) :
    (powerSum A 0 s).coeff 0 = 1 := by
  change (reciprocalPower ([] : List K) s).coeff 0 + 0 = 1
  rw [add_zero]
  simpa [reciprocalPower] using inversePow_constant ([] : List K) s

def zeta (A : Alphabet K) (word : List Nat) : Series K :=
  ⟨cutoffLimitCoefficients (fun n f => f.coeff n) (powerSum A) word⟩

theorem zeta_coefficient_stable (A : Alphabet K) {a n D : Nat}
    (tail : List Nat) (hpos : 0 < a) (hD : n < D) :
    (cutoff (powerSum A) D (a :: tail)).coeff n = (zeta A (a :: tail)).coeff n := by
  apply cutoff_coefficient_stable (fun j f => f.coeff j) (powerSum A) (a :: tail)
    (Nat.lt_succ_self n) (by omega)
  intro d hd
  apply cutoff_coefficient_step (fun j f => f.coeff j) (powerSum A) n d a tail
    (fun _ _ => rfl) add_zero
  apply mul_low
  intro i hi
  apply powerSum_low
  have hda : d ≤ d*a := Nat.le_mul_of_pos_right d hpos
  omega

theorem singleton_constant (A : Alphabet K) (a : Nat) :
    (zeta A [a]).coeff 0 = 1 := by
  change 0 + (powerSum A 0 a * (1 : Series K)).coeff 0 = 1
  rw [zero_add, mul_constant, powerSum_degree_zero_constant]
  exact mul_one 1

theorem higher_depth_constant (A : Alphabet K) (a b : Nat) (tail : List Nat) :
    (zeta A (a :: b :: tail)).coeff 0 = 0 := by
  change 0 + (powerSum A 0 a * (0 : Series K)).coeff 0 = 0
  rw [zero_add, mul_constant]
  exact mul_zero _

def scale (c : K) (f : Series K) : Series K := ⟨fun n => c * f.coeff n⟩

theorem singleton_not_proportional_to_higher (A : Alphabet K) (hne : (1 : K) ≠ 0)
    (a b c : Nat) (tail : List Nat) (scalar : K) :
    zeta A [a] ≠ scale scalar (zeta A (b :: c :: tail)) := by
  intro h
  have hc := congrArg (fun f : Series K => f.coeff 0) h
  change (zeta A [a]).coeff 0 = scalar * (zeta A (b :: c :: tail)).coeff 0 at hc
  rw [singleton_constant, higher_depth_constant, mul_zero] at hc
  exact hne hc

theorem higher_not_proportional_to_singleton (A : Alphabet K)
    (a b c : Nat) (tail : List Nat) {scalar : K} (hs : scalar ≠ 0) :
    zeta A (b :: c :: tail) ≠ scale scalar (zeta A [a]) := by
  intro h
  have hc := congrArg (fun f : Series K => f.coeff 0) h
  change (zeta A (b :: c :: tail)).coeff 0 = scalar * (zeta A [a]).coeff 0 at hc
  rw [higher_depth_constant, singleton_constant, mul_one] at hc
  exact hs hc.symm

theorem proportional_singletons_scalar (A : Alphabet K) (a b : Nat) (scalar : K)
    (h : zeta A [a] = scale scalar (zeta A [b])) : scalar = 1 := by
  have hc := congrArg (fun f : Series K => f.coeff 0) h
  change (zeta A [a]).coeff 0 = scalar * (zeta A [b]).coeff 0 at hc
  rw [singleton_constant, singleton_constant, mul_one] at hc
  exact hc.symm

/-- The unrestricted research question, expressed for the actual coefficients. -/
def TwoTermSeparation (A : Alphabet K) : Prop :=
  ∀ (I J : List Nat) (c : K), I ≠ [] → J ≠ [] →
    (∀ a ∈ I, 0 < a) → (∀ b ∈ J, 0 < b) → c ≠ 0 →
    zeta A I = scale c (zeta A J) → I = J ∧ c = 1

end MZV.Thakur
