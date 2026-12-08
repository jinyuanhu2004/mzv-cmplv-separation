import CarlitzSeries
import PrefixPropagation

/-! Same-index comparison by splitting strict chains according to whether their
last degree is zero. All analytic inputs below concern individual power sums. -/

namespace MZV.Carlitz

open Thakur CutoffRing

variable {K : Type u} [CutoffRing K]

theorem li_cutoff_profile {q : Nat} (hq : 0 < q) (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (I : List Nat) (hpos : ∀ a ∈ I, 0 < a) :
    SequenceProfile (fun D => cutoff (degreeFactor (K := K) q) D I) I.length
      (minChainOrder (fun a d => ellDegree q d*a) I) :=
  cutoff_sequence_profile_with _ _ hOne hDomain I
    (fun a _ d => degreeFactor_order hOne hDomain q d a)
    (fun a ha _ _ h => Nat.mul_lt_mul_of_pos_right (ellDegree_lt hq h) (hpos a ha))

private theorem transfer_order {f g : Series K} {k : Nat} (hf : HasXOrder f k)
    (h : ∀ n ≤ k, f.coeff n = g.coeff n) : HasXOrder g k :=
  ⟨fun n hn => (h n (by omega)).symm.trans (hf.1 n hn), fun z => hf.2 ((h k (by omega)).trans z)⟩

theorem li_hasXOrder {q : Nat} (hq : 0 < q) (hOne : (1 : K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (I : List Nat) (hpos : ∀ a ∈ I, 0 < a) :
    HasXOrder (li (K := K) q I) (minChainOrder (fun a d => ellDegree q d*a) I) := by
  let k := minChainOrder (fun a d => ellDegree q d*a) I
  let D := max I.length (k+1)
  apply transfer_order ((li_cutoff_profile hq hOne hDomain I hpos).after D (Nat.le_max_left ..))
  intro n hn
  have hD : n < D := Nat.lt_of_lt_of_le (by omega : n < k + 1) (Nat.le_max_right ..)
  cases I with
  | nil => rfl
  | cons a tail => exact li_coefficient_stable hq hOne hDomain tail (hpos _ (by simp)) hD

/-- The chains with final degree 0 give the prefix with all degrees shifted
down one. The remaining chains have every degree positive. -/
theorem cutoff_split_last_zero {R : Type v} [CutoffRing R]
    (F : Nat → Nat → R) (t : Nat) (h0 : F 0 t = 1) (D : Nat) (p : List Nat) :
    cutoff F (D+1) (p ++ [t]) =
      cutoff (fun d => F (d+1)) D p + cutoff (fun d => F (d+1)) D (p ++ [t]) := by
  let G : Nat → Nat → R := fun d => F (d+1)
  induction D generalizing p with
  | zero =>
    cases p with
    | nil =>
      change (0:R) + F 0 t * 1 = 1 + 0
      rw [h0, mul_one, zero_add, add_zero]
    | cons a p =>
      change (0:R) + F 0 a * cutoff F 0 (p ++ [t]) = 0 + 0
      have htail : cutoff F 0 (p ++ [t]) = 0 := by
        cases p <;> rfl
      rw [htail, mul_zero]
  | succ D ih =>
    cases p with
    | nil =>
      change cutoff F (D+1) [t] + F (D+1) t * 1 =
        1 + (cutoff G D [t] + G D t * 1)
      have hs : cutoff F (D+1) [t] = 1 + cutoff G D [t] := ih []
      rw [hs, add_assoc]
    | cons a p =>
      change cutoff F (D+1) ((a::p)++[t]) + F (D+1) a * cutoff F (D+1) (p++[t]) =
        (cutoff G D (a::p) + G D a * cutoff G D p) +
          (cutoff G D ((a::p)++[t]) + G D a * cutoff G D (p++[t]))
      rw [ih, ih, mul_add]
      have exch (w x y z : R) : (w+x)+(y+z) = (w+y)+(x+z) := by
        rw [add_assoc, ← add_assoc x, add_comm x y, add_assoc, ← add_assoc]
      exact exch .. 

/-- One-letter arithmetic used by the mixed comparison. At positive degree the
order drops strictly for an impure weight. At pure weights the two entire
series of the given degree coincide. -/
structure LocalComparison (A : Alphabet K) (q : Nat) (Pure : Nat → Prop)
    (v : Nat → Nat → Nat) : Prop where
  order : ∀ a, 0 < a → ∀ d, HasXOrder (powerSum A d a) (v a d)
  inc : ∀ a, 0 < a → ∀ b d, b < d → v a b < v a d
  pureEq : ∀ a, 0 < a → Pure a → ∀ d, powerSum A d a = degreeFactor q d a
  impureLt : ∀ a, 0 < a → ¬Pure a → ∀ d, 0 < d → v a d < ellDegree q d*a

private theorem order_unique {f : Series K} {i j : Nat}
    (hf : HasXOrder f i) (hg : HasXOrder f j) : i = j := by
  by_cases h : i < j
  · exact False.elim (hf.2 (hg.1 _ h))
  by_cases h' : j < i
  · exact False.elim (hg.2 (hf.1 _ h'))
  omega

private theorem prefix_le_eq {A : Alphabet K} {q : Nat} {Pure : Nat → Prop}
    {v : Nat → Nat → Nat} (C : LocalComparison A q Pure v) (hOne : (1:K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (I : List Nat) (hpos : ∀ a ∈ I, 0 < a) :
    (minChainOrder v I ≤ minChainOrder (fun a d => ellDegree q d*a) I) ∧
    (minChainOrder v I = minChainOrder (fun a d => ellDegree q d*a) I →
      ∀ a ∈ I.dropLast, Pure a) := by
  induction I with
  | nil => exact ⟨Nat.le_refl _, by simp⟩
  | cons a t ih =>
    have ha := hpos a (List.mem_cons_self ..)
    have ht := ih (fun b hb => hpos b (List.mem_cons_of_mem a hb))
    have ord := C.order a ha t.length
    have h0 : t = [] → v a t.length = ellDegree q t.length * a := by
      rintro rfl
      change HasXOrder (powerSum A 0 a) (v a 0) at ord
      rw [powerSum_zero] at ord
      simpa [ellDegree] using order_unique ord (one_order hOne)
    have hp : Pure a → v a t.length = ellDegree q t.length * a := by
      intro h
      rw [C.pureEq a ha h] at ord
      exact order_unique ord (degreeFactor_order hOne hDomain ..)
    cases t with
    | nil =>
      simp only [minChainOrder, List.length_nil, Nat.add_zero]
      exact ⟨Nat.le_of_eq (h0 rfl), by simp⟩
    | cons b t =>
      have hlen : 0 < (b::t).length := by simp
      have hi := C.impureLt a ha
      have hh : v a (b::t).length ≤ ellDegree q (b::t).length * a := by
        by_cases h : Pure a
        · exact Nat.le_of_eq (hp h)
        · exact Nat.le_of_lt (hi h _ hlen)
      change _ + minChainOrder v (b::t) ≤ _ + _ ∧ (_ + _ = _ + _ → _)
      refine ⟨Nat.add_le_add hh ht.1, ?_⟩
      intro hs x hx
      change v a (b::t).length + minChainOrder v (b::t) =
        ellDegree q (b::t).length*a + minChainOrder (fun z d => ellDegree q d*z) (b::t) at hs
      have hin := ht.1
      have hs' : v a (b::t).length = ellDegree q (b::t).length*a := by omega
      have htail : minChainOrder v (b::t) =
          minChainOrder (fun z d => ellDegree q d*z) (b::t) := by omega
      change x ∈ a :: (b::t).dropLast at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Classical.byContradiction (fun hn => (Nat.ne_of_lt (hi hn _ hlen)) hs')
      · exact ht.2 htail x hx

private theorem cancel_add_right {R : Type v} [CutoffRing R] {a b d : R}
    (h : a+d = b+d) : a=b := by
  simpa only [add_assoc, add_neg, add_zero] using congrArg (fun x : R => x + -d) h

private theorem sub_add (x y : K) : (x-y)+y=x := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, add_neg, add_zero]

private theorem scalar_of_coeff {c z : K} (hz : z ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (hs : z = c*z) : c = 1 := by
  have hc : c*z = (1:K)*z := by rw [mul_comm (1:K), mul_one, ← hs]
  have he : (c-1)*z = 0 := by
    apply cancel_add_right (d := (1:K)*z)
    rw [← add_mul, sub_add, zero_add, hc]
  by_cases h : c-1 = 0
  · simpa only [h, zero_add] using (sub_add c (1:K)).symm
  · exact False.elim (hDomain _ _ h hz he)

private theorem scale_one (f : Series K) : scale 1 f = f := by
  apply Series.ext
  funext n
  change 1 * f.coeff n = _
  rw [mul_comm, mul_one]

private theorem incompatible {c : K} (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    {B X Y : Series K} {l m n : Nat} (hl : HasXOrder B l) (hm : HasXOrder X m)
    (hn : HasXOrder Y n) (hlm : l < m) (hmn : m < n)
    (hr : ∀ j ≤ m, (B+X).coeff j = c * (B+Y).coeff j) : False := by
  have hr' (j) (hj : j ≤ m) :
      B.coeff j + X.coeff j = c * (B.coeff j + Y.coeff j) := hr j hj
  have he := hr' l (by omega)
  rw [hm.1 _ hlm, hn.1 _ (by omega), add_zero] at he
  have hc := scalar_of_coeff hl.2 hDomain he
  have hf := hr' m (Nat.le_refl m)
  rw [hc, hn.1 _ hmn, add_zero, mul_comm (1:K), mul_one] at hf
  apply hm.2
  apply cancel_add_right (d := B.coeff m)
  rw [add_comm, hf, zero_add]

private theorem shifted_bounds {A : Alphabet K} {q : Nat} {Pure : Nat → Prop}
    {v : Nat → Nat → Nat} (C : LocalComparison A q Pure v) (hOne : (1:K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (t : Nat) (ht : 0 < t) (hBad : ¬Pure t) (p : List Nat)
    (hpos : ∀ a ∈ p, 0 < a) (hPure : ∀ a ∈ p, Pure a) :
    let w := fun a d => v a (d+1)
    let u := fun a d => ellDegree q (d+1)*a
    minChainOrder w p < minChainOrder w (p++[t]) ∧
    minChainOrder w (p++[t]) < minChainOrder u (p++[t]) := by
  dsimp only
  induction p with
  | nil =>
    simp only [List.nil_append, minChainOrder, List.length_nil, Nat.zero_add, Nat.add_zero]
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (C.inc t ht 0 1 (by decide)), C.impureLt t ht hBad 1 (by decide)⟩
  | cons a p ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun b hb => hpos b (by simp [hb])) (fun b hb => hPure b (by simp [hb]))
    have ha := hpos a (by simp)
    have he := C.order a ha ((p++[t]).length+1)
    rw [C.pureEq a ha (hPure a (by simp))] at he
    have hoe := order_unique he (degreeFactor_order hOne hDomain ..)
    have hlt := C.inc a ha (p.length+1) ((p++[t]).length+1) (by simp)
    simp only [List.cons_append, minChainOrder]
    constructor
    · exact Nat.add_lt_add hlt ih₁
    · rw [hoe]
      exact Nat.add_lt_add_left ih₂ _

private theorem impure_terminal {A : Alphabet K} {q : Nat} {Pure : Nat → Prop}
    {v : Nat → Nat → Nat} (C : LocalComparison A q Pure v) (hq : 0 < q) (hOne : (1:K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0)
    (t : Nat) (ht : 0 < t) (hBad : ¬Pure t) (p : List Nat)
    (hpos : ∀ a ∈ p, 0 < a) (hPure : ∀ a ∈ p, Pure a) (c : K) :
    zeta A (p++[t]) ≠ scale c (li q (p++[t])) := by
  intro hr
  let I := p++[t]
  let F := fun d => powerSum A (d+1)
  let G := fun d => degreeFactor (K := K) q (d+1)
  let w := fun a d => v a (d+1)
  let u := fun a d => ellDegree q (d+1)*a
  let m := minChainOrder w I
  let D := max m I.length
  have hIpos : ∀ a ∈ I, 0 < a := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hpos a h
    · simpa only [List.mem_singleton.mp h] using ht
  have prof (s : List Nat) (hp : ∀ a ∈ s, 0 < a) :=
    cutoff_sequence_profile_with F w hOne hDomain s
      (fun a h d => C.order a (hp a h) (d+1))
      (fun a h b d hb => C.inc a (hp a h) (b+1) (d+1) (by omega))
  have gprof := cutoff_sequence_profile_with G u hOne hDomain I
    (fun a _ d => degreeFactor_order hOne hDomain q (d+1) a)
    (fun a ha b d hb => Nat.mul_lt_mul_of_pos_right (ellDegree_lt hq (Nat.succ_lt_succ hb)) (hIpos a ha))
  have hD : I.length ≤ D := Nat.le_max_right _ _
  have hP : p.length ≤ D := Nat.le_trans (by simp [I]) hD
  have hs := shifted_bounds C hOne hDomain t ht hBad p hpos hPure
  apply incompatible hDomain ((prof p hpos).after D hP) ((prof I hIpos).after D hD)
    (gprof.after D hD) hs.1 hs.2 (c := c)
  have shared : cutoff F D p = cutoff G D p :=
    cutoff_congr_of_letterwise F G p (fun a h d => C.pureEq a (hpos a h) (hPure a h) (d+1)) D
  intro j hj
  have hjD : j < D+1 := Nat.lt_succ_of_le (Nat.le_trans hj (Nat.le_max_left ..))
  have hstabζ : (cutoff (powerSum A) (D+1) I).coeff j = (zeta A I).coeff j := by
    cases p with
    | nil => exact zeta_coefficient_stable A [] ht hjD
    | cons a p => exact zeta_coefficient_stable A (p++[t]) (hpos a (by simp)) hjD
  have hstabL : (cutoff (degreeFactor q) (D+1) I).coeff j = (li (K := K) q I).coeff j := by
    cases p with
    | nil => exact li_coefficient_stable hq hOne hDomain [] ht hjD
    | cons a p => exact li_coefficient_stable hq hOne hDomain (p++[t]) (hpos a (by simp)) hjD
  have e : (zeta A I).coeff j = c * (li q I).coeff j := congrArg (fun f : Series K => f.coeff j) hr
  rw [← hstabζ, ← hstabL] at e
  unfold I at e
  rw [cutoff_split_last_zero (powerSum A) t (powerSum_zero A t),
    cutoff_split_last_zero (degreeFactor q) t (degreeFactor_zero q t)] at e
  change (cutoff F D p + cutoff F D I).coeff j = c*(cutoff G D p + cutoff G D I).coeff j at e
  rw [← shared] at e
  exact e

/-- From local power-sum data alone, proportionality at the same index is
equivalent to purity of every letter and scalar one. -/
theorem same_index_iff_of_local {A : Alphabet K} {q : Nat} {Pure : Nat → Prop}
    {v : Nat → Nat → Nat} (C : LocalComparison A q Pure v) (hq : 0 < q) (hOne : (1:K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (I : List Nat)
    (hpos : ∀ a ∈ I, 0 < a) (c : K) (hc : c ≠ 0) :
    zeta A I = scale c (li q I) ↔ (∀ a ∈ I, Pure a) ∧ c = 1 := by
  have hL := li_hasXOrder hq hOne hDomain I hpos
  constructor
  · intro h
    have pζ := cutoff_sequence_profile_with _ v hOne hDomain I
      (fun a ha => C.order a (hpos a ha)) (fun a ha => C.inc a (hpos a ha))
    let k := minChainOrder v I
    let D := max I.length (k+1)
    have hζ : HasXOrder (zeta A I) k := by
      apply transfer_order (pζ.after D (Nat.le_max_left ..))
      intro j hj
      have hD := Nat.lt_of_lt_of_le (by omega : j < k+1) (Nat.le_max_right I.length (k+1))
      cases I with
      | nil => rfl
      | cons a t => exact zeta_coefficient_stable A t (hpos a (by simp)) hD
    have hscaled : HasXOrder (scale c (li q I)) (minChainOrder (fun a d => ellDegree q d*a) I) := by
      refine ⟨fun n hn => ?_, hDomain _ _ hc hL.2⟩
      change c * (li q I).coeff n = 0
      rw [hL.1 _ hn, mul_zero]
    rw [← h] at hscaled
    have hPureP := (prefix_le_eq C hOne hDomain I hpos).2 (order_unique hζ hscaled)
    have hPure : ∀ a ∈ I, Pure a := by
      cases hr : I.reverse with
      | nil =>
        have hempty : I = [] := by simpa using congrArg List.reverse hr
        simp [hempty]
      | cons t rev =>
        have hI : I = rev.reverse ++ [t] := by simpa using congrArg List.reverse hr
        subst I
        have hp : ∀ a ∈ rev.reverse, Pure a := by simpa using hPureP
        have hppos : ∀ a ∈ rev.reverse, 0 < a := fun a ha => hpos a (List.mem_append_left _ ha)
        have htp : Pure t := by
          apply Classical.byContradiction
          intro hbad
          exact impure_terminal C hq hOne hDomain t (hpos t (by simp)) hbad rev.reverse hppos hp c h
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hp a ha
        · simpa only [List.mem_singleton.mp ha] using htp
    have he := zeta_eq_li_of_degreeFactors A q I (fun a ha => C.pureEq a (hpos a ha) (hPure a ha))
    rw [he] at h
    exact ⟨hPure, scalar_of_coeff hL.2 hDomain (congrArg (fun f : Series K => f.coeff _) h)⟩
  · rintro ⟨hp, rfl⟩
    rw [scale_one]
    exact zeta_eq_li_of_degreeFactors A q I (fun a ha => C.pureEq a (hpos a ha) (hp a ha))

/-- The p-free part of a positive weight is at most q. This factorization
form avoids choosing a valuation function. In the finite-field application,
p is the characteristic and q is its field cardinality. -/
def PureWeight (p q s : Nat) : Prop :=
  ∃ e b : Nat, 0 < b ∧ b ≤ q ∧ ¬p ∣ b ∧ s = p^e*b

theorem same_index_iff_pure_weights {A : Alphabet K} {p q : Nat}
    {v : Nat → Nat → Nat} (C : LocalComparison A q (PureWeight p q) v)
    (hq : 0 < q) (hOne : (1:K) ≠ 0)
    (hDomain : ∀ x y : K, x ≠ 0 → y ≠ 0 → x*y ≠ 0) (I : List Nat)
    (hpos : ∀ a ∈ I, 0 < a) (c : K) (hc : c ≠ 0) :
    zeta A I = scale c (li q I) ↔ (∀ a ∈ I, PureWeight p q a) ∧ c = 1 :=
  same_index_iff_of_local C hq hOne hDomain I hpos c hc

end MZV.Carlitz
