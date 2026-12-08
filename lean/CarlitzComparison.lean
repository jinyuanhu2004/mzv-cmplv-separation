import CarlitzSeries
import PrefixPropagation

/-! # Arithmetic separation of classified Carlitz tails

Words in the main statement are written in the usual (head-first) order.
Internally we read them from the terminal entry, where their base-q moments
have the smallest place value. All comparisons are over natural numbers.
-/

namespace MZV.Carlitz

/-- Base-q moment when the terminal entry is read first. -/
def revMoment (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + q * revMoment q xs

/-- The two candidate shapes from the Eulerian classification, in reverse.
The second constructor is the repeated initial entry in the binary family.
The step constructor prepends the new terminal entry to the reversed word. -/
inductive Tail (q : Nat) : Nat → List Nat → Prop where
  | single (t : Nat) (ht : 0 < t) : Tail q t [t]
  | duplicate (t : Nat) (ht : 0 < t) (hq : q = 2) : Tail q t [t, t]
  | step {t : Nat} {xs : List Nat} (h : Tail q t xs) : Tail q (q*t) ((q*t)::xs)

private theorem tail_front {q t : Nat} {xs : List Nat} (hq : 1 < q)
    (h : Tail q t xs) : 0 < t ∧ ∃ rs, xs = t::rs := by
  induction h with
  | single t ht => exact ⟨ht, [], rfl⟩
  | duplicate t ht _ => exact ⟨ht, [t], rfl⟩
  | step _ ih => exact ⟨Nat.mul_pos (by omega) ih.1, _, rfl⟩

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

private theorem sum_reverse (xs : List Nat) : xs.reverse.sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sum_append, ih, Nat.add_comm]

private theorem grow {q z : Nat} (hq : 1 < q) (hz : 0 < z) : z < q*z := by
  simpa using Nat.mul_lt_mul_of_pos_right hq hz

/-- Splitting a positive coefficient into several positions strictly increases
the moment (an arbitrary common high-order prefix is allowed). -/
private theorem compress {q a : Nat} (hq : 1 < q) (ha : 0 < a)
    (xs U : List Nat) :
    revMoment q ((xs.sum + a)::U) ≤ revMoment q (xs ++ a::U) ∧
    (xs ≠ [] → revMoment q ((xs.sum + a)::U) < revMoment q (xs ++ a::U)) := by
  induction xs with
  | nil => simp [revMoment]
  | cons x xs ih =>
    have hpos : 0 < revMoment q ((xs.sum + a)::U) := by simp [revMoment]; omega
    have h := Nat.lt_of_lt_of_le (grow hq hpos) (Nat.mul_le_mul_left q ih.1)
    simp only [revMoment, List.sum_cons, List.cons_append] at h ⊢
    exact ⟨by omega, fun _ => by omega⟩

/-- Increasing the low-order digit while keeping total weight fixed strictly
decreases the moment of a two-digit word. -/
private theorem shifted {q a t b A : Nat} (hq : 1 < q) (hA : 0 < A)
    (ht : b < t) (xs U : List Nat) (hw : t + a = b + (xs.sum + A)) :
    revMoment q (t::a::U) < revMoment q (b::(xs ++ A::U)) := by
  have hsum : xs.sum + A = (t-b) + a := by omega
  have h := Nat.mul_le_mul_left q (compress hq hA xs U).1
  have hg := grow hq (show 0 < t-b by omega)
  rw [hsum] at h
  simp only [revMoment, Nat.mul_add] at h ⊢
  omega

private theorem same_front {q t a A : Nat} {xs ys U : List Nat} (hq : 1 < q)
    (hw : ((t::xs) ++ [a]).sum = ((t::ys) ++ [A]).sum)
    (hm : revMoment q ((t::xs) ++ a::U) = revMoment q ((t::ys) ++ A::U)) :
    (xs ++ [a]).sum = (ys ++ [A]).sum ∧
    revMoment q (xs ++ a::U) = revMoment q (ys ++ A::U) := by
  simp only [List.cons_append, List.sum_cons, revMoment] at hw hm
  exact ⟨by omega, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hm)⟩

private theorem single_long {q a A : Nat} (hq : 1 < q) (hA : 0 < A)
    {ys U : List Nat} (hne : ys ≠ []) (hw : [a].sum = (ys ++ [A]).sum)
    (hm : revMoment q (a::U) = revMoment q (ys ++ A::U)) : False := by
  simp [sum_append] at hw
  have h := (compress hq hA ys U).2 hne
  rw [← hw] at h
  omega

private theorem repeat_step {q t a A : Nat} (hq : 1 < q) (hA : 0 < A)
    {ys U : List Nat} (hy : Tail q t ys)
    (hw : ([q*t] ++ [a]).sum = (ys ++ [A]).sum)
    (hm : revMoment q ((q*t)::a::U) = revMoment q (ys ++ A::U)) : False := by
  obtain ⟨ht, rs, rfl⟩ := tail_front hq hy
  have h := shifted hq hA (grow hq ht) rs U (by simpa [sum_append] using hw)
  exact (Nat.ne_of_lt h) hm

/-- Weight and staircase moment distinguish the residual words, for actual
lists of arbitrary length, with any reattached common prefix. The terminal
entry is shared. The classification of the two tails is an explicit input. -/
theorem tail_separation_rev {q t : Nat} (hq : 1 < q)
    {xs ys : List Nat} (hx : Tail q t xs) (hy : Tail q t ys)
    {a A : Nat} (ha : 0 < a) (hA : 0 < A) (U : List Nat)
    (hw : (xs ++ [a]).sum = (ys ++ [A]).sum)
    (hm : revMoment q (xs ++ a::U) = revMoment q (ys ++ A::U)) :
    a = A ∧ xs = ys := by
  induction hx generalizing ys with
  | single t ht =>
    cases hy with
    | single => exact ⟨by simpa using hw, rfl⟩
    | duplicate =>
      obtain ⟨w,m⟩ := same_front hq hw hm
      exact False.elim (single_long hq hA (by simp) w m)
    | step h =>
      obtain ⟨w,m⟩ := same_front hq hw hm
      obtain ⟨_,rs,rfl⟩ := tail_front hq h
      exact False.elim (single_long hq hA (by simp) w m)
  | duplicate t ht htwo =>
    cases hy with
    | single =>
      obtain ⟨w,m⟩ := same_front hq hw hm
      exact False.elim (single_long hq ha (by simp) w.symm m.symm)
    | duplicate => exact ⟨by simpa using hw, rfl⟩
    | step h =>
      obtain ⟨w,m⟩ := same_front hq hw hm
      exact False.elim (repeat_step hq hA h w m)
  | @step t xs h ih =>
    generalize eq : q*t = term at hy
    cases hy with
    | single =>
      cases eq
      obtain ⟨w,m⟩ := same_front hq hw hm
      obtain ⟨_,rs,rfl⟩ := tail_front hq h
      exact False.elim (single_long hq ha (by simp) w.symm m.symm)
    | duplicate =>
      cases eq
      obtain ⟨w,m⟩ := same_front hq hw hm
      exact False.elim (repeat_step hq ha h w.symm m.symm)
    | @step t' ys' hy' =>
      have et : t = t' := Nat.eq_of_mul_eq_mul_left (by omega) eq
      subst t'
      obtain ⟨w,m⟩ := same_front hq hw hm
      obtain ⟨rfl,rfl⟩ := ih hy' w m
      exact ⟨rfl,rfl⟩

def moment (q : Nat) (I : List Nat) := revMoment q I.reverse

/-- Head-first form of the arithmetic conclusion of Proposition 3.3. -/
theorem classified_residuals {q t a A : Nat} (hq : 1 < q)
    {E F : List Nat} (hE : Tail q t E.reverse) (hF : Tail q t F.reverse)
    (ha : 0 < a) (hA : 0 < A) (U : List Nat)
    (hw : (a::E).sum = (A::F).sum)
    (hm : moment q (U ++ a::E) = moment q (U ++ A::F)) :
    a = A ∧ E = F := by
  have w : (E.reverse ++ [a]).sum = (F.reverse ++ [A]).sum := by
    simpa [Nat.add_comm, sum_append, sum_reverse] using hw
  have m : revMoment q (E.reverse ++ a::U.reverse) =
      revMoment q (F.reverse ++ A::U.reverse) := by
    simpa [moment, List.append_assoc] using hm
  obtain ⟨hh,ht⟩ := tail_separation_rev hq hE hF ha hA U.reverse w m
  exact ⟨hh, by simpa using congrArg List.reverse ht⟩


theorem moment_ne_empty_tail {q a b : Nat} (hq : 1 < q) (ha : 0 < a)
    (u E : List Nat) (hne : E ≠ []) (hw : (a::E).sum = b) :
    moment q (u ++ a::E) ≠ moment q (u ++ [b]) := by
  have hn : E.reverse ≠ [] := by simpa using hne
  have hb : E.reverse.sum + a = b := by simpa [sum_reverse, Nat.add_comm] using hw
  have h := (compress hq ha E.reverse u.reverse).2 hn
  rw [hb] at h
  simpa [moment, List.append_assoc] using (Nat.ne_of_lt h).symm

private theorem revMoment_append (q : Nat) (xs ys : List Nat) :
    revMoment q (xs ++ ys) = revMoment q xs + q^xs.length * revMoment q ys := by
  induction xs with
  | nil => simp [revMoment]
  | cons a xs ih =>
    simp only [List.cons_append, List.length_cons, revMoment, ih, Nat.mul_add, Nat.pow_succ]
    rw [Nat.mul_comm (q^xs.length) q, Nat.mul_assoc, Nat.add_assoc]

theorem moment_cons (q a : Nat) (xs : List Nat) :
    moment q (a::xs) = q^xs.length*a + moment q xs := by
  simp [moment, revMoment_append, revMoment, Nat.add_comm]

private theorem ellDegree_geom {q : Nat} (hq : 1 < q) (n : Nat) :
    q*q^n = q + (q-1)*ellDegree q n := by
  induction n with
  | zero => simp [ellDegree]
  | succ n ih =>
    have he : q-1+1 = q := by omega
    calc
      q*q^(n+1) = ((q-1)+1)*q^(n+1) := by rw [he]
      _ = (q-1)*q^(n+1) + q*q^n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (q^n) q]
      _ = q+(q-1)*ellDegree q (n+1) := by
        rw [ih, ellDegree, Nat.mul_add]; omega

/-- The staircase identity q M(I) = q wt(I) + (q−1) V(I). -/
theorem moment_weight_order {q : Nat} (hq : 1 < q) (I : List Nat) :
    q*moment q I = q*I.sum + (q-1)*Thakur.minChainOrder (fun a d => ellDegree q d * a) I := by
  induction I with
  | nil => simp [moment, revMoment, Thakur.minChainOrder]
  | cons a xs ih =>
    simp only [moment_cons, List.sum_cons, Thakur.minChainOrder, Nat.mul_add]
    rw [← Nat.mul_assoc q (q^xs.length) a, ellDegree_geom hq, Nat.add_mul, ih,
      Nat.mul_assoc (q-1) (ellDegree q xs.length) a]
    omega

theorem moment_eq_of_weight_order {q : Nat} (hq : 1 < q) (I J : List Nat)
    (hw : I.sum = J.sum) (hv : Thakur.minChainOrder (fun a d => ellDegree q d*a) I =
      Thakur.minChainOrder (fun a d => ellDegree q d*a) J) : moment q I = moment q J := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
  rw [moment_weight_order hq I, moment_weight_order hq J, hw, hv]


/-- Adjacent powers of p turn the strict lower weight bound into divisibility. -/
private theorem scale_dvd {p q f i j : Nat} (hp : 1 < p) (hq : 1 < q) (hqf : q = p^f)
    (hs : (q-1)*p^i < q*q*p^j) : p^i ∣ q*p^j := by
  have hij : i ≤ f+j := by
    apply Nat.le_of_not_gt
    intro ht
    have h1 := Nat.pow_le_pow_right (by omega : 0 < p) (show f+j+1 ≤ i by omega)
    rw [Nat.pow_succ, Nat.pow_add, ← hqf] at h1
    have he : q ≤ (q-1)*p := by
      have hh := Nat.mul_le_mul_left (q-1) (show 2 ≤ p by omega)
      omega
    have h2 := Nat.mul_le_mul_right (q*p^j) he
    have h3 := Nat.mul_le_mul_left (q-1) h1
    have h4 : q*q*p^j ≤ (q-1)*p^i := calc
      _ = q*(q*p^j) := Nat.mul_assoc _ _ _
      _ ≤ ((q-1)*p)*(q*p^j) := h2
      _ = (q-1)*((q*p^j)*p) := by ac_rfl
      _ ≤ _ := h3
    omega
  rw [hqf, ← Nat.pow_add]
  exact Nat.pow_dvd_pow p hij

theorem scale_coprime {p q f : Nat} (hq : 1 < q) (hqf : q = p^f) (j : Nat) :
    Nat.gcd (q-1) (p^j) = 1 := by
  have hpq : p ∣ q := by
    cases f with
    | zero => simp_all
    | succ f => rw [hqf, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have hg : Nat.gcd (q-1) q = 1 := by
    conv => lhs; rhs; rw [show q = (q-1)+1 by omega]
    simp
  apply Nat.gcd_pow_right_of_gcd_eq_one
  have h := Nat.gcd_dvd_gcd_of_dvd_right (q-1) hpq
  rw [hg] at h
  exact Nat.dvd_one.mp h

/-- The two numerical bounds on a new head force exactly the geometric
extension or the extra binary extension, where the prefix weight v vanishes.
Here n is the number of steps from the initial to the terminal scale. -/
theorem classified_head_of_bounds {p q f i j a v w n : Nat}
    (hp : 1 < p) (hq : 1 < q) (hqf : q = p^f) (ha : 0 < a)
    (he : q-1 ∣ a) (hpdiv : p^j ∣ a) (hsize : v+a ≤ p^i)
    (hlower : (q-1)*(q^n*p^i) < w) (hupper : w ≤ q^(n+2)*p^j) :
    q*a = (q-1)*p^i ∨ (q = 2 ∧ a = p^i ∧ v = 0) := by
  have hscale : (q-1)*p^i < q*q*p^j := by
    apply Nat.lt_of_mul_lt_mul_left (a := q^n)
    calc
      _ = (q-1)*(q^n*p^i) := by ac_rfl
      _ < w := hlower
      _ ≤ q^(n+2)*p^j := hupper
      _ = _ := by rw [Nat.pow_add, Nat.pow_two]; ac_rfl
  obtain ⟨k,hk⟩ := scale_dvd hp hq hqf hscale
  obtain ⟨b,hb⟩ := hpdiv
  have hdiv : q-1 ∣ b := by
    rw [hb] at he
    rw [← Nat.gcd_eq_left_iff_dvd, Nat.gcd_mul_right_right_of_gcd_eq_one (scale_coprime hq hqf j)] at he
    exact Nat.gcd_eq_left_iff_dvd.mp he
  obtain ⟨c,hc⟩ := hdiv
  have hm : q*a = p^i*((q-1)*(k*c)) := calc
    _ = (q*p^j)*((q-1)*c) := by rw [hb, hc]; ac_rfl
    _ = _ := by rw [hk]; ac_rfl
  have hi : 0 < p^i := Nat.pow_pos (by omega)
  have hmpos : 0 < q*a := Nat.mul_pos (by omega) ha
  have hcoef : 0 < k*c := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hm
    omega
  have hcoef' : (q-1)*(k*c) ≤ q := by
    apply Nat.le_of_mul_le_mul_left (c := p^i) _ hi
    rw [← hm, Nat.mul_comm (p^i) q]
    exact Nat.mul_le_mul_left _ (by omega)
  by_cases h1 : k*c = 1
  · left
    simpa [h1, Nat.mul_comm] using hm
  · have h2 := Nat.mul_le_mul_left (q-1) (show 2 ≤ k*c by omega)
    have hq2 : q = 2 := by omega
    rw [hq2] at hcoef' hm
    simp only [Nat.reduceSub, Nat.one_mul] at hcoef' hm
    have hkc : k*c=2 := by omega
    rw [hkc, Nat.mul_comm (p^i)] at hm
    have hae := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hm
    exact Or.inr ⟨hq2, hae, by omega⟩


/-- Depth one uses the exact p-power dividing a, including in the binary case. -/
theorem singleton_head_of_bound {p q f j a v : Nat}
    (hp : 1 < p) (hq : 1 < q) (hqf : q = p^f) (ha : 0 < a)
    (he : q-1 ∣ a) (hpdiv : p^j ∣ a) (hexact : ¬ p^(j+1) ∣ a)
    (hbound : v+a ≤ q*p^j) : a = (q-1)*p^j := by
  obtain ⟨b,hb⟩ := hpdiv
  have hdiv : q-1 ∣ b := by
    rw [hb, ← Nat.gcd_eq_left_iff_dvd, Nat.gcd_mul_right_right_of_gcd_eq_one
      (scale_coprime hq hqf j)] at he
    exact Nat.gcd_eq_left_iff_dvd.mp he
  obtain ⟨c,hc⟩ := hdiv
  have hpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hc
    simp [hc] at hb
    omega
  have hcoef : (q-1)*c ≤ q := by
    apply Nat.le_of_mul_le_mul_left (c := p^j) _ (Nat.pow_pos (by omega))
    rw [← hc, ← hb, Nat.mul_comm (p^j) q]
    omega
  have h1 : c = 1 := by
    apply Classical.byContradiction
    intro hn
    have h2 := Nat.mul_le_mul_left (q-1) (show 2 ≤ c by omega)
    have hq2 : q=2 := by omega
    rw [hq2] at hcoef hc
    simp only [Nat.reduceSub, Nat.one_mul] at hcoef hc
    have hpq : p ∣ q := by
      cases f with
      | zero => simp_all
      | succ f => rw [hqf, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have hple := Nat.le_of_dvd (by omega : 0 < q) hpq
    have eb : b=p := by omega
    apply hexact
    rw [Nat.pow_succ, hb, eb]
    exact Nat.dvd_refl _
  rw [hb, hc, h1, Nat.mul_one, Nat.mul_comm]

/-- n+1 geometric entries, in ordinary head-first order. -/
def geometric (q : Nat) (b : Nat) : Nat → List Nat
  | 0 => [b]
  | n+1 => b :: geometric q (q*b) n

private theorem geometric_snoc (q b n : Nat) :
    geometric q b (n+1) = geometric q b n ++ [q^(n+1)*b] := by
  induction n generalizing b with
  | zero => simp [geometric, Nat.pow_one]
  | succ n ih =>
    change b::geometric q (q*b) (n+1) =
      (b::geometric q (q*b) n) ++ [q^(n+1+1)*b]
    rw [ih (q*b), Nat.pow_succ q (n+1), Nat.mul_assoc]
    rfl

theorem geometric_tail {q b : Nat} (hb : 0 < b) (n : Nat) :
    Tail q (q^n*b) (geometric q b n).reverse := by
  induction n with
  | zero => simpa [geometric] using Tail.single (q := q) b hb
  | succ n ih =>
    rw [geometric_snoc]
    simpa [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Tail.step ih

theorem binary_tail {b : Nat} (hb : 0 < b) (n : Nat) :
    Tail 2 (2^n*b) (b :: geometric 2 b n).reverse := by
  induction n with
  | zero => simpa [geometric] using Tail.duplicate (q := 2) b hb rfl
  | succ n ih =>
    rw [geometric_snoc, ← List.cons_append]
    simpa [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Tail.step ih

theorem geometric_weight {q : Nat} (hq : 1 < q) (h n : Nat) :
    (geometric q ((q-1)*h) n).sum + h = q^(n+1)*h := by
  induction n with
  | zero =>
    have := Nat.add_mul (q-1) 1 h
    rw [show q-1+1=q by omega, Nat.one_mul] at this
    simpa [geometric] using this.symm
  | succ n ih =>
    rw [geometric_snoc, sum_append]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    calc
      _ = q^(n+1)*((q-1)*h)+((geometric q ((q-1)*h) n).sum+h) := by omega
      _ = (q-1)*(q^(n+1)*h) + (q^(n+1)*h) := by rw [ih]; ac_rfl
      _ = ((q-1)+1)*(q^(n+1)*h) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [show q-1+1=q by omega, Nat.pow_succ q (n+1)]; ac_rfl

theorem binary_weight (h n : Nat) :
    (h :: geometric 2 h n).sum = 2^(n+1)*h := by
  simpa [Nat.add_comm] using geometric_weight (q := 2) (by decide) h n


/-- The exact prime-power families, parameterized by their first scale p^i
and by the number n of geometric steps. -/
inductive Family (p q i n : Nat) : List Nat → Prop where
  | ordinary : Family p q i n (geometric q ((q-1)*p^i) n)
  | binary (hq : q = 2) : Family p q i n (p^i :: geometric 2 (p^i) n)

theorem family_tail {p q i n : Nat} {E : List Nat} (hp : 0 < p) (hq : 1 < q)
    (hE : Family p q i n E) :
    Tail q (q^n*((q-1)*p^i)) E.reverse := by
  cases hE with
  | ordinary => exact geometric_tail (Nat.mul_pos (by omega) (Nat.pow_pos hp)) n
  | binary h => subst q; simpa using binary_tail (Nat.pow_pos hp : 0 < p^i) n

private theorem geometric_length (q b n : Nat) : (geometric q b n).length = n+1 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [geometric,ih]

/-- Inductive classification step directly in the head-first index. Both
the possible shapes and the first-scale prime-power restriction are preserved
under the degree bounds. The binary family cannot be extended further. -/
theorem family_cons_of_bounds {p q f i j a v w n : Nat} {E : List Nat}
    (hp : 1 < p) (hq : 1 < q) (hqf : q = p^f) (ha : 0 < a)
    (hE : Family p q i n E) (he : q-1 ∣ a) (hpdiv : p^j ∣ a)
    (hw : w = v+a+E.sum) (hfirst : w ≤ q^(n+1)*p^i)
    (hsecond : (q-1)*(q^n*p^i)+1 ≤ q^(E.length+1)*p^j) :
    (∃ k, Family p q k (n+1) (a::E)) ∨ (v = 0 ∧ Family p q i n (a::E)) := by
  cases hE with
  | binary h =>
    rw [h, ← binary_weight (p^i) n] at hfirst
    omega
  | ordinary =>
    have hsum := geometric_weight hq (p^i) n
    have ha' : v+a ≤ p^i := by omega
    rw [geometric_length] at hsecond
    rcases classified_head_of_bounds hp hq hqf ha he hpdiv ha' (Nat.lt_succ_self _) hsecond with hg | ⟨hb,heq,hv⟩
    · left
      have hcop : Nat.gcd q (q-1) = 1 := by
        conv => lhs; lhs; rw [show q = (q-1)+1 by omega]
        simp
      have hd : q ∣ p^i := by
        apply Nat.gcd_eq_left_iff_dvd.mp
        rw [← Nat.gcd_mul_right_right_of_gcd_eq_one (k := p^i) hcop, ← hg]
        exact Nat.gcd_eq_left_iff_dvd.mpr (Nat.dvd_mul_right _ _)
      have hf : f ≤ i := by
        have hle := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < p)) hd
        by_cases h : f ≤ i
        · exact h
        · have hh := Nat.pow_lt_pow_of_lt hp (show i < f by omega)
          omega
      have hpow : p^i = q*p^(i-f) := by
        rw [hqf, ← Nat.pow_add, show f+(i-f) = i by omega]
      have hhead : a=(q-1)*p^(i-f) := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
        rw [hg, hpow]; ac_rfl
      refine ⟨i-f, ?_⟩
      have hx := Family.ordinary (p := p) (q := q) (i := i-f) (n := n+1)
      rw [← hhead] at hx
      simpa only [geometric, hg] using hx
    · right
      refine ⟨hv, ?_⟩
      rw [hb, heq]
      simpa using (Family.binary (p := p) (i := i) (n := n) rfl)

end MZV.Carlitz
