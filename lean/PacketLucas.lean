import PacketCoefficientSeries

/-! Lucas' nonvanishing criterion for the signed negative binomial row, via
the elementary Frobenius congruence (1+x)^p=1+x^p. -/
namespace MZV.PacketCoefficients

open Thakur CutoffRing Carlitz Packets
variable {K : Type u} [CutoffRing K]

def natScalar : Nat → K
  | 0 => 0
  | n+1 => natScalar n + 1

/-- The exact characteristic, expressed in the ring's own operations. -/
structure HasCharacteristic (p : Nat) (K : Type u) [CutoffRing K] : Prop where
  vanishes : natScalar (K := K) p = 0
  lower : ∀ n, 0<n → n<p → natScalar (K := K) n ≠ 0

private theorem smul_succ (n : Nat) (x : K) : natScalar (n+1)*x=natScalar n*x+x := by
  rw [natScalar, add_mul, mul_comm (1:K), mul_one]

private abbrev X (p : Nat) : Series K := monomial p 1
private abbrev U : Series K := 1+X 1
def positiveBinom (r k : Nat) : K := (seriesPow (U : Series K) r).coeff k

private theorem unit_mul (p : Nat) (f : Series K) (k : Nat) :
    ((1+X p)*f).coeff k = f.coeff k + (if p≤k then f.coeff (k-p) else 0) := by
  rw [add_mul, mul_comm (1:Series K), mul_one]
  change _ + (X p*f).coeff k = _
  rw [monomial_mul_coeff, mul_comm (1:K), mul_one]

theorem pos_zero (n : Nat) : positiveBinom (K := K) n 0=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (U*seriesPow (U : Series K) n).coeff 0 = _
    rw [unit_mul, if_neg (by decide), add_zero]; exact ih

theorem pos_pascal (n j : Nat) :
    positiveBinom (K := K) (n+1) (j+1) = positiveBinom n (j+1) + positiveBinom n j := by
  unfold positiveBinom
  rw [seriesPow, unit_mul, if_pos (by omega), show j+1-1=j by omega]

theorem pos_top (n : Nat) :
    positiveBinom (K := K) n n = 1 ∧ ∀ j, n<j → positiveBinom (K := K) n j = 0 := by
  induction n with
  | zero =>
    refine ⟨rfl,fun j hj => ?_⟩
    change (if j=0 then (1:K) else 0)=0
    rw [if_neg (by omega)]
  | succ n ih =>
    constructor
    · rw [pos_pascal, ih.2 _ (by omega), ih.1, zero_add]
    · intro j hj
      cases j with
      | zero => omega
      | succ j => rw [pos_pascal, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]

private theorem derivative (n j : Nat) :
    natScalar (j+1)*positiveBinom (K := K) (n+1) (j+1) =
      natScalar (n+1)*positiveBinom n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rw [(pos_top 1).1, pos_zero]
    | succ j =>
      rw [(pos_top 1).2 _ (by omega), (pos_top 0).2 _ (by omega), mul_zero, mul_zero]
  | succ n ih =>
    rw [pos_pascal (n+1) j, mul_add, ih j]
    cases j with
    | zero =>
      rw [pos_zero, pos_zero, mul_one, smul_succ, mul_one, natScalar, zero_add, mul_one]
      rfl
    | succ j =>
      rw [smul_succ (j+1), ih j, ← add_assoc, ← mul_add, ← pos_pascal, ← smul_succ]

theorem pos_small {p : Nat} (ch : HasCharacteristic p K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {r j : Nat} (hr : r<p) (hj : j≤r) :
    positiveBinom (K := K) r j ≠ 0 := by
  induction r generalizing j with
  | zero =>
    have h : j=0 := by omega
    subst j
    exact hOne
  | succ r ih =>
    cases j with
    | zero => rw [pos_zero]; exact hOne
    | succ j =>
      intro hz
      have e := derivative (K := K) r j
      rw [hz, mul_zero] at e
      exact hd _ _ (ch.lower _ (by omega) hr) (ih (by omega) (by omega)) e.symm

theorem pos_at_prime {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {j : Nat} (hj : 0<j) (hjp : j<p) :
    positiveBinom (K := K) p j = 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  change p=r+1 at hr
  change j=k+1 at hk
  have e := derivative (K := K) r k
  rw [← hr, ← hk, ch.vanishes, zero_mul] at e
  apply Classical.byContradiction
  exact fun hz => hd _ _ (ch.lower j hj hjp) hz e

theorem prime_power_linear {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) :
    seriesPow (U : Series K) p = 1+X p := by
  apply Series.ext
  funext j
  change positiveBinom p j = (if j=0 then (1:K) else 0) + (if j=p then 1 else 0)
  by_cases h : j=0
  · subst j; rw [pos_zero, if_pos rfl, if_neg (by omega), add_zero]
  by_cases h' : j=p
  · subst j; rw [(pos_top p).1, if_neg h, if_pos rfl, zero_add]
  rw [if_neg h, if_neg h', zero_add]
  by_cases hl : j<p
  · exact pos_at_prime hp ch hd (by omega) hl
  · exact (pos_top p).2 _ (by omega)

private def negRow (s : Nat) : Series K := ⟨fun k => negBinom s k⟩

private theorem unit_negrow (s : Nat) : U * negRow (K := K) (s+1) = negRow s := by
  apply Series.ext
  funext k
  rw [unit_mul]
  cases k with
  | zero => simp [negRow,binom_zero,add_zero]
  | succ k =>
    rw [if_pos (by omega), show k+1-1=k by omega]
    exact pascal _ _

private theorem negrow_zero : negRow (K := K) 0 = 1 := by
  apply Series.ext
  funext n
  simp [negRow, negBinom]
  rfl

private theorem pow_add (f : Series K) (i j : Nat) : seriesPow f (i+j)=seriesPow f i*seriesPow f j := by
  induction i with
  | zero => simp only [Nat.zero_add, seriesPow, mul_comm (1:Series K), mul_one]
  | succ i ih => rw [Nat.succ_add, seriesPow, ih, seriesPow, mul_assoc]

private theorem slide (r s : Nat) :
    seriesPow (U : Series K) r * negRow (s+r) = negRow s := by
  induction r with
  | zero => rw [seriesPow, Nat.add_zero, mul_comm (1:Series K), mul_one]
  | succ r ih =>
    rw [seriesPow, mul_comm U, mul_assoc, Nat.add_succ, unit_negrow, ih]

private def dilated (p s : Nat) : Series K :=
  ⟨fun n => if n%p=0 then negBinom s (n/p) else 0⟩

private theorem unit_dilated {p : Nat} (hp : 1<p) (s : Nat) :
    (1+X p)*dilated (K := K) p (s+1) = dilated p s := by
  apply Series.ext
  funext n
  rw [unit_mul]
  by_cases hn : n<p
  · rw [if_neg (by omega), add_zero]
    simp only [dilated, Nat.div_eq_of_lt hn, binom_zero]
  · let k := n/p
    let j := n%p
    have hn' : n=j+p*k := (Nat.mod_add_div ..).symm
    have hpos : 0<k := Nat.div_pos (by omega) (by omega)
    have hk : p*(k-1)+p=p*k := by rw [← Nat.mul_succ, show (k-1).succ=k by omega]
    have hshift : n-p = j+p*(k-1) := by omega
    have hj : j<p := Nat.mod_lt _ (by omega)
    have hd : (n-p)/p=k-1 := by rw [hshift, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have hm : (n-p)%p=j := by rw [hshift,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    rw [if_pos (by omega)]
    change (if j=0 then negBinom (s+1) k else 0) +
      (if (n-p)%p=0 then negBinom (s+1) ((n-p)/p) else 0) = if j=0 then negBinom s k else (0:K)
    rw [hd,hm]
    by_cases he : j=0
    · simp only [if_pos he]
      have h := pascal (K := K) s (k-1)
      rwa [Nat.sub_add_cancel (by omega)] at h
    · simp only [if_neg he, add_zero]

private theorem dilated_zero {p : Nat} : dilated (K := K) p 0=1 := by
  apply Series.ext
  funext n
  change (if n%p=0 then negBinom 0 (n/p) else 0) = (if n=0 then (1:K) else 0)
  rw [negBinom]
  by_cases hn : n=0
  · subst n; simp
  rw [if_neg hn]
  by_cases h : n%p=0
  · rw [if_pos h, if_neg (by
      intro he
      have e := Nat.mod_add_div n p
      rw [h, he, Nat.mul_zero, Nat.add_zero] at e
      exact hn e.symm)]
  · rw [if_neg h]

private theorem dilated_eq {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (s : Nat) :
    negRow (K := K) (p*s) = dilated p s := by
  induction s with
  | zero => rw [Nat.mul_zero, negrow_zero, dilated_zero]
  | succ s ih =>
    let F : Series K := seriesPow U p
    have hinv : F*negRow p=1 := by
      simpa only [Nat.zero_add, negrow_zero] using (slide (K := K) p 0)
    have ha : F*negRow (p*(s+1))=dilated p s := by
      rw [Nat.mul_succ, slide, ih]
    have hb : F*dilated p (s+1)=dilated p s := by
      dsimp [F]; rw [prime_power_linear hp ch hd, unit_dilated hp]
    have e := congrArg (fun x => negRow p * x) (ha.trans hb.symm)
    dsimp only at e
    rw [← mul_assoc, ← mul_assoc, mul_comm _ F, hinv, mul_comm (1:Series K),
      mul_one, mul_comm (1:Series K), mul_one] at e
    exact e

private theorem finite_zero (m : Nat) (f : Fin m → K) (h : ∀ j, f j=0) : sumBelow m f=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumBelow, h, ih _ (fun j => h j.succ), add_zero]

theorem finite_lone (m : Nat) (f : Fin m → K) (i : Fin m)
    (h : ∀ j, j≠i → f j=0) : sumBelow m f=f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h; rw [sumBelow, finite_zero m _ (fun j => h j.succ (Fin.succ_ne_zero _)), add_zero]
    · intro h
      rw [sumBelow, h 0 (Ne.symm (Fin.succ_ne_zero _)), zero_add]
      exact ih _ j (fun k hk => h _ (fun he => hk (Fin.succ_inj.mp he)))

private theorem coefficient_residue {p A r : Nat} (hp : 1<p) (hr : r<p) (n : Nat) :
    (seriesPow (U : Series K) r*dilated p A).coeff n =
      positiveBinom r (n%p) * negBinom A (n/p) := by
  let j : Fin (n+1) := ⟨n%p, Nat.lt_succ_of_le (Nat.mod_le ..)⟩
  let f := fun i : Fin (n+1) => positiveBinom (K := K) r i.val * (dilated (K := K) p A).coeff (n-i.val)
  change sumBelow (n+1) f = _
  rw [finite_lone _ f j (by
    intro i hi
    by_cases h : r<i.val
    · unfold f; rw [(pos_top r).2 _ h, zero_mul]
    · have hne : i.val≠n%p := fun e => hi (Fin.ext e)
      have hmod : (n-i.val)%p ≠ 0 := by
        intro hz
        have hsum := Nat.mod_add_div (n-i.val) p
        rw [hz, Nat.zero_add] at hsum
        have hin : i.val≤n := by omega
        have he : n=i.val+p*((n-i.val)/p) := by omega
        apply hne
        conv => rhs; rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i.val<p)]
      change _ * (if (n-i.val)%p=0 then _ else (0:K)) = 0
      rw [if_neg hmod, mul_zero])]
  have hsum := Nat.mod_add_div n p
  have he : n-n%p = p*(n/p) := by omega
  change _ * (if (n-n%p)%p=0 then negBinom A ((n-n%p)/p) else 0) = _
  rw [he, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ (by omega)]

/-- Lucas factorization by the first base-p digit, including the sign
incorporated in the negative binomial row. -/
theorem negBinom_digit {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {a : Nat} (ha : 0<a) (n : Nat) :
    negBinom (K := K) a n = positiveBinom (p-1-((a-1)%p)) (n%p) *
      negBinom ((a-1)/p+1) (n/p) := by
  let A := (a-1)/p+1
  let r := p-1-((a-1)%p)
  have hm := Nat.mod_lt (a-1) (by omega : 0<p)
  have hrp : r<p := by dsimp [r]; omega
  have hsum := Nat.mod_add_div (a-1) p
  have e : a+r=p*A := by dsimp [r,A]; rw [Nat.mul_succ]; omega
  have h := slide (K := K) r a
  rw [e, dilated_eq hp ch hd] at h
  change (negRow (K := K) a).coeff n = _
  rw [← h, coefficient_residue hp hrp]

/-- A signed negative binomial coefficient is nonzero precisely when adding
its lower index to a−1 produces no carry in base p. -/
theorem negative_lucas {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {a : Nat} (ha : 0<a) (n : Nat) :
    negBinom (K := K) a n ≠ 0 ↔ ∀ i, digit p (a-1) i + digit p n i < p := by
  by_cases h0 : n=0
  · subst n
    rw [binom_zero]
    exact ⟨fun _ i => by simpa [digit] using Nat.mod_lt ((a-1)/p^i) (by omega : 0<p), fun _ => hOne⟩
  let r := p-1-((a-1)%p)
  let A := (a-1)/p+1
  have hA : 0<A := Nat.zero_lt_succ _
  have hlt : n/p<n := Nat.div_lt_self (by omega) hp
  have htail := negative_lucas hp ch hOne hd hA (n/p)
  have hm := Nat.mod_lt (a-1) (by omega : 0<p)
  have hr : r<p := by dsimp [r]; omega
  have hex : positiveBinom (K := K) r (n%p) ≠ 0 ↔ (a-1)%p+n%p<p := by
    constructor
    · intro h
      by_cases hle : n%p ≤ r
      · dsimp [r] at hle; omega
      · exact False.elim (h ((pos_top r).2 _ (by omega)))
    · intro h
      exact pos_small ch hOne hd hr (by dsimp [r]; omega)
  rw [negBinom_digit hp ch hd ha]
  change positiveBinom r (n%p)*negBinom (K := K) A (n/p) ≠ 0 ↔ _
  have hpred : A-1=(a-1)/p := by simp [A]
  constructor
  · intro h i
    have hleft : positiveBinom (K := K) r (n%p) ≠ 0 := by intro z; apply h; rw [z,zero_mul]
    have hright : negBinom (K := K) A (n/p) ≠ 0 := by intro z; apply h; rw [z,mul_zero]
    cases i with
    | zero => simpa [digit] using hex.mp hleft
    | succ i =>
      rw [next_digit,next_digit,← hpred]
      exact htail.mp hright i
  · intro h
    apply hd
    · apply hex.mpr; simpa [digit] using h 0
    · apply htail.mpr
      intro i
      rw [hpred, ← next_digit, ← next_digit]
      exact h (i+1)
termination_by n
decreasing_by exact hlt

end MZV.PacketCoefficients
