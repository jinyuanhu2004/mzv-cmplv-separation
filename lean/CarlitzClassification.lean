import CarlitzComparison

/-! Classification of strict Eulerian Carlitz words from the numerical
consequences of the polynomial-gauge argument. All word shapes in the
conclusion are established by induction on the actual word. -/

namespace MZV.Carlitz

private theorem geometric_terminal_le (q b n : Nat) :
    q^n*b ≤ (geometric q b n).sum := by
  induction n generalizing b with
  | zero => simp [geometric]
  | succ n ih =>
    have h := ih (q*b)
    simp only [geometric, List.sum_cons, Nat.pow_succ, Nat.mul_assoc]
    omega

theorem family_terminal_le {p q i n : Nat} {E : List Nat} (hE : Family p q i n E) :
    (q-1)*(q^n*p^i) ≤ E.sum := by
  cases hE with
  | ordinary =>
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      geometric_terminal_le q ((q-1)*p^i) n
  | binary h =>
    subst q
    have hb := geometric_terminal_le 2 (p^i) n
    simp only [Nat.reduceSub, Nat.one_mul, List.sum_cons]
    omega

/-- The analytic inputs to the depth induction. In the extension inequality
the suffix is already classified by the induction hypothesis. The bounds
refer to the weight of the Eulerian word itself (empty gauge prefix). -/
structure FamilyDegreeBounds (p q : Nat) (Euler : List Nat → Prop) : Prop where
  suffix {a b : Nat} {xs : List Nat} :
    (∀ s∈a::b::xs, 0<s) → Euler (a::b::xs) → Euler (b::xs)
  singleton {a : Nat} : 0 < a → Euler [a] →
    ∃ j, q-1 ∣ a ∧ p^j ∣ a ∧ ¬ p^(j+1) ∣ a ∧ a ≤ q*p^j
  extension {i n a : Nat} {E : List Nat} :
    0 < a → Euler (a::E) → Family p q i n E →
    ∃ j, q-1 ∣ a ∧ p^j ∣ a ∧
      (a::E).sum ≤ q^(n+1)*p^i ∧
      (q-1)*(q^n*p^i)+1 ≤ q^(E.length+1)*p^j

theorem family_of_eulerian {p q f : Nat} (hp : 1 < p) (hq : 1 < q) (hqf : q = p^f)
    {Euler : List Nat → Prop} (bounds : FamilyDegreeBounds p q Euler)
    {E : List Nat} (hne : E ≠ []) (hpos : ∀ a ∈ E, 0 < a) (hE : Euler E) :
    ∃ i n, Family p q i n E := by
  induction E with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    have ha := hpos a (by simp)
    cases xs with
    | nil =>
      obtain ⟨j, he, hj, hex, hb⟩ := bounds.singleton ha hE
      have hh := singleton_head_of_bound (v := 0) hp hq hqf ha he hj hex (by simpa using hb)
      exact ⟨j, 0, by simpa [geometric, hh] using Family.ordinary (p:=p) (q:=q) (i:=j) (n:=0)⟩
    | cons b xs =>
      have htail := bounds.suffix hpos hE
      obtain ⟨i,n,ht⟩ := ih (by simp) (fun t hm => hpos t (by simp [hm])) htail
      obtain ⟨j,he,hj,h1,h3⟩ := bounds.extension ha hE ht
      rcases family_cons_of_bounds (v := 0) hp hq hqf ha ht he hj (by simp) h1 h3 with
        ⟨k,hk⟩ | ⟨_,hb⟩
      · exact ⟨k,n+1,hk⟩
      · exact ⟨i,n,hb⟩

end MZV.Carlitz
