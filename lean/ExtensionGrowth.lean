import PrimeGrowth

/-! An exchange in an extension field preserves divisibility by q−1 when the
two exponents have the same residue modulo f. The row weights below are the
actual weights of the negative-power expansion, namely 1,2,...,d.
See J. Sheats, J. Number Theory 71 (1998), §4 (tau-monotonicity). -/
namespace MZV.ExtensionGrowth

open Packets GeneralGrowth PacketCoefficients

def RowsFeasible (p q N : Nat) (rows : List (List Nat)) : Prop :=
  (∀ r∈rows, packet p q r) ∧ ∀ i, rows.flatten.count i ≤ digit p N i

private theorem load_rows {p N : Nat} (hp : 1<p) (rows : List (List Nat))
    (cap : ∀ i, rows.flatten.count i ≤ digit p N i) (i : Nat) :
    digitLoad p i (rows.map (raw p))=rows.flatten.count i := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hc (j : Nat) := cap j
    simp only [List.flatten_cons,List.count_append] at hc
    have hf : fits p 1 row := by
      intro j
      have hh := hc j
      have bound : digit p N j<p := Nat.mod_lt _ (by omega)
      simpa [digit] using (by omega : row.count j<p)
    have hr : digit p (raw p row) i=row.count i := by
      simpa [digit] using raw_digits hp 1 row hf i
    simp only [List.map_cons,digitLoad,List.flatten_cons,List.count_append,hr]
    congr 1
    exact ih (fun j => Nat.le_trans (Nat.le_add_left ..) (hc j))

theorem rows_to_parts {p q N : Nat} (hp : 1<p) (rows : List (List Nat))
    (h : RowsFeasible p q N rows) : FiniteFeasible p q N (rows.map (raw p)) := by
  induction rows with
  | nil => exact ⟨by simp [parts],by simp [digitLoad]⟩
  | cons r rows ih =>
    obtain ⟨hr,hdiv⟩ := h.1 r (by simp)
    have hcount (i : Nat) := h.2 i
    simp only [List.flatten_cons,List.count_append] at hcount
    have tf : RowsFeasible p q N rows :=
      ⟨fun l hl => h.1 l (by simp [hl]),fun i => Nat.le_trans (Nat.le_add_left ..) (hcount i)⟩
    have ht := ih tf
    have hf : fits p 1 r := by
      intro i
      have hh := hcount i
      have hd : digit p N i < p := Nat.mod_lt _ (by omega)
      simp only [Nat.sub_self,digit,Nat.zero_div,Nat.zero_mod,Nat.zero_add]
      omega
    have hd (i : Nat) : digit p (raw p r) i=r.count i := by
      simpa [digit] using raw_digits hp 1 r hf i
    have hpos : 0 < raw p r := by
      cases r with
      | nil => exact False.elim (hr rfl)
      | cons a as => exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.le_add_right ..)
    refine ⟨?_,?_⟩
    · intro k hk
      obtain hk|hk := List.mem_cons.mp hk
      · exact hk ▸ ⟨hpos,hdiv⟩
      · exact ht.1 k hk
    · intro i
      change digit p (raw p r) i+digitLoad p i (rows.map (raw p)) ≤ digit p N i
      rw [hd]
      rw [load_rows hp rows tf.2 i]
      exact hcount i

private theorem offset_append (j : Nat) (as bs : List Nat) :
    offsetCost j (as++bs)=offsetCost j as + offsetCost (j+as.length) bs := by
  induction as generalizing j with
  | nil => simp [offsetCost]
  | cons a as ih => simp only [List.cons_append,offsetCost,ih,List.length_cons]; rw [show j+1+as.length=j+(as.length+1) by omega]; omega

private theorem two_cost_lt {p x y i j : Nat} (hp : 1<p) (hxy : x<y) (hij : i<j)
    (a b : Nat) :
    i*(p^y+a)+j*(p^x+b) < i*(p^x+a)+j*(p^y+b) := by
  have hh : p^x<p^y := Nat.pow_lt_pow_of_lt hp hxy
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hh)
  have hult : 0<u := by omega
  have h := Nat.mul_lt_mul_of_pos_right hij hult
  conv => rw [hu]
  simp only [Nat.mul_add] at *
  omega

private theorem packet_swap {p f x y : Nat} (hp : 1<p) (hf : 0<f)
    (xy : x%f=y%f) (xs : List Nat) :
    packet p (p^f) (x::xs) ↔ packet p (p^f) (y::xs) := by
  have eq : total (weight p f 0) (x::xs)=total (weight p f 0) (y::xs) := by
    simp [total,weight,xy]
  simp only [packet,List.cons_ne_nil,ne_eq,not_false_eq_true,true_and,raw]
  rw [raw_dvd hp hf,raw_dvd hp hf,eq]

/-- In an optimal allocation the more costly row uses the smaller digit of
a given residue class. Rows between the two selected ones may be arbitrary. -/
theorem exchange_inverted_rows {p f N x y : Nat} (hp : 1<p) (hf : 0<f)
    (xy : x<y) (res : x%f=y%f) (before mid after : List (List Nat)) (a b : List Nat)
    (valid : RowsFeasible p (p^f) N (before++(x::a)::(mid++(y::b)::after))) :
    RowsFeasible p (p^f) N (before++(y::a)::(mid++(x::b)::after)) ∧
    offsetCost 0 ((before++(y::a)::(mid++(x::b)::after)).map (raw p)) <
      offsetCost 0 ((before++(x::a)::(mid++(y::b)::after)).map (raw p)) := by
  constructor
  · constructor
    · intro row mem
      simp only [List.mem_append,List.mem_cons] at mem
      rcases mem with h|h|h|h|h
      · exact valid.1 row (by simp [h])
      · subst row; exact (packet_swap hp hf res a).mp (valid.1 _ (by simp))
      · exact valid.1 row (by simp [h])
      · subst row; exact (packet_swap hp hf res b).mpr (valid.1 _ (by simp))
      · exact valid.1 row (by simp [h])
    · intro k
      have h := valid.2 k
      simp only [List.flatten_append,List.flatten_cons,List.count_append,List.count_cons] at h ⊢
      omega
  · simp only [List.map_append,List.map_cons,offset_append,List.length_map,offsetCost,Nat.zero_add]
    have h := two_cost_lt hp xy
      (show before.length+1 < before.length+1+mid.length+1 by omega) (raw p a) (raw p b)
    change _ < _ at h
    change _ + (_*(p^y+raw p a)+(_+(_*(p^x+raw p b)+_))) <
      _ + (_*(p^x+raw p a)+(_+(_*(p^y+raw p b)+_)))
    omega

/-- Smaller unused digits of the same residue take precedence over larger
ones anywhere in a minimizing allocation. -/
theorem exchange_unused {p f N x y : Nat} (hp : 1<p) (hf : 0<f)
    (xy : x<y) (res : x%f=y%f) (before after : List (List Nat)) (a : List Nat)
    (valid : RowsFeasible p (p^f) N (before++(y::a)::after))
    (spare : (before++(y::a)::after).flatten.count x < digit p N x) :
    RowsFeasible p (p^f) N (before++(x::a)::after) ∧
    offsetCost 0 ((before++(x::a)::after).map (raw p)) <
      offsetCost 0 ((before++(y::a)::after).map (raw p)) := by
  constructor
  · constructor
    · intro row mem
      simp only [List.mem_append,List.mem_cons] at mem
      rcases mem with h|h|h
      · exact valid.1 row (by simp [h])
      · subst row; exact (packet_swap hp hf res a).mpr (valid.1 _ (by simp))
      · exact valid.1 row (by simp [h])
    · intro k
      have h := valid.2 k
      simp only [List.flatten_append,List.flatten_cons,List.count_append,List.count_cons] at h spare ⊢
      by_cases h1 : x=k <;> by_cases h2 : y=k <;> simp_all <;> omega
  · simp only [List.map_append,List.map_cons,offset_append,List.length_map,offsetCost,Nat.zero_add]
    have lt : p^x+raw p a < p^y+raw p a := by
      have hh := Nat.pow_lt_pow_of_lt hp xy; omega
    have h := Nat.mul_lt_mul_of_pos_left lt (show 0<before.length+1 by omega)
    change _ + (_*(p^x+raw p a) + _) < _+ (_*(p^y+raw p a) + _)
    omega

theorem parts_to_rows {p q N : Nat} (hp : 1<p) (ks : List Nat) (h : FiniteFeasible p q N ks) :
    ∃ (rows : List (List Nat)), rows.map (raw p)=ks ∧ RowsFeasible p q N rows := by
  suffices repr : ∀ (ns : List Nat), parts q ns →
      ∃ (rows : List (List Nat)), rows.map (raw p)=ns ∧ (∀ r∈rows, packet p q r) ∧
        ∀ i, rows.flatten.count i=digitLoad p i ns by
    obtain ⟨rows,hm,hp',hc⟩ := repr ks h.1
    exact ⟨rows,hm,hp',fun i => (hc i) ▸ h.2 i⟩
  intro ns
  induction ns with
  | nil => exact fun _ => ⟨[],rfl,by simp,by simp [digitLoad]⟩
  | cons k ks ih =>
    intro good
    obtain ⟨hpos,hd⟩ := good k (by simp)
    obtain ⟨xs,hx,hc⟩ := digit_list hp k
    obtain ⟨rows,hr,hv,hh⟩ := ih (fun j hj => good j (by simp [hj]))
    refine ⟨xs::rows,by simp [hx,hr],?_,?_⟩
    · intro r mr
      rcases List.mem_cons.mp mr with he|he
      · subst r
        refine ⟨?_,hx ▸ hd⟩
        intro emp
        subst xs
        simp [raw,total] at hx
        omega
      · exact hv r he
    · intro i; simp [List.count_append,digitLoad,hc,hh]

end MZV.ExtensionGrowth
