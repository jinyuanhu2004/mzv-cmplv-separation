import BinaryFrobenius

/-! Finite binary digit expansion of monic power sums. -/
namespace MZV.BinaryGrowth

open Thakur CutoffRing Carlitz Thakur.Binary
abbrev B := Fin 2
abbrev S := Series B

def sumOver {α R : Type} [Zero R] [Add R] (xs : List α) (f : α → R) : R :=
  xs.foldr (fun x v => f x + v) 0

theorem sum_congr {α R : Type} [CutoffRing R] (xs : List α) (f g : α → R)
    (h : ∀ x ∈ xs, f x=g x) : sumOver xs f = sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumOver xs f = g x + sumOver xs g
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sum_append {α R : Type} [CutoffRing R] (x y : List α) (f : α → R) :
    sumOver (x++y) f = sumOver x f + sumOver y f := by
  induction x with
  | nil => exact (zero_add _).symm
  | cons a x ih =>
    change f a + sumOver (x++y) f = (f a + sumOver x f) + sumOver y f
    rw [ih, add_assoc]

theorem sum_map {α β R : Type} [Zero R] [Add R] (x : List α) (g : α → β) (f : β → R) :
    sumOver (x.map g) f = sumOver x (fun i => f (g i)) := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (fun r => f (g a) + r) ih

theorem sum_flat {α β R : Type} [CutoffRing R] (x : List α) (g : α → List β) (f : β → R) :
    sumOver (x.flatMap g) f = sumOver x (fun i => sumOver (g i) f) := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.flatMap_cons, sum_append, ih]; rfl

theorem sum_zero {α R : Type} [CutoffRing R] (xs : List α) : sumOver xs (fun _ => (0:R))=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (congrArg (fun r : R => 0+r) ih).trans (zero_add _)

theorem sum_add {α R : Type} [CutoffRing R] (xs : List α) (f g : α → R) :
    sumOver xs (fun i => f i+g i) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => exact (add_zero (0:R)).symm
  | cons a xs ih =>
    change (f a+g a) + sumOver xs _ = (f a+sumOver xs f)+(g a+sumOver xs g)
    rw [ih, add_assoc, ← add_assoc (g a), add_comm (g a) (sumOver xs f), add_assoc, ← add_assoc]

theorem sum_swap {α β R : Type} [CutoffRing R] (xs : List α) (ys : List β) (f : α → β → R) :
    sumOver xs (fun x => sumOver ys (f x)) = sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (sum_zero ys).symm
  | cons a xs ih =>
    change sumOver ys (f a) + sumOver xs _ = sumOver ys (fun y => f a y + sumOver xs (fun x => f x y))
    rw [sum_add, ih]

theorem mul_sum {α R : Type} [CutoffRing R] (z : R) (xs : List α) (f : α → R) :
    z*sumOver xs f = sumOver xs (fun i => z*f i) := by
  induction xs with
  | nil => exact mul_zero _
  | cons a xs ih =>
    change z*(f a+sumOver xs f) = z*f a+sumOver xs _
    rw [mul_add, ih]

theorem sum_coeff {α : Type} (xs : List α) (f : α → S) (n : Nat) :
    (sumOver xs f).coeff n = sumOver xs (fun i => (f i).coeff n) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (fun r => (f a).coeff n + r) ih

theorem monomial_mul (i j : Nat) (a b : B) :
    monomial i a * monomial j b = monomial (i+j) (a*b) := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change (if i≤n then a*(if n-i=j then b else 0) else 0) = if n=i+j then a*b else 0
  by_cases h : n=i+j
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h' : i≤n
    · rw [if_pos h', if_neg (by omega), mul_zero]
    · rw [if_neg h']

theorem sum_monomial {α : Type} (xs : List α) (n : Nat) (f : α → B) :
    sumOver xs (fun i => monomial n (f i)) = monomial n (sumOver xs f) := by
  apply Series.ext
  funext k
  rw [sum_coeff]
  by_cases h : k=n
  · subst k; simp [monomial]
  · simp only [monomial, if_neg h, sum_zero]

def bitValue (a : List B) : Nat → B
  | 0 => 1
  | n+1 => a[n]?.getD 0

def labelProd (a : List B) : List Nat → B
  | [] => 1
  | l::ls => bitValue a l * labelProd a ls

def cost : List Nat → List Nat → Nat
  | w::ws,l::ls => w*l + cost ws ls
  | _,_ => 0

def Covers (d : Nat) (ls : List Nat) : Prop := ∀ i, 0<i → i≤d → i∈ls

noncomputable local instance (d : Nat) (ls : List Nat) : Decidable (Covers d ls) := Classical.propDecidable _

def configs (d : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range (d+1)).flatMap (fun j => (configs d m).map (j :: ·))

theorem mem_configs (d m : Nat) (ls : List Nat) :
    ls ∈ configs d m ↔ ls.length=m ∧ ∀ j ∈ ls, j≤d := by
  induction m generalizing ls with
  | zero =>
    cases ls <;> simp [configs]
  | succ m ih =>
    cases ls with
    | nil => simp [configs]
    | cons a ls =>
      constructor
      · intro h
        obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp h
        obtain ⟨ys,hy,he⟩ := List.mem_map.mp hm
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        have hh := (ih _).mp hy
        exact ⟨by simp [hh.1], fun i hi => (List.mem_cons.mp hi).elim
          (fun e => e ▸ Nat.le_of_lt_succ (List.mem_range.mp hk)) (hh.2 i)⟩
      · rintro ⟨hl, hv⟩
        apply List.mem_flatMap.mpr
        refine ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le (hv a (by simp))), ?_⟩
        apply List.mem_map.mpr
        exact ⟨ls, (ih _).mpr ⟨by simpa using hl, fun i hi => hv i (by simp [hi])⟩, rfl⟩

theorem configs_nodup (d m : Nat) : (configs d m).Nodup := by
  induction m with
  | zero => simp [configs]
  | succ m ih =>
    change List.Pairwise (·≠·) ((List.range (d+1)).flatMap _)
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      apply List.pairwise_map.mpr
      exact ih.imp (fun h e => h (List.cons.inj e).2)
    · apply (List.nodup_range (n := d+1)).imp
      intro i j h a ha b hb he
      obtain ⟨as,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hb
      exact h (List.cons.inj he).1

def digitDen (a : List B) (w : Nat) : S :=
  sumOver (List.range (a.length+1)) (fun i => monomial (w*i) (bitValue a i))

def digitProduct (a : List B) : List Nat → S
  | [] => 1
  | w::ws => digitDen a w * digitProduct a ws

theorem digit_expansion (a : List B) (ws : List Nat) :
    digitProduct a ws = sumOver (configs a.length ws.length)
      (fun ls => monomial (cost ws ls) (labelProd a ls)) := by
  induction ws with
  | nil =>
    change 1 = monomial 0 (1:B) + 0
    rw [add_zero]
    rfl
  | cons w ws ih =>
    change digitDen a w * digitProduct a ws = sumOver ((List.range (a.length+1)).flatMap _) _
    rw [ih, sum_flat, mul_comm, digitDen, mul_sum]
    apply sum_congr
    intro l _
    rw [sum_map, mul_comm, mul_sum]
    apply sum_congr
    intro ls _
    exact monomial_mul _ _ _ _

private theorem prod_head (a : List B) (c : B) (ls : List Nat) :
    labelProd (c::a) ls = (if 1 ∈ ls then c else 1) * labelProd a (ls.map Nat.pred) := by
  induction ls with
  | nil => exact (mul_one _).symm
  | cons j ls ih =>
    cases j with
    | zero =>
      change 1 * labelProd (c::a) ls = (if 1 ∈ 0::ls then c else 1) * (1 * labelProd a (ls.map Nat.pred))
      simpa only [List.mem_cons, Nat.one_ne_zero, false_or, mul_comm (1:B), mul_one] using ih
    | succ j =>
      cases j with
      | zero =>
        change c * labelProd (c::a) ls = (if 1 ∈ 1::ls then c else 1) * (1 * labelProd a (ls.map Nat.pred))
        rw [if_pos (by simp), ih, mul_comm (1:B), mul_one, ← mul_assoc]
        by_cases h : 1 ∈ ls
        · rw [if_pos h, (by decide : ∀ u:B, u*u=u) c]
        · rw [if_neg h, mul_one]
      | succ j =>
        change bitValue a (j+1) * labelProd (c::a) ls =
          (if 1 ∈ (j+2)::ls then c else 1) * (bitValue a (j+1) * labelProd a (ls.map Nat.pred))
        have hi : (1∈(j+2)::ls) ↔ 1∈ls := by simp
        simp only [hi]
        rw [ih, ← mul_assoc, ← mul_assoc,
          mul_comm (bitValue a (j+1))]

private theorem mem_pred_labels (ls : List Nat) (n : Nat) (hn : 0<n) :
    n ∈ ls.map Nat.pred ↔ n+1 ∈ ls := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    rw [Nat.pred_eq_sub_one] at he
    have ej : j=n+1 := by omega
    simpa [ej] using hj
  · intro h
    exact List.mem_map.mpr ⟨n+1,h,rfl⟩

private theorem covers_succ (ls : List Nat) (d : Nat) :
    Covers (d+1) ls ↔ 1∈ls ∧ Covers d (ls.map Nat.pred) := by
  constructor
  · intro h
    exact ⟨h 1 (by omega) (by omega), fun i hi hd => (mem_pred_labels ls i hi).mpr (h _ (by omega) (by omega))⟩
  · rintro ⟨h,hh⟩ i hi hd
    by_cases he : i=1
    · simpa [he] using h
    · have hp : 0 < i-1 := by omega
      have hm := (mem_pred_labels ls (i-1) hp).mp (hh _ hp (by omega))
      simpa only [show i-1+1=i by omega] using hm

theorem sum_monic_labels (d : Nat) (ls : List Nat) (hb : ∀ j ∈ ls, j ≤ d) :
    sumOver (monics alphabet d) (fun a => labelProd a ls) = (if _ : Covers d ls then 1 else 0 : B) := by
  classical
  induction d generalizing ls with
  | zero =>
    have one : labelProd [] ls = 1 := by
      induction ls with
      | nil => rfl
      | cons i ls ih =>
        have he := hb i (by simp)
        have e : i=0 := by omega
        subst i
        change 1*labelProd [] ls = _
        rw [ih (fun j hj => hb j (by simp [hj])), mul_one]
    change labelProd [] ls + 0 = _
    rw [one, add_zero, dif_pos (by intro i hi hd; omega)]
  | succ d ih =>
    have hv : ∀ j ∈ ls.map Nat.pred, j ≤ d := by
      intro j hj
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hj
      have hb' := hb i hi
      rw [Nat.pred_eq_sub_one] at he
      omega
    let T := sumOver (monics alphabet d) (fun a => labelProd a (ls.map Nat.pred))
    have hsum (c : B) : sumOver (monics alphabet d) (fun a => labelProd (c::a) ls) =
        (if 1∈ls then c else 1)*T := by
      rw [mul_sum]
      apply sum_congr
      intro a _
      exact prod_head a c ls
    rw [monics, sum_flat]
    change sumOver ((monics alphabet d).map (List.cons 0)) (fun a => labelProd a ls) +
      (sumOver ((monics alphabet d).map (List.cons 1)) (fun a => labelProd a ls) + 0) = _
    rw [add_zero, sum_map, sum_map, hsum, hsum]
    by_cases h1 : 1∈ls
    · rw [if_pos h1, if_pos h1, zero_mul, zero_add, mul_comm (1:B), mul_one]
      change sumOver (monics alphabet d) (fun a => labelProd a (ls.map Nat.pred)) = _
      rw [ih _ hv]
      by_cases h : Covers d (ls.map Nat.pred)
      · rw [dif_pos h, dif_pos ((covers_succ ls d).mpr ⟨h1,h⟩)]
      · rw [dif_neg h, dif_neg (fun he => h ((covers_succ ls d).mp he).2)]
    · rw [if_neg h1, if_neg h1, dif_neg (fun he => h1 ((covers_succ ls d).mp he).1)]
      exact (by decide : ∀ c:B, c+c=0) _

/-- Sum after binary coefficient-cube evaluation. A digit assignment survives
exactly when it uses every positive label at least once. -/
theorem expand_monic_sum (d : Nat) (ws : List Nat) :
    sumOver (monics alphabet d) (fun a => digitProduct a ws) =
    sumOver (configs d ws.length) (fun ls => monomial (cost ws ls) (if _ : Covers d ls then 1 else 0 : B)) := by
  classical
  have e : sumOver (monics alphabet d) (fun a => digitProduct a ws) =
      sumOver (monics alphabet d) (fun a => sumOver (configs d ws.length)
        (fun ls => monomial (cost ws ls) (labelProd a ls))) := by
    apply sum_congr
    intro a ha
    simpa only [(mem_monics alphabet d a).mp ha] using digit_expansion a ws
  rw [e, sum_swap]
  apply sum_congr
  intro ls hl
  rw [sum_monomial, sum_monic_labels d ls ((mem_configs d _ ls).mp hl).2]

end MZV.BinaryGrowth
