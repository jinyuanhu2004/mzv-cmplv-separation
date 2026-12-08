import Std

/-! Cyclic digit packets. Each list entry represents one available base-p digit
unit at the indicated position. Repetitions count separate units. -/
namespace MZV.Packets

def weight (p f j a : Nat) := p^((a+j)%f)

def total (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::xs => g a + total g xs

def small (p f j k a : Nat) := if (a+j)%f < k then weight p f j a else 0

private theorem phase_shift {f k : Nat} (hf : 0<f) (hk : k≤f) (a j : Nat) :
    (a+(j+(f-k)))%f =
      if (a+j)%f < k then (a+j)%f+(f-k) else (a+j)%f-k := by
  rw [← Nat.add_assoc, ← Nat.mod_add_mod]
  have hr := Nat.mod_lt (a+j) hf
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem shift_one {p f k : Nat} (hp : 1<p) (hf : 0<f) (hk : k≤f) (a j : Nat) :
    p^k * weight p f (j+(f-k)) a =
      weight p f j a + (p^f-1)*small p f j k a := by
  simp only [weight,small,phase_shift hf hk]
  split
  · rename_i hr
    rw [← Nat.pow_add, show k+((a+j)%f+(f-k)) = f+((a+j)%f) by omega,
      Nat.pow_add]
    have pos : 0<p^f := Nat.pow_pos (by omega)
    have h (n m : Nat) (hn : 0<n) : n*m=m+(n-1)*m := by
      conv => lhs; lhs; rw [show n=1+(n-1) by omega]
      rw [Nat.add_mul,Nat.one_mul]
    exact h _ _ pos
  · rename_i hr
    rw [← Nat.pow_add, show k+((a+j)%f-k)=(a+j)%f by omega,Nat.mul_zero,Nat.add_zero]

private theorem shift_total {p f k : Nat} (hp : 1<p) (hf : 0<f) (hk : k≤f)
    (xs : List Nat) (j : Nat) :
    p^k * total (weight p f (j+(f-k))) xs =
      total (weight p f j) xs + (p^f-1)*total (small p f j k) xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,Nat.mul_add,shift_one hp hf hk a j,ih]
    omega

theorem phase_mod (p f j : Nat) (xs : List Nat) :
    total (weight p f (j%f)) xs=total (weight p f j) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total,weight,Nat.add_mod_mod,ih,weight] at *

theorem least_phase (p : Nat) {f : Nat} (hf : 0<f) (xs : List Nat) :
    ∃ j<f, ∀ i, total (weight p f j) xs ≤ total (weight p f i) xs := by
  have finite (n : Nat) (hn : 0<n) : ∃ j<n, ∀ i<n,
      total (weight p f j) xs ≤ total (weight p f i) xs := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n=0
      · subst n
        refine ⟨0,by decide,?_⟩
        intro i hi
        rw [show i=0 by omega]
        exact Nat.le_refl _
      · obtain ⟨j,hj,hh⟩ := ih (by omega)
        by_cases le : total (weight p f j) xs ≤ total (weight p f n) xs
        · exact ⟨j,by omega,fun i hi => by
            by_cases ei : i=n
            · simpa [ei] using le
            · exact hh i (by omega)⟩
        · exact ⟨n,by omega,fun i hi => by
            by_cases ei : i=n
            · simp [ei]
            · exact Nat.le_trans (by omega : total (weight p f n) xs ≤ total (weight p f j) xs)
                (hh i (by omega))⟩
  obtain ⟨j,hj,hh⟩ := finite f hf
  exact ⟨j,hj,fun i => Nat.le_trans (hh (i%f) (Nat.mod_lt _ hf)) (Nat.le_of_eq (phase_mod p f i xs))⟩


theorem total_perm (g : Nat → Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    total g xs=total g ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [total,ih]
  | swap _ _ _ => simp only [total]; omega
  | trans _ _ ih ij => exact ih.trans ij

private theorem total_le {g h : Nat → Nat} (xs : List Nat) (le : ∀ a∈xs, g a ≤ h a) :
    total g xs ≤ total h xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    exact Nat.add_le_add (le a (by simp)) (ih (fun b hb => le b (by simp [hb])))

private theorem coverage (val index : Nat → Nat) (xs : List Nat)
    (sorted : xs.Pairwise (fun a b => index b ≤ index a))
    (noGap : ∀ a∈xs, val a ≤
      total (fun b => if index b < index a then val b else 0) xs + 1)
    (t : Nat) (ht : t ≤ total val xs) :
    ∃ ys, ys.Sublist xs ∧ total val ys=t := by
  induction xs generalizing t with
  | nil =>
    exact ⟨[],List.Sublist.refl _,Nat.le_zero.mp ht |>.symm⟩
  | cons a xs ih =>
    obtain ⟨largest,tail⟩ := List.pairwise_cons.mp sorted
    have tailGap (b : Nat) (hb : b∈xs) :
        val b ≤ total (fun c => if index c < index b then val c else 0) xs + 1 := by
      have h := noGap b (List.mem_cons_of_mem a hb)
      simpa only [total,if_neg (Nat.not_lt_of_ge (largest b hb)),Nat.zero_add] using h
    by_cases fits : t≤total val xs
    · obtain ⟨ys,hys,e⟩ := ih tail tailGap t fits
      exact ⟨ys,hys.cons a,e⟩
    · have bound := noGap a (List.mem_cons_self ..)
      simp only [total,Nat.lt_irrefl,if_false,Nat.zero_add] at bound
      have below := total_le xs (g := fun b => if index b < index a then val b else 0)
        (h := val) (fun b _ => by dsimp only; split <;> omega)
      have sumBound : t≤val a+total val xs := ht
      obtain ⟨ys,hys,e⟩ := ih tail tailGap (t-val a) (by omega)
      exact ⟨a::ys,hys.cons₂ a,by simp only [total,e];omega⟩

private theorem no_gaps_at_minimum {p f : Nat} (hp : 1<p) (hf : 0<f) (xs : List Nat)
    (j : Nat) (minV : ∀ i, total (weight p f j) xs ≤ total (weight p f i) xs)
    (large : p^f-1 ≤ total (weight p f j) xs) (k : Nat) (hk : k≤f) :
    p^k ≤ total (small p f j k) xs + 1 := by
  let V := total (weight p f j) xs
  let T := total (small p f j k) xs
  let e := p^f-1
  have h1 := Nat.mul_le_mul_left (p^k) (minV (j+(f-k)))
  rw [shift_total hp hf hk] at h1
  change p^k*V ≤ V+e*T at h1
  have pk : 0<p^k := Nat.pow_pos (by omega)
  have ef : 0<e := Nat.sub_pos_of_lt (by simpa using (Nat.pow_lt_pow_of_lt hp (show 0<f from hf)))
  have h2 : (p^k-1)*V ≤ e*T := by
    conv at h1 => lhs; lhs; rw [show p^k=1+(p^k-1) by omega]
    rw [Nat.add_mul,Nat.one_mul] at h1
    omega
  have h3 := Nat.le_trans (Nat.mul_le_mul_left (p^k-1) (show e≤V from large)) h2
  rw [Nat.mul_comm (p^k-1) e] at h3
  have h4 := Nat.le_of_mul_le_mul_left h3 ef
  omega

/-- If every cyclic valuation of a multiset of base-p digit units reaches
p^f−1, a nonempty submultiset has weight exactly p^f−1 in a minimal rotation. -/
theorem packet_at_minimum {p f : Nat} (hp : 1<p) (hf : 0<f) (xs : List Nat)
    (h : ∀ j, p^f-1 ≤ total (weight p f j) xs) :
    ∃ j ys, j<f ∧ ys.Sublist xs ∧ total (weight p f j) ys=p^f-1 := by
  obtain ⟨j,hj,minV⟩ := least_phase p hf xs
  let idx := fun a => (a+j)%f
  let val := weight p f j
  let cmp := fun a b => decide (idx b ≤ idx a)
  let ss := xs.mergeSort cmp
  have perm : ss.Perm xs := List.mergeSort_perm xs cmp
  have sorted : ss.Pairwise (fun a b => idx b ≤ idx a) := by
    have sc := List.sorted_mergeSort (le:=cmp)
      (fun a b c hab hbc => by simpa [cmp] using Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
      (fun a b => by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq];omega) xs
    simpa only [ss,cmp,decide_eq_true_eq] using sc
  have gap (a : Nat) (_ha : a∈ss) :
      val a ≤ total (fun b => if idx b<idx a then val b else 0) ss+1 := by
    rw [total_perm _ perm]
    exact no_gaps_at_minimum hp hf xs j minV (h j) (idx a) (Nat.le_of_lt (Nat.mod_lt _ hf))
  have target : p^f-1 ≤ total val ss := (total_perm _ perm).symm ▸ h j
  obtain ⟨ys,hys,heq⟩ := coverage val idx ss sorted gap _ target
  obtain ⟨zs,hz,zsub⟩ := List.exists_perm_sublist hys perm
  exact ⟨j,zs,hj,zsub,(total_perm _ hz).trans heq⟩


theorem rotated_dvd {p f j : Nat} (hp : 1<p) (hf : 0<f) (hj : j<f) (xs : List Nat) :
    p^f-1 ∣ total (weight p f j) xs ↔ p^f-1 ∣ total (weight p f 0) xs := by
  have transfer (start k : Nat) (hk : k≤f) (h : p^f-1 ∣ total (weight p f (start+(f-k))) xs) :
      p^f-1 ∣ total (weight p f start) xs := by
    have hh := Nat.dvd_mul_left_of_dvd h (p^k)
    rw [shift_total hp hf hk] at hh
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr hh
  constructor
  · intro hd
    exact transfer 0 (f-j) (by omega) (by simpa only [Nat.zero_add, show f-(f-j)=j by omega] using hd)
  · intro hd
    apply transfer j j (by omega)
    rw [show j+(f-j)=f by omega, ←phase_mod p f f, Nat.mod_self]
    exact hd

theorem raw_one {p f : Nat} (hp : 1<p) (hf : 0<f) (i : Nat) :
    ∃ c, p^i = weight p f 0 i + (p^f-1)*c := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases less : i<f
    · exact ⟨0,by simp [weight,Nat.mod_eq_of_lt less]⟩
    · obtain ⟨c,hc⟩ := ih (i-f) (by omega)
      have hmod : weight p f 0 (i-f) = weight p f 0 i := by
        simp only [weight,Nat.add_zero,Nat.mod_eq_sub_mod (show f≤i by omega)]
      rw [hmod] at hc
      refine ⟨p^(i-f)+c,?_⟩
      have base : 0<p^f := Nat.pow_pos (by omega)
      calc
        p^i = p^f * p^(i-f) := by rw [← Nat.pow_add,show f+(i-f)=i by omega]
        _ = (p^f-1)*p^(i-f)+p^(i-f) := by rw [←Nat.succ_mul,show (p^f-1).succ=p^f by omega]
        _ = weight p f 0 i + (p^f-1)*(p^(i-f)+c) := by rw [Nat.mul_add];omega

private theorem raw_total {p f : Nat} (hp : 1<p) (hf : 0<f) (xs : List Nat) :
    ∃ c, total (fun a => p^a) xs = total (weight p f 0) xs + (p^f-1)*c := by
  induction xs with
  | nil => exact ⟨0,by simp [total]⟩
  | cons a xs ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨n,hn⟩ := raw_one hp hf a
    refine ⟨n+c,?_⟩
    simp only [total,Nat.mul_add];omega

theorem raw_dvd {p f : Nat} (hp : 1<p) (hf : 0<f) (xs : List Nat) :
    p^f-1 ∣ total (fun a => p^a) xs ↔ p^f-1 ∣ total (weight p f 0) xs := by
  obtain ⟨c,hc⟩ := raw_total hp hf xs
  rw [hc]
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).symm

theorem total_pos {p f : Nat} (hp : 1<p) (j : Nat) {xs : List Nat} (hn : xs≠[]) :
    0<total (weight p f j) xs := by
  cases xs with
  | nil => contradiction
  | cons a xs => exact Nat.add_pos_left (Nat.pow_pos (by omega) : 0<p^((a+j)%f)) _

private theorem single_place (g : Nat → Nat) (xs : List Nat) (x : Nat) :
    total g xs = total g (xs.filter (fun a => decide (a≠x))) + xs.count x*g x := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    by_cases h : a=x
    · subst a
      simp [total,List.count_cons,Nat.add_mul,ih,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    · have h' : (a==x)=false := by simp [h]
      have h'' : (x==a)=false := by simp [Ne.symm h]
      simp [total,List.count_cons,h,h',h'',ih,Nat.add_assoc]

theorem total_append (g : Nat → Nat) (xs ys : List Nat) :
    total g (xs++ys)=total g xs + total g ys := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total,ih,Nat.add_assoc]

/-- Delete an entire digit position from the carry-free union of two
nonempty packets. A nonempty packet avoiding that position still exists.
All sums and divisibility in the conclusion use the original digit weights. -/
theorem packet_after_deletion {p f : Nat} (hp : 1<p) (hf : 0<f) (xs ys : List Nat)
    (nx : xs≠[]) (ny : ys≠[])
    (dx : p^f-1 ∣ total (fun a => p^a) xs) (dy : p^f-1 ∣ total (fun a => p^a) ys)
    (x : Nat) (carryFree : (xs++ys).count x < p) :
    ∃ zs, zs≠[] ∧ zs.Sublist ((xs++ys).filter (fun a => decide (a≠x))) ∧
      p^f-1 ∣ total (fun a => p^a) zs := by
  let rem := (xs++ys).filter (fun a => decide (a≠x))
  have lower (j : Nat) (zs : List Nat) (nz : zs≠[]) (dz : p^f-1 ∣ total (fun a => p^a) zs) :
      p^f-1 ≤ total (weight p f j) zs := by
    rw [←phase_mod p f j]
    exact Nat.le_of_dvd (total_pos hp _ nz)
      ((rotated_dvd hp hf (Nat.mod_lt _ hf) zs).mpr ((raw_dvd hp hf zs).mp dz))
  have survive (j : Nat) : p^f-1 ≤ total (weight p f j) rem := by
    have hx := lower j xs nx dx
    have hy := lower j ys ny dy
    have spl := single_place (weight p f j) (xs++ys) x
    rw [total_append] at spl
    have hw : weight p f j x ≤ p^(f-1) :=
      Nat.pow_le_pow_right (by omega) (by have := Nat.mod_lt (x+j) hf;omega)
    have hcost := Nat.mul_le_mul (show (xs++ys).count x ≤ p-1 by omega) hw
    have hpf : p^f=p^(f-1)*p := by rw [←Nat.pow_succ,show (f-1).succ=f by omega]
    have pp : 0<p^(f-1) := Nat.pow_pos (by omega)
    have eq : p^f=(p-1)*p^(f-1)+p^(f-1) := by
      rw [←Nat.succ_mul,show (p-1).succ=p by omega,hpf,Nat.mul_comm]
    dsimp only [rem]; omega
  obtain ⟨j,zs,hj,hsub,heq⟩ := packet_at_minimum hp hf rem survive
  refine ⟨zs,?_,hsub,(raw_dvd hp hf zs).mpr ((rotated_dvd hp hf hj zs).mp (heq ▸ Nat.dvd_refl _))⟩
  intro hempty
  have hgt : 1<p^f := by simpa using (Nat.pow_lt_pow_of_lt hp (show 0<f from hf))
  simp [hempty,total] at heq
  omega

end MZV.Packets
