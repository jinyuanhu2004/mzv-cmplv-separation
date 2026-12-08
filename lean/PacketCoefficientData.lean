import PacketLucas
import FieldMoments

namespace MZV.PacketCoefficients

open Thakur CutoffRing Carlitz Packets FieldMoments
variable {K : Type u} [CutoffRing K]

def fs {α : Type v} (f : α → K) : List α → K
  | [] => 0
  | a::xs => f a + fs f xs

theorem fs_eq {α : Type v} (xs : List α) (f g : α → K) (h : ∀ a ∈ xs, f a=g a) :
    fs f xs=fs g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [fs,fs,h a (by simp),ih (fun a ha => h a (by simp [ha]))]

theorem fs_map {α : Type v} {β : Type w} (xs : List α) (f : β → K) (g : α → β) :
    fs f (xs.map g)=fs (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (f (g a)+·) ih

theorem fs_append {α : Type v} (xs ys : List α) (f : α → K) :
    fs f (xs++ys) = fs f xs+fs f ys := by
  induction xs with
  | nil => exact (zero_add _).symm
  | cons a xs ih => simp only [List.cons_append, fs, ih, add_assoc]

theorem fs_flat {α : Type v} {β : Type w} (xs : List α) (g : α → List β) (f : β → K) :
    fs f (xs.flatMap g) = fs (fun a => fs f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,fs_append,ih,fs]

theorem fs_mul {α : Type v} (xs : List α) (z : K) (f : α → K) :
    fs (fun a => z*f a) xs = z*fs f xs := by
  induction xs with
  | nil => exact (mul_zero _).symm
  | cons a xs ih => simp only [fs,ih,mul_add]

theorem fs_pow (xs : List K) (k : Nat) :
    fs (fun a => scalarPow a k) xs = fieldSum (fun a => powK a k) xs := by
  have h (a : K) (j : Nat) : scalarPow a j=powK a j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (a*·) ih
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [fs,fieldSum,h,ih]

private theorem fs_diagonal {α : Type v} (xs : List α) (f : α → Nat → Nat → K) (n : Nat) :
    fs (fun a => diagonal (f a) n) xs = diagonal (fun k l => fs (fun a => f a k l) xs) n := by
  induction xs with
  | nil => exact (diagonal_zero _).symm
  | cons a xs ih =>
    change diagonal (f a) n + fs _ xs = diagonal (fun k l => f a k l + fs _ xs) n
    rw [ih, diagonal_add]

theorem sum_monic (A : Alphabet K) (d s n : Nat) :
    (powerSum A d s).coeff (d*s+n) =
      fs (fun a : List K => (seriesPow ⟨inverseCoeff a⟩ s).coeff n) (monics A d) := by
  have h (xs : List (List K)) (hL : ∀ a∈xs,a.length=d) :
      (seriesSum (xs.map (fun a => reciprocalPower a s))).coeff (d*s+n) =
      fs (fun a : List K => (seriesPow ⟨inverseCoeff a⟩ s).coeff n) xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (reciprocalPower a s).coeff (d*s+n) +
        (seriesSum (xs.map (fun a => reciprocalPower a s))).coeff (d*s+n) = _ + fs _ xs
      rw [ih (fun a ha => hL a (by simp [ha]))]
      simp [reciprocalPower,hL a (by simp),Nat.add_sub_cancel_left]
  exact h _ (fun a ha => (mem_monics A d a).mp ha)

omit [CutoffRing K] in
private theorem monics_one (A : Alphabet K) : monics A 1=A.elems.map (fun b => [b]) := by
  simp only [monics,List.map_cons,List.map_nil]
  induction A.elems with
  | nil => rfl
  | cons a xs ih => exact congrArg ([a]::·) ih

private theorem diag_zero_second (s : Nat) (b : K) (n : Nat) :
    diagonal (term s b 0) n = negBinom s n * scalarPow b n := by
  have h (k : Nat) : term s b 0 k 0=negBinom s k*scalarPow b k := by
    simp [term, binom_zero, scalarPow, mul_comm (1:K), mul_one]
  cases n with
  | zero => exact h 0
  | succ n =>
    cases n with
    | zero => exact h 1
    | succ n =>
      rw [diagonal,h]
      have e : diagonal (fun k l => term s b 0 k (l+1)) n=0 := by
        calc _ = diagonal (fun _ _ => (0:K)) n := by
               apply diagonal_congr
               intro k l _
               simp only [term, scalarPow, zero_mul, mul_zero]
          _ = _ := diagonal_zero n
      rw [e, add_zero]

private theorem linear_inverse_power (b : K) (s n : Nat) :
    (seriesPow ⟨inverseCoeff [b]⟩ s).coeff n = negBinom s n*scalarPow b n := by
  have hd : denominator [b]=denominator [b,(0:K)] := by
    apply Series.ext
    funext k
    cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k => cases k <;> rfl
  have e : (⟨inverseCoeff [b]⟩ : Series K) = ⟨inverseCoeff [b,0]⟩ := by
    have h := denominator_mul_inverse [b]
    rw [hd] at h
    calc _ = (⟨inverseCoeff [b]⟩ : Series K) * (denominator [b,0] * ⟨inverseCoeff [b,0]⟩) := by
           rw [denominator_mul_inverse, mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm _ (denominator _), h, mul_comm (1:Series K), mul_one]
  rw [e, quadratic_inverse_power]
  exact diag_zero_second _ _ _

/-- Exact degree-one coefficient, including its finite-field moment. -/
theorem one_coefficient (A : Alphabet K) (s k : Nat) :
    (powerSum A 1 s).coeff (s+k) = negBinom s k * moment A k := by
  have h := sum_monic A 1 s k
  rw [Nat.one_mul, monics_one, fs_map] at h
  rw [h]
  change fs _ A.elems = _ * fieldSum _ A.elems
  simp only [linear_inverse_power]
  rw [fs_mul, fs_pow]

/-- Exact normalized degree-two coefficient. The term indexed by (k,l)
contributes in degree k+2l, with independent moments for its two variables. -/
theorem two_coefficient (A : Alphabet K) (s n : Nat) :
    (powerSum A 2 s).coeff (2*s+n) =
      diagonal (fun k l => (negBinom s l * negBinom (s+l) k) * (moment A k * moment A l)) n := by
  rw [sum_monic]
  change fs _ (A.elems.flatMap (fun b => (monics A 1).map (List.cons b))) = _
  rw [fs_flat,monics_one]
  have hs (b : K) : fs (fun a : List K => (seriesPow ⟨inverseCoeff a⟩ s).coeff n)
      ((A.elems.map (fun c => [c])).map (List.cons b)) =
      diagonal (fun k l => fs (fun c => term s b c k l) A.elems) n := by
    rw [fs_map,fs_map,← fs_diagonal]
    apply fs_eq
    intro c _
    rw [quadratic_inverse_power]
    rfl
  simp only [hs]
  rw [fs_diagonal]
  apply diagonal_congr
  intro k l _
  let F : K := negBinom s l * negBinom (s+l) k
  have hh (b : K) : fs (fun c => term s b c k l) A.elems = F * (scalarPow b k * moment A l) := by
    calc _ = fs (fun c => (F * scalarPow b k)*scalarPow c l) A.elems := by
           apply fs_eq; intro c _; exact (mul_assoc ..).symm
      _ = _ := by rw [fs_mul, fs_pow, mul_assoc]; rfl
  simp only [hh]
  rw [fs_mul]
  have he : fs (fun b => scalarPow b k * moment A l) A.elems = moment A k * moment A l := by
    simp only [mul_comm _ (moment A l),fs_mul,fs_pow]
    rfl
  rw [he]

theorem diagonal_nonzero {f : Nat → Nat → K} (n : Nat) (hn : diagonal f n ≠ 0) :
    ∃ k l, k+2*l=n ∧ f k l≠0 := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    cases n with
    | zero => exact ⟨0,0,rfl,hn⟩
    | succ n => cases n with
      | zero => exact ⟨1,0,rfl,hn⟩
      | succ n =>
        by_cases h : f (n+2) 0=0
        · have ht : diagonal (fun k l => f k (l+1)) n ≠ 0 := by
            intro hz; apply hn; rw [diagonal,h,hz,add_zero]
          obtain ⟨k,l,he,hne⟩ := ih n (by omega) ht
          exact ⟨k,l+1,by omega,hne⟩
        · exact ⟨n+2,0,by omega,h⟩

private theorem raw_zeros (p n : Nat) : raw p (List.replicate n 0)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change p^0 + raw p (List.replicate n 0) = _
    rw [Nat.pow_zero, ih, Nat.add_comm]

private theorem raw_succs (p : Nat) (xs : List Nat) : raw p (xs.map Nat.succ) = p*raw p xs := by
  induction xs with
  | nil => exact (Nat.mul_zero _).symm
  | cons x xs ih =>
    change p^(x+1)+raw p (xs.map Nat.succ)=p*(p^x+raw p xs)
    rw [Nat.pow_succ',ih,Nat.mul_add]

private theorem count_succs (xs : List Nat) (i : Nat) :
    (xs.map Nat.succ).count (i+1)=xs.count i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=i <;> simp [List.count_cons, h, ih]

theorem digit_list {p : Nat} (hp : 1<p) (n : Nat) :
    ∃ xs : List Nat, raw p xs=n ∧ ∀ i, xs.count i=digit p n i := by
  by_cases z : n=0
  · subst n; exact ⟨[],rfl,by simp [digit]⟩
  obtain ⟨ys,hy,hc⟩ := digit_list hp (n/p)
  refine ⟨List.replicate (n%p) 0 ++ ys.map Nat.succ, ?_, ?_⟩
  · rw [raw_join,raw_zeros,raw_succs,hy,Nat.mod_add_div]
  · intro i
    rw [List.count_append]
    cases i with
    | zero =>
      have hz : (ys.map Nat.succ).count 0=0 := List.count_eq_zero.mpr (by simp)
      rw [List.count_replicate_self,hz,Nat.add_zero]
      simp [digit]
    | succ i =>
      rw [next_digit, List.count_replicate, count_succs,hc]
      simp
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hp

private theorem raw_pos {p : Nat} (hp : 1<p) {xs : List Nat} (h : xs≠[]) : 0<raw p xs := by
  cases xs with
  | nil => contradiction
  | cons i xs => exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.le_add_right _ _)

private theorem count_eq_digit_of_fits {p a : Nat} (hp : 1<p) {xs : List Nat} (h : fits p a xs) (i : Nat) :
    xs.count i = digit p (raw p xs) i := by
  have hu : fits p 1 xs := by
    intro j
    have hi := h j
    simpa [digit] using (by omega : xs.count j<p)
  simpa [digit] using (raw_digits hp 1 xs hu i).symm

theorem nonzero_mul_iff (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (x y : K) :
    x*y≠0 ↔ x≠0 ∧ y≠0 :=
  ⟨fun h => ⟨fun hx => h (by rw [hx,zero_mul]),fun hy => h (by rw [hy,mul_zero])⟩,
    fun h => hd _ _ h.1 h.2⟩

theorem moment_nz (A : Alphabet K) (hq : 1<A.elems.length) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (k : Nat) :
    moment A k ≠0 ↔ 0<k ∧ A.elems.length-1 ∣ k := by
  rw [moment_formula A hq hOne hd k]
  by_cases h : 0<k ∧ A.elems.length-1∣k
  · rw [if_pos h]
    exact ⟨fun _ => h,fun _ e => hOne (by have z := add_neg (1:K); rwa [e,add_zero] at z)⟩
  · rw [if_neg h]
    exact ⟨fun z => False.elim (z rfl), fun z => False.elim (h z)⟩

/-- All finite-field coefficient information required by the all-q packet
comparison, deduced from the exact characteristic and finite domain axioms. -/
theorem degree_data (A : Alphabet K) {p : Nat} (hp : 1<p) (hq : 1<A.elems.length)
    (ch : HasCharacteristic p K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) : DegreeData A p A.elems.length := by
  constructor
  · intro a ha n
    constructor
    · intro h
      have hn : a≤n := by
        apply Nat.le_of_not_gt
        intro e
        exact h (powerSum_low _ _ _ _ (by omega))
      let k := n-a
      have eq : n=a+k := by dsimp [k]; omega
      rw [eq,one_coefficient,nonzero_mul_iff hd,negative_lucas hp ch hOne hd ha,
        moment_nz A hq hOne hd] at h
      obtain ⟨xs,hx,hs⟩ := digit_list hp k
      have hne : xs≠[] := by
        intro z
        rw [z] at hx
        change 0=k at hx
        exact (Nat.ne_of_gt h.2.1) hx.symm
      exact ⟨xs,⟨hne, hx ▸ h.2.2⟩,fun i => (hs i).symm ▸ h.1 i,by omega⟩
    · rintro ⟨xs,⟨hne,hdiv⟩,hfits,rfl⟩
      rw [one_coefficient,nonzero_mul_iff hd,negative_lucas hp ch hOne hd ha,moment_nz A hq hOne hd]
      exact ⟨fun i => (count_eq_digit_of_fits hp hfits i) ▸ hfits i,raw_pos hp hne,hdiv⟩
  · intro a ha n h
    have hn : 2*a≤n := Nat.le_of_not_gt (fun hlt => h (powerSum_low _ _ _ _ hlt))
    have e : n=2*a+(n-2*a) := by omega
    have h' : diagonal (fun k l => (negBinom a l * negBinom (a+l) k) *
        (moment A k * moment A l)) (n-2*a) ≠ 0 := by
      rw [← two_coefficient]; rwa [← e]
    obtain ⟨k,l,hnkl,hcoef⟩ := diagonal_nonzero _ h'
    simp only [nonzero_mul_iff hd] at hcoef
    obtain ⟨⟨hl,hk⟩,⟨hkm,hlm⟩⟩ := hcoef
    obtain ⟨hkpos,hkdiv⟩ := (moment_nz A hq hOne hd k).mp hkm
    obtain ⟨hlpos,hldiv⟩ := (moment_nz A hq hOne hd l).mp hlm
    obtain ⟨xs,hx,cx⟩ := digit_list hp k
    obtain ⟨ys,hy,cy⟩ := digit_list hp l
    have np {ls : List Nat} {v : Nat} (hval : raw p ls=v) (hpv : 0<v) : ls≠[] := by
      intro z; rw [z] at hval
      exact (Nat.ne_of_gt hpv) hval.symm
    refine ⟨xs,ys,⟨np hx hkpos,by rwa [hx]⟩,⟨np hy hlpos,by rwa [hy]⟩,?_,by omega⟩
    have hl' := (negative_lucas hp ch hOne hd ha l).mp hl
    have hk' := (negative_lucas hp ch hOne hd (by omega : 0<a+l) k).mp hk
    have hfy : fits p a ys := fun i => (cy i).symm ▸ hl' i
    intro i
    have hi := hk' i
    have hh := raw_digits hp a ys hfy i
    rw [hy,show a-1+l=a+l-1 by omega] at hh
    rw [hh,← cx] at hi
    rw [List.count_append]
    omega

end MZV.PacketCoefficients
