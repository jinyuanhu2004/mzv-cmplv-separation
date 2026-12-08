import PacketTaylor
import FieldCharacteristic

namespace MZV.PacketCoefficients

open Thakur CutoffRing Carlitz Packets FieldMoments
variable {K : Type u} [CutoffRing K]

theorem fs_zero {α : Type v} (xs : List α) : fs (fun _ => (0:K)) xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [fs,ih,add_zero]

private theorem fs_add {α : Type v} (xs : List α) (f g : α → K) :
    fs (fun a => f a+g a) xs = fs f xs+fs g xs := by
  induction xs with
  | nil => exact (add_zero _).symm
  | cons a xs ih =>
    change (f a+g a)+fs (fun a => f a+g a) xs=(f a+fs f xs)+(g a+fs g xs)
    rw [ih]
    rw [add_assoc,← add_assoc (g a),add_comm (g a) (fs f xs),add_assoc,← add_assoc]

theorem fs_swap {α : Type v} {β : Type w} (xs : List α) (ys : List β) (f : α → β → K) :
    fs (fun a => fs (f a) ys) xs=fs (fun b => fs (fun a => f a b) xs) ys := by
  induction xs with
  | nil => exact (fs_zero _).symm
  | cons a xs ih =>
    change fs (f a) ys + fs _ xs=fs (fun b => f a b+fs (fun a => f a b) xs) ys
    rw [fs_add,ih]

private theorem fs_nz {α : Type v} {xs : List α} {f : α → K} (h : fs f xs≠0) :
    ∃ a∈xs, f a≠0 := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  calc _ = fs (fun _ => (0:K)) xs := fs_eq _ _ _ (fun a ha =>
         Classical.byContradiction (fun hnz => hn ⟨a,ha,hnz⟩))
    _ = _ := fs_zero _

theorem fs_degreeSum {α : Type v} (xs : List α) (f : α → Nat → K) (N : Nat) :
    fs (fun a => degreeSum (f a) N) xs = degreeSum (fun k => fs (fun a => f a k) xs) N := by
  induction N with
  | zero => exact fs_zero _
  | succ n ih =>
    change fs (fun a => degreeSum (f a) n+f a n) xs = degreeSum _ n+_
    rw [fs_add,ih]

theorem degree_nz (f : Nat → K) (N : Nat) (h : degreeSum f N≠0) : ∃ k<N, f k≠0 := by
  induction N with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases hh : f n=0
    · have he : degreeSum f n≠0 := by intro h0; apply h; rw [degreeSum,hh,h0,add_zero]
      obtain ⟨k,hn,hk⟩ := ih he
      exact ⟨k,by omega,hk⟩
    · exact ⟨n,by omega,hh⟩

theorem degree_eq {f g : Nat → K} (N : Nat) (h : ∀ i<N, f i=g i) :
    degreeSum f N=degreeSum g N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [degreeSum,degreeSum,ih (fun i hi => h i (by omega)),h N (by omega)]

/-- Summing a Taylor expansion over the new coefficient b extracts the
moment of b^k. The background denominator may have any number of terms. -/
theorem average_axis (A : Alphabet K) (D J : Series K) (DJ : D*J=1) (m : Nat) (hm : 0<m)
    (L : K → Series K) (DL : ∀ b, (D+monomial m b)*L b=1) (s n : Nat) :
    fs (fun b => (seriesPow (L b) s).coeff n) A.elems =
    degreeSum (fun k => if m*k ≤ n then (negBinom s k*moment A k) *
      (seriesPow J (s+k)).coeff (n-m*k) else 0) (n+1) := by
  calc _ = fs (fun b => degreeSum (fun k => if m*k≤n then
      (negBinom s k*scalarPow b k)*(seriesPow J (s+k)).coeff (n-m*k) else 0) (n+1)) A.elems :=
        fs_eq _ _ _ (fun b _ => coefficient_taylor DJ m hm b (DL b) s n)
    _ = _ := by
      rw [fs_degreeSum]
      apply degree_eq
      intro k _
      by_cases h : m*k≤n
      · simp only [if_pos h]
        let x := (seriesPow J (s+k)).coeff (n-m*k)
        change fs (fun b => (negBinom s k*scalarPow b k)*x) A.elems=_
        have e (b : K) : (negBinom s k*scalarPow b k)*x = (negBinom s k*x)*scalarPow b k := by
          rw [mul_assoc,mul_comm (scalarPow b k) x,←mul_assoc]
        simp only [e,fs_mul,fs_pow]
        change (negBinom s k*x)*moment A k = (negBinom s k*moment A k)*x
        rw [mul_assoc,mul_comm x (moment A k),←mul_assoc]
      · simp only [if_neg h,fs_zero]

private theorem axis_nonzero {α : Type v} (A : Alphabet K) (xs : List α) (D J : α → Series K)
    (DJ : ∀ z, D z*J z=1) (m : Nat) (hm : 0<m) (L : α → K → Series K)
    (DL : ∀ z b, (D z+monomial m b)*L z b=1) (s n : Nat)
    (h : fs (fun z => fs (fun b => (seriesPow (L z b) s).coeff n) A.elems) xs≠0) :
    ∃ k, m*k≤n ∧ negBinom (K := K) s k≠0 ∧ moment A k≠0 ∧
      fs (fun z => (seriesPow (J z) (s+k)).coeff (n-m*k)) xs≠0 := by
  have e := fs_eq xs _ _ (fun z _ => average_axis A (D z) (J z) (DJ z) m hm (L z) (DL z) s n)
  rw [e,fs_degreeSum] at h
  obtain ⟨k,_,hk⟩ := degree_nz _ _ h
  by_cases he : m*k≤n
  · simp only [if_pos he,fs_mul] at hk
    exact ⟨k,he,fun z => hk (by rw [z,zero_mul,zero_mul]),
      fun z => hk (by rw [z,mul_zero,zero_mul]),fun z => hk (by rw [z,mul_zero])⟩
  · simp only [if_neg he,fs_zero] at hk
    exact False.elim (hk rfl)

private abbrev inv (as : List K) : Series K := ⟨inverseCoeff as⟩

private theorem free_first (b c : K) (t : List K) :
    denominator (b::c::t) = denominator (0::c::t)+monomial 1 b := by
  apply Series.ext
  funext n
  cases n with
  | zero => exact (add_zero _).symm
  | succ n => cases n with
    | zero => exact (zero_add _).symm
    | succ n => exact (add_zero _).symm

private theorem free_second (c : K) (t : List K) :
    denominator (0::c::t) = denominator ((0:K)::0::t)+monomial 2 c := by
  apply Series.ext
  funext n
  cases n with
  | zero => exact (add_zero _).symm
  | succ n => cases n with
    | zero => exact (add_zero _).symm
    | succ n => cases n with
      | zero => exact (zero_add _).symm
      | succ n => exact (add_zero _).symm

private theorem outer_pair (A : Alphabet K) (d s n : Nat)
    (h : (powerSum A (d+2) s).coeff ((d+2)*s+n)≠0) :
    ∃ k l, k+2*l≤n ∧ negBinom (K := K) s k≠0 ∧ negBinom (K := K) (s+k) l≠0 ∧
      moment A k≠0 ∧ moment A l≠0 := by
  rw [sum_monic] at h
  change fs _ (A.elems.flatMap (fun b => (monics A (d+1)).map (List.cons b))) ≠ 0 at h
  rw [fs_flat] at h
  simp only [fs_map] at h
  have reindex (b : K) : fs (fun a => (seriesPow (inv (b::a)) s).coeff n) (monics A (d+1)) =
      fs (fun c => fs (fun t => (seriesPow (inv (b::c::t)) s).coeff n) (monics A d)) A.elems := by
    simp only [monics,fs_flat,fs_map]
  change fs (fun b => fs (fun a => (seriesPow (inv (b::a)) s).coeff n) (monics A (d+1))) A.elems≠0 at h
  simp only [reindex] at h
  have e (b : K) := fs_swap A.elems (monics A d) (fun c t => (seriesPow (inv (b::c::t)) s).coeff n)
  simp only [e] at h
  rw [fs_swap] at h
  obtain ⟨t,_,ht⟩ := fs_nz h
  rw [fs_swap] at ht
  have hh := axis_nonzero A A.elems (fun c => denominator (0::c::t)) (fun c => inv (0::c::t))
    (fun c => denominator_mul_inverse _) 1 (by decide) (fun c b => inv (b::c::t))
    (fun c b => by rw [←free_first]; exact denominator_mul_inverse _) s n ht
  obtain ⟨k,hkn,hk,hkm,hc⟩ := hh
  rw [Nat.one_mul] at hkn hc
  rw [average_axis A (denominator ((0:K)::0::t)) (inv ((0:K)::0::t)) (denominator_mul_inverse _)
    2 (by decide) (fun c => inv ((0:K)::c::t))
    (fun c => by rw [←free_second]; exact denominator_mul_inverse _)] at hc
  obtain ⟨l,_,hl⟩ := degree_nz _ _ hc
  by_cases hle : 2*l≤n-k
  · rw [if_pos hle] at hl
    exact ⟨k,l,by omega,hk,fun hz => hl (by rw [hz,zero_mul,zero_mul]),
      hkm,fun hz => hl (by rw [hz,mul_zero,zero_mul])⟩
  · rw [if_neg hle] at hl
    exact False.elim (hl rfl)

/-- Any nonzero coefficient of a power sum of degree at least two contains
two disjoint, nonempty (q−1)-divisible packets of free p-digits. -/
theorem two_packets_of_higher (A : Alphabet K) {p : Nat} (hp : 1<p)
    (hq : 1<A.elems.length) (ch : HasCharacteristic p K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {s d n : Nat} (hs : 0<s) (hd₂ : 2≤d)
    (hn : (powerSum A d s).coeff n≠0) :
    ∃ xs ys, packet p A.elems.length xs ∧ packet p A.elems.length ys ∧
      fits p s (xs++ys) ∧ 2*s+raw p xs+2*raw p ys≤n := by
  have hN : d*s≤n := Nat.le_of_not_gt (fun he => hn (powerSum_low _ _ _ _ he))
  obtain ⟨e,ed⟩ : ∃ e, d=e+2 := ⟨d-2,by omega⟩
  subst d
  have h' : (powerSum A (e+2) s).coeff ((e+2)*s+(n-(e+2)*s))≠0 := by
    rwa [show (e+2)*s+(n-(e+2)*s)=n by omega]
  obtain ⟨k,l,hl,hk,hc,hm,hm'⟩ := outer_pair A e s _ h'
  obtain ⟨hkpos,hkdiv⟩ := (moment_nz A hq hOne hd k).mp hm
  obtain ⟨hlpos,hldiv⟩ := (moment_nz A hq hOne hd l).mp hm'
  obtain ⟨xs,hx,cx⟩ := digit_list hp k
  obtain ⟨ys,hy,cy⟩ := digit_list hp l
  have np {ls : List Nat} {v : Nat} (hval : raw p ls=v) (hpv : 0<v) : ls≠[] := by
    intro z; rw [z] at hval
    exact (Nat.ne_of_gt hpv) hval.symm
  have hds := Nat.mul_le_mul_right s hd₂
  refine ⟨xs,ys,⟨np hx hkpos,by rwa [hx]⟩,⟨np hy hlpos,by rwa [hy]⟩,?_,by omega⟩
  have hfk := (negative_lucas hp ch hOne hd hs k).mp hk
  have hfl := (negative_lucas hp ch hOne hd (by omega : 0<s+k) l).mp hc
  have hfx : fits p s xs := fun i => (cx i).symm ▸ hfk i
  intro i
  have hh := raw_digits hp s xs hfx i
  rw [hx,show s-1+k=s+k-1 by omega] at hh
  have hi := hfl i
  rw [hh,←cy] at hi
  rw [List.count_append]; omega

end MZV.PacketCoefficients
