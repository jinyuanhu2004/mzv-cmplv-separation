import BinaryOneLetter
import BinaryGrowth

namespace MZV.BinarySameIndex

open Thakur Carlitz CutoffRing Joint BinaryGrowth Thakur.Binary

private def ladder (h : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => 2^h :: ladder (h+1) m

private theorem ladder_len (h m : Nat) : (ladder h m).length=m := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih => simp [ladder,ih]

private theorem ladder_bounds (h m : Nat) :
    (ladder h m).Pairwise (·<·) ∧ ∀ t∈ladder h m, 2^h≤t := by
  induction m generalizing h with
  | zero => simp [ladder]
  | succ m ih =>
    obtain ⟨inc,hb⟩ := ih (h+1)
    have lt : 2^h<2^(h+1) := Nat.pow_lt_pow_of_lt (by decide) (by omega)
    refine ⟨List.pairwise_cons.mpr ⟨fun v hv => Nat.lt_of_lt_of_le lt (hb v hv),inc⟩,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|hr
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_of_lt lt) (hb _ hr)

private theorem ladder_exp (a : List B) (h m : Nat) :
    digitProduct a (ladder h m)=seriesPow (denominator a) (2^(h+m)-2^h) := by
  induction m generalizing h with
  | zero => simp [ladder,digitProduct,seriesPow]
  | succ m ih =>
    have hl := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤h+1+m by omega)
    change digitDen a (2^h)*digitProduct a (ladder (h+1) m)=_
    rw [ih,←dyadic_den,←pow_add,show h+(m+1)=h+1+m by omega]
    congr 1
    rw [Nat.pow_succ] at hl ⊢
    omega

private theorem digits_append (a : List B) (L R : List Nat) :
    digitProduct a (L++R) = digitProduct a L*digitProduct a R := by
  induction L with
  | nil => exact ((mul_comm _ _).trans (mul_one _)).symm
  | cons b L ih => simp only [List.cons_append,digitProduct,ih,mul_assoc]

private def triangular : Nat → Nat
  | 0 => 0
  | d+1 => d+1+2*triangular d

private theorem triangular_closed (d : Nat) : triangular d+d+2=2^(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [triangular,Nat.pow_succ]; omega

private theorem ell_triangular (d : Nat) : ellDegree 2 d=d+triangular d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have := triangular_closed d
    rw [ellDegree,ih,triangular]
    omega

private theorem ladder_cost (h m d : Nat) (en : d≤m) :
    cost (ladder h m) (greedy d m)=2^h*triangular d := by
  induction m generalizing h d with
  | zero => have eq : d=0 := by omega
            simp [eq,ladder,greedy,cost,triangular]
  | succ m ih =>
    cases d with
    | zero => simp [ladder,greedy,cost,ih (h+1) 0 (by omega),triangular]
    | succ d =>
      simp only [ladder,greedy,cost,Nat.succ_sub_one,ih (h+1) d (by omega),triangular]
      simp only [Nat.pow_succ,Nat.mul_add,Nat.mul_assoc]

private theorem ignore_zero (L R labs : List Nat) :
    cost (L++R) (List.replicate L.length 0++labs)=cost R labs := by
  induction L with
  | nil => rfl
  | cons a L ih => simpa only [List.cons_append,List.length_cons,List.replicate_succ,cost,
        Nat.mul_zero,Nat.zero_add] using ih

private theorem competitor_cost (s d h m l : Nat) (ls : List Nat) (hl : l<s)
    (hH : 2^h≤2*s) (en : d≤m) (hp : ∀ x∈(l::ls)++ladder h m,0<x)
    (hi : ((l::ls)++ladder h m).Pairwise (·<·)) :
    cost ((l::ls)++ladder h m) (greedy (d+1) (((l::ls)++ladder h m).length)) <
      s*triangular (d+1) := by
  let ys := List.replicate ls.length 0++greedy d m
  let samples := (l::ls)++ladder h m
  have gg := (mem_configs ..).mp (greedy_mem_configs d m)
  have ysB (i : Nat) (hm : i∈ys) : i≤d := by
    rcases List.mem_append.mp hm with hr|hg
    · have h0 := (List.mem_replicate.mp hr).2
      omega
    · exact gg.2 _ hg
  have cfg : (d+1)::ys ∈ configs (d+1) samples.length := by
    apply (mem_configs ..).2
    exact ⟨by simp [ys,samples,gg.1,ladder_len], fun i hm =>
      (List.mem_cons.mp hm).elim (fun he => by omega) (fun hy => Nat.le_step (ysB i hy))⟩
  have cv : Covers (d+1) ((d+1)::ys) := by
    intro i pi li
    by_cases hh : i=d+1
    · simp [hh]
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (greedy_covers en i pi (by omega)))
  have hle := (cost_greedy_min hp hi cfg cv).1
  have econ : cost samples ((d+1)::ys)=l*(d+1)+2^h*triangular d := by
    change l*(d+1)+cost (ls++ladder h m) (List.replicate ls.length 0++greedy d m)=_
    rw [ignore_zero,ladder_cost _ _ _ en]
  apply Nat.lt_of_le_of_lt hle
  rw [econ,triangular,Nat.mul_add s (d+1)]
  have hh1 := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<d+1)
  have hh2 := Nat.mul_le_mul_right (triangular d) hH
  rw [Nat.mul_comm 2 s,Nat.mul_assoc] at hh2
  omega

private theorem split_scale {s : Nat} (hs : 0<s) (imp : ¬∃ j : Nat, s=2^j) :
    ∃ h, s<2^h ∧ 2^h<2*s := by
  have lo := Nat.log2_self_le (by omega : s≠0)
  have hi : 2^s.log2<s := by
    apply Nat.lt_of_le_of_ne lo
    exact fun e => imp ⟨_,e.symm⟩
  refine ⟨s.log2+1,Nat.lt_log2_self,?_⟩
  rw [Nat.pow_succ]
  omega

/-- Strict valuation gap at every positive degree for each binary weight
other than a power of two. -/
theorem impure_order_lt (s d k : Nat) (hs : 0<s) (hd : 0<d) (imp : ¬∃ j : Nat, s=2^j)
    (ord : HasXOrder (powerSum alphabet d s) k) : k<ellDegree 2 d*s := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨h,hsH,hH⟩ := split_scale hs imp
    let m := max d k
    have en : d≤m := Nat.le_max_left _ _
    have hk : k<2^(h+m) := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left m h))
      Nat.lt_two_pow_self
    have powLe : 2^h≤2^(h+m) := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨low,hi,hp,hb,hn,he⟩ := finite_digits_bounded (2^h-s)
    cases low with
    | nil => exact False.elim ((hn (by omega)) rfl)
    | cons l ls =>
      have lbl := hb l (by simp)
      obtain ⟨hinc,hbelow⟩ := ladder_bounds h m
      let ws := (l::ls)++ladder h m
      have ip : ws.Pairwise (·<·) := List.pairwise_append.mpr ⟨hi,hinc,by
        intro a ha b hbb
        have := hb a ha
        have := hbelow b hbb
        omega⟩
      have pp (x : Nat) (hx : x∈ws) : 0<x := by
        rcases List.mem_append.mp hx with v|v
        · exact hp _ v
        · exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (hbelow _ v)
      have exp (a : List B) : seriesPow (denominator a) (2^(h+m)-s)=digitProduct a ws := by
        rw [show 2^(h+m)-s=(2^h-s)+(2^(h+m)-2^h) by omega,pow_add,he,←ladder_exp a h m]
        exact (digits_append _ _ _).symm
      have eq := degree_order_formula (M:=h+m) (by omega : s≤2^(h+m)) hk ord pp ip exp
      have lt := competitor_cost s d h m l ls (by omega) (by omega) en pp ip
      change cost ws (greedy (d+1) ws.length)<_ at lt
      rw [eq,ell_triangular,Nat.add_mul (d+1) (triangular (d+1)),Nat.mul_comm (triangular _) s]
      omega

/-- Classification of binary same-index mixed proportionality at all depths. -/
theorem mixed_same_index_iff (w : List Nat) (pw : ∀ a∈w,0<a) (c : B) (nz : c≠0) :
    zeta alphabet w=scale c (li 2 w) ↔ BinarySubspace.PureWord w ∧ c=1 := by
  let ok : (1:B)≠0 := by decide
  let domain : DomainLaw B := by decide
  let v := degreeOrder alphabet ok domain
  let pure (s : Nat) := ∃ j : Nat, s=2^j
  have cc : LocalComparison alphabet 2 pure v := by
    constructor
    · exact fun s hs d => degreeOrder_spec alphabet ok domain hs d
    · exact binary_degree_growth ok domain
    · intro s _ hp d
      obtain ⟨j,rfl⟩ := hp
      exact BinarySubspace.powerSum_pow_two d j
    · exact fun s hs no d hd => impure_order_lt s d (v s d) hs hd no
        (degreeOrder_spec alphabet ok domain hs d)
  exact same_index_iff_of_local cc (by decide) ok domain w pw c nz

end MZV.BinarySameIndex

