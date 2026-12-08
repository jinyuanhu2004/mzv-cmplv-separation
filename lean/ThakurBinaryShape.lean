import ThakurVisibilityShape
import CarlitzAnalyticLeading

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Terminal Packets PacketCoefficients GeneralGrowth PrimeGrowth

/-- The successor fills the lowest missing bit of a−1. -/
noncomputable def lowExp (a : Nat) :=
  if h:0<a then Classical.choose (Carlitz.Analytic.Leading.prime_part (p:=2) (by decide) h) else 0

noncomputable def next (a : Nat) := a+2^lowExp a

noncomputable def after (a : Nat) : Nat → Nat
  | 0=>a
  | j+1=>after (next a) j

theorem low_exp {a : Nat} (ha : 0<a) : ∃u, ¬2∣u ∧ a=2^lowExp a*u := by
  simp only [lowExp,dif_pos ha]
  exact Classical.choose_spec (Carlitz.Analytic.Leading.prime_part (p:=2) (by decide) ha)

private theorem strict_low {i j u v : Nat} (lt : i<j) (odd : ¬2∣u)
    (e : 2^i*u=2^j*v) : False := by
  obtain ⟨t,et⟩:=Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [et,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at e
  have h:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0<2^i) e
  exact odd ⟨_,h⟩

theorem low_exp_eq {a i u : Nat} (ha : 0<a) (odd : ¬2∣u) (h : a=2^i*u) : lowExp a=i := by
  obtain ⟨v,ov,av⟩:=low_exp ha
  rcases Nat.lt_trichotomy (lowExp a) i with lt|eq|gt
  · exact False.elim (strict_low lt ov (av.symm.trans h))
  · exact eq
  · exact False.elim (strict_low gt odd (h.symm.trans av))

private theorem le_power {i n : Nat} (h : 2^i≤2^n) : i≤n := by
  apply Classical.byContradiction
  intro bad
  have v:=Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤i by omega)
  rw [Nat.pow_succ] at v
  have := Nat.pow_pos (by decide : 0<2) (n:=n)
  omega

theorem next_le_dyadic {a n : Nat} (ha : 0<a) (lt : a<2^n) : next a≤2^n := by
  obtain ⟨u,_,eq⟩:=low_exp ha
  have pos : 0<u := by
    by_cases z:u=0
    · rw [z,Nat.mul_zero] at eq;omega
    · omega
  have le : 2^lowExp a≤a := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) (Nat.le_of_eq eq.symm)
  obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 (le_power (Nat.le_trans le (Nat.le_of_lt lt)))
  rw [eq,hv] at lt
  have uv := Nat.lt_of_mul_lt_mul_left lt
  change a+2^lowExp a≤_
  calc
    _=2^lowExp a*(u+1) := by rw [Nat.mul_succ,←eq]
    _≤2^lowExp a*v := Nat.mul_le_mul_left _ uv
    _=2^n := hv.symm

theorem next_dyadic (n : Nat) : next (2^n)=2^(n+1) := by
  have low:=low_exp_eq (Nat.pow_pos (by decide):0<2^n) (by decide : ¬2∣1) (Nat.mul_one _).symm
  simp only [next,low,Nat.pow_succ];omega

theorem after_bound {a n : Nat} (ha : 0<a) (cap : a≤2^n) (j : Nat) :
    after a j≤2^(n+j) := by
  induction j generalizing a n with
  | zero=>simpa [after] using cap
  | succ j ih=>
    have bound : next a≤2^(n+1) := by
      rcases Nat.lt_or_eq_of_le cap with lt|eq
      · exact Nat.le_trans (next_le_dyadic ha lt) (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.le_of_eq ((congrArg next eq).trans (next_dyadic n))
    have pos : 0<next a := Nat.lt_of_lt_of_le ha (Nat.le_add_right ..)
    simpa only [after,show n+(j+1)=(n+1)+j by omega] using ih pos bound

theorem terminal_binary {a n : Nat} (lo : 2^n≤a) (hi : a<2^(n+1)) :
    terminalOrder 2 2 a=2*2^n := by
  obtain ⟨u,eq⟩:=Nat.exists_eq_add_of_le lo
  subst a;rw [Nat.pow_succ] at hi
  exact terminalOrder_perturbation (by decide) n (by omega) (by omega)

theorem terminal_le_power {a n : Nat} (ha : 0<a) (cap : a<2^n) :
    terminalOrder 2 2 a≤2^n := by
  obtain ⟨i,lo,hi⟩:=highest_unit (p:=2) (by decide) ha
  rw [terminal_binary lo hi,←Nat.pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  apply Classical.byContradiction
  intro bad
  have :=Nat.pow_le_pow_right (by decide : 0<2) (show n≤i by omega)
  omega

theorem terminal_after_bound {a n : Nat} (ha : 0<a) (cap : a≤2^n) (j : Nat) :
    terminalOrder 2 2 (after a j)≤2^(n+j+1) := by
  have b:=terminalOrder_mono (p:=2) (q:=2) (by decide) (by decide) (by decide) (after_bound ha cap j)
  rw [terminalOrder_power (by decide) (by decide),←Nat.pow_succ'] at b;exact b

theorem binary_bits {a n j : Nat} (ha : 0<a) (cap : a≤2^n) (d : 2≤j)
    (crit : 2^(n+j-1)<terminalOrder 2 2 (after a j)) :
    a=2^n ∨ ∃ b, a+2^b=2^n ∧ 2*2^b≤2^n := by
  by_cases eq : a=2^n
  · exact Or.inl eq
  have lt : a<2^n := by omega
  have le:=next_le_dyadic ha lt
  have pn : 0<next a := Nat.lt_of_lt_of_le ha (Nat.le_add_right ..)
  have nx : next a=2^n := by
    apply Classical.byContradiction
    intro ne
    have two:=next_le_dyadic pn (by omega : next a<2^n)
    have p2 : 0<next (next a) := Nat.lt_of_lt_of_le pn (Nat.le_add_right ..)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le d
    have b:=terminal_after_bound p2 two k
    have sj : 2+k=k+1+1 := by omega
    rw [sj] at crit
    change 2^(n+(k+1+1)-1)<terminalOrder 2 2 (after (next (next a)) k) at crit
    rw [show n+(k+1+1)-1=n+k+1 by omega] at crit;omega
  refine Or.inr ⟨lowExp a,nx,?_⟩
  obtain ⟨u,_,eu⟩:=low_exp ha
  have pu : 0<u := by
    by_cases z:u=0
    · rw [z,Nat.mul_zero] at eu;omega
    · omega
  have le':=Nat.le_mul_of_pos_right (2^lowExp a) pu
  rw [←eu] at le'
  change a+2^lowExp a=2^n at nx
  omega

theorem binary_strict_bound {a n j : Nat} (ha : 0<a) (lt : a<2^n) (d : 0<j) :
    terminalOrder 2 2 (after a j)≤2^(n+j) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le d
  have s : 1+k=k+1 := by omega
  rw [s];change terminalOrder 2 2 (after (next a) k)≤_
  have p : 0<next a := Nat.lt_of_lt_of_le ha (Nat.le_add_right ..)
  simpa only [show n+(k+1)=n+k+1 by omega] using terminal_after_bound p (next_le_dyadic ha lt) k

private theorem increasing {ws : List Nat} (sort : ws.Pairwise (·≤·))
    (hc : ∀i, ws.count i<2) : ws.Pairwise (·<·) := by
  induction ws with
  | nil=>exact .nil
  | cons i ws ih=>
    obtain ⟨lo,tail⟩:=List.pairwise_cons.mp sort
    apply List.pairwise_cons.mpr
    constructor
    · intro j mem;have b:=lo j mem
      by_cases eq:i=j
      · subst j;have c:=hc i;have p:=List.count_pos_iff.mpr mem
        simp only [List.count_cons_self] at c;omega
      · omega
    · apply ih tail;intro j
      have t:=hc j
      rw [List.count_cons] at t
      split at t <;> omega

private theorem raw_dvd {ws : List Nat} {k : Nat} (h : ∀i∈ws,k≤i) : 2^k∣raw 2 ws := by
  induction ws with
  | nil=>exact Nat.dvd_zero _
  | cons i ws ih=>
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (h i (by simp))) (ih (fun j e=>h j (by simp [e])))

/-- The sorted finite binary budget for 2^M−a realizes precisely j successive
lowest units. This works with any length M large enough to contain the budget. -/
theorem after_take_multiple {T a : Nat} (ha : 0<a) (ws : List Nat) (sort : ws.Pairwise (·<·))
    (val : a+raw 2 ws=T) (div : ∀i∈ws,2^(i+1)∣T) (j : Nat) (hj : j≤ws.length) :
    after a j=a+raw 2 (ws.take j) := by
  induction j generalizing a ws with
  | zero=>simp [after,raw,total]
  | succ j ih=>
    cases ws with
    | nil=>simp at hj
    | cons i ws=>
      obtain ⟨lo,sorted⟩:=List.pairwise_cons.mp sort
      have ex : a+(2^i+raw 2 ws)=T := val
      have d : 2^(i+1)∣T-raw 2 ws :=
        Nat.dvd_sub (div i (by simp)) (raw_dvd (fun k hk=>lo k hk))
      rw [show T-raw 2 ws=a+2^i by omega] at d
      obtain ⟨v,ev⟩:=d
      rw [Nat.pow_succ,Nat.mul_assoc] at ev
      have pv : 0<v := by
        by_cases h:v=0
        · rw [h] at ev;simp at ev;omega
        · omega
      have odd : ¬2∣2*v-1 := by omega
      have ev' : a=2^i*(2*v-1) := by
        have e : 2*v=(2*v-1)+1 := by omega
        calc
          a=a+2^i-2^i := by omega
          _=2^i*(2*v)-2^i := by rw [ev]
          _=2^i*(2*v-1) := by
            conv => lhs;rw [e,Nat.mul_succ]
            omega
      have nx : next a=a+2^i := by rw [next,low_exp_eq ha odd ev']
      have length : j≤ws.length := by simpa using hj
      rw [after,nx,ih (Nat.lt_of_lt_of_le ha (Nat.le_add_right ..)) ws sorted (by omega) (fun k hk=>div k (by simp [hk])) length]
      change a+2^i+raw 2 (ws.take j)=a+(2^i+raw 2 (ws.take j))
      omega

theorem after_take {M a : Nat} (ha : 0<a) (ws : List Nat) (sort : ws.Pairwise (·<·))
    (val : a+raw 2 ws=2^M) (j : Nat) (hj : j≤ws.length) :
    after a j=a+raw 2 (ws.take j) := by
  apply after_take_multiple ha ws sort val _ j hj
  intro i hi
  have rle:=SheatsExchange.raw_mem 2 ws hi
  apply Nat.pow_dvd_pow
  by_cases e:i<M
  · omega
  · have :=Nat.pow_le_pow_right (by decide : 0<2) (show M≤i by omega);omega

private theorem least_pool {a j : Nat} (ha : 0<a) {ks : List Nat} (min : Least 2 2 a j ks) :
    ∃M ws, ws.Pairwise (·<·) ∧ a+raw 2 ws=2^M ∧ j≤ws.length ∧ ks=blocks 2 ws j := by
  let M:=max a (offsetCost 0 ks)
  have bound : M<2^M:=Nat.lt_pow_self (by decide)
  have aM : a≤2^M:=Nat.le_trans (Nat.le_max_left ..) (Nat.le_of_lt bound)
  have cost : offsetCost 0 ks<2^M := Nat.lt_of_le_of_lt (Nat.le_max_right ..) bound
  have fk:=finite_of_small (by decide : 1<2) ha aM ks min.good cost
  obtain ⟨xs,xv,xc⟩:=digit_list (by decide : 1<2) (2^M-a)
  let ws:=xs.mergeSort (fun x y=>decide (x≤y))
  have perm : ws.Perm xs := List.mergeSort_perm xs _
  have sort : ws.Pairwise (·≤·) := by
    simpa [ws] using (List.sorted_mergeSort (le := fun x y : Nat=>decide (x≤y))
      (fun a b c=>by simp only [decide_eq_true_eq];exact Nat.le_trans) (fun a b=>by simp;omega) xs)
  have hd (i : Nat) : ws.count i=digit 2 (2^M-a) i := (perm.count_eq i).trans (xc i)
  have hraw : raw 2 ws=2^M-a := (ExtensionGrowth.raw_perm 2 perm).trans xv
  have size : j≤ws.length := by simpa [min.len] using (full_bound (by decide : 1<2) ws sort hd ks fk).1
  obtain ⟨pos,cnt⟩:=blocks_valid (by decide : 1<2) ws hd j (by simpa using size)
  have feas : FiniteFeasible 2 2 (2^M-a) (blocks 2 ws j) := by
    refine ⟨pos,?_⟩;intro i;rw [cnt,←hd]
    have z:=congrArg (List.count i) (List.take_append_drop (j*(2-1)) ws)
    rw [List.count_append] at z;omega
  have adm:=adm_of_finite (by decide : 1<2) ha aM _ feas
  have lower:=min.least _ (blocks_len ..) adm
  have upper:=(blocks_optimal (by decide : 1<2) ws sort hd ks fk).1
  rw [min.len] at upper
  have eq:=min.unique _ (blocks_len ..) adm (Nat.le_antisymm upper lower)
  have inc:=increasing sort (fun i=> (hd i) ▸ (Nat.mod_lt _ (by decide) : digit 2 (2^M-a) i<2))
  exact ⟨M,ws,inc,by omega,size,eq.symm⟩

/-- For any actual minimizing binary power-sum packet, a+sum(k_i) is the
iterated lowest-bit successor; the identification is independent of the cutoff. -/
theorem least_sum {a j : Nat} (ha : 0<a) {ks : List Nat} (min : Least 2 2 a j ks) :
    a+ks.sum=after a j := by
  obtain ⟨M,ws,inc,v,size,eq⟩:=least_pool ha min
  rw [eq,blocks_sum]
  simp only [Nat.reduceSub,Nat.mul_one]
  exact (after_take ha ws inc v j size).symm

/-- The sum of the first d power-sum order increments. -/
noncomputable def cost (a : Nat) : Nat→Nat
  | 0=>0
  | d+1=>cost a d+after a (d+1)

theorem least_cost {a j : Nat} (ha : 0<a) {ks : List Nat} (min : Least 2 2 a j ks) :
    j*a+offsetCost 0 ks=cost a j := by
  obtain ⟨M,ws,inc,v,size,eq⟩:=least_pool ha min
  rw [eq]
  clear eq min ks
  induction j with
  | zero=>simp [blocks,offsetCost,cost]
  | succ j ih=>
    have sz : j≤ws.length := by omega
    have suma:=after_take ha ws inc v (j+1) size
    have add : offsetCost 0 (blocks 2 ws (j+1))=(blocks 2 ws (j+1)).sum+offsetCost 0 (blocks 2 ws j) :=
      cost_cons .. 
    rw [blocks_sum] at add
    simp only [Nat.reduceSub,Nat.mul_one] at add
    rw [Nat.succ_mul,add,cost,suma,←ih sz]
    omega

/-- The binary double range, including a shortest nonempty hidden prefix.
The endpoint uses the minimizing packet itself. -/
theorem double_range {a c n V : Nat} (ha : 0<a) (lo : 2^n≤c) (hi : c<2^(n+1))
    (weight : V+a+c≤terminalOrder 2 2 c) {ks : List Nat} (min : Least 2 2 a 1 ks)
    (crit : c+1≤terminalOrder 2 2 (a+ks.sum)) :
    (a=2^n ∧ V=0 ∧ c=2^n) ∨
      ∃ b D, a+2^b=2^n ∧ 2*2^b≤2^n ∧ c=2^n+D ∧ V+D≤2^b := by
  rw [terminal_binary lo hi] at weight
  rw [least_sum ha min] at crit
  change c+1≤terminalOrder 2 2 (next a) at crit
  by_cases e : a=2^n
  · exact Or.inl ⟨e,by omega,by omega⟩
  have lt : a<2^n := by omega
  have le:=next_le_dyadic ha lt
  have eq : next a=2^n := by
    by_cases h : next a<2^n
    · have pn : 0<next a := Nat.lt_of_lt_of_le ha (Nat.le_add_right ..)
      have b:=terminal_le_power pn h
      omega
    · omega
  change a+2^lowExp a=2^n at eq
  obtain ⟨u,_,eu⟩:=low_exp ha
  have pu : 0<u := by
    by_cases z:u=0
    · rw [z,Nat.mul_zero] at eu;omega
    · omega
  have le':=Nat.le_mul_of_pos_right (2^lowExp a) pu
  rw [←eu] at le'
  exact Or.inr ⟨lowExp a,c-2^n,eq,by omega,by omega,by omega⟩

/-- In the canonical-tail induction the dyadic deficit can only be N/4 or N/2.
The quarter case forces the head; the half case gives the canonical extensions. -/
theorem canonical_extension {a b k d : Nat} (ha : 0<a) (cap : a≤2^b) (half : b<k)
    {ks : List Nat} (min : Least 2 2 a (d+2) ks)
    (crit : 2^d*2^k+1≤terminalOrder 2 2 (a+ks.sum)) :
    (k=b+2 ∧ a=2^b) ∨
      (k=b+1 ∧ (a=2^b ∨ ∃i, a+2^i=2^b ∧ 2*2^i≤2^b)) := by
  rw [least_sum ha min,←Nat.pow_add] at crit
  have upper:=terminal_after_bound ha cap (d+2)
  have close : k≤b+2 := by
    by_cases h:b+3≤k
    · have :=Nat.pow_le_pow_right (by decide : 0<2) (show b+(d+2)+1≤d+k by omega)
      omega
    · omega
  by_cases eq:k=b+2
  · apply Or.inl;refine ⟨eq,?_⟩
    by_cases lt:a<2^b
    · have sharp:=binary_strict_bound ha lt (by omega : 0<d+2)
      rw [show b+(d+2)=d+k by omega] at sharp;omega
    · omega
  · have ex:k=b+1 := by omega
    refine Or.inr ⟨ex,binary_bits ha cap (by omega : 2≤d+2) ?_⟩
    rw [show b+(d+2)-1=d+k by omega];omega

/-- Only the exceptional triple (h,2h,5h) can extend a tail of type (t,3t−h). -/
theorem exceptional_extension {a b k : Nat} (ha : 0<a) (cap : a≤2^b) (half : b<k)
    {ks : List Nat} (min : Least 2 2 a 2 ks)
    (crit : 3*2^k-2^b+1≤terminalOrder 2 2 (a+ks.sum)) :
    k=b+1 ∧ a=2^b := by
  rw [least_sum ha min] at crit
  have upper:=terminal_after_bound ha cap 2
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at upper
  have eq : k=b+1 := by
    by_cases h:b+2≤k
    · have le:=Nat.pow_le_pow_right (by decide : 0<2) h
      rw [Nat.pow_succ,Nat.pow_succ] at le
      omega
    · omega
  refine ⟨eq,?_⟩
  by_cases lt:a<2^b
  · have bnd:=binary_strict_bound ha lt (by decide : 0<2)
    rw [Nat.pow_succ,Nat.pow_succ] at bnd
    rw [eq,Nat.pow_succ] at crit
    omega
  · omega

end MZV.ThakurVisibility.BinaryShape
