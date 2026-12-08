import ThakurBinaryShape
import ThakurGaussCharts

namespace MZV.ThakurVisibility.BinaryChart

/-- A row of the binary factorization of an affine reciprocal either
chooses no term, or chooses a total z-exponent 2^t with t≥the row index. -/
abbrev Row := Option Nat
def admissible : Nat→List Row→Prop
  | _,[]=>True
  | l,none::w=>admissible (l+1) w
  | l,some t::w=>l≤t ∧ admissible (l+1) w

def surcharge (j l t : Nat) := 2^(j+l)-2^t
def cost (l t : Nat) : Nat→Nat
  | 0=>0
  | d+1=>cost l t d+surcharge (d+1) l t

def mass : List Row→Nat
  | []=>0
  | none::w=>mass w
  | some t::w=>2^t+mass w

def expense (d : Nat) : Nat→List Row→Nat
  | _,[]=>0
  | l,none::w=>expense d (l+1) w
  | l,some t::w=>cost l t d+expense d (l+1) w

structure Minimal (d l : Nat) (w : List Row) : Prop where
  legal : admissible l w
  least : ∀v, v.length=w.length → admissible l v → mass v=mass w → expense d l w≤expense d l v

private def sum : Nat→(Nat→Nat)→Nat
  | 0,_=>0
  | d+1,f=>sum d f+f (d+1)

private theorem cost_sum (l t d : Nat) : cost l t d=sum d (fun j=>surcharge j l t) := by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [cost,sum,ih]

private theorem sum_add (d : Nat) (f g : Nat→Nat) : sum d (fun j=>f j+g j)=sum d f+sum d g := by
  induction d with
  | zero=>rfl
  | succ d ih=>simp only [sum,ih];omega

private theorem sum_le (d : Nat) {f g : Nat→Nat} (le : ∀j,0<j→j≤d→f j≤g j) : sum d f≤sum d g := by
  induction d with
  | zero=>exact Nat.le_refl _
  | succ d ih=>exact Nat.add_le_add (ih (fun j jp jb=>le j jp (by omega))) (le _ (by omega) (by omega))

private theorem sum_lt (d : Nat) {f g : Nat→Nat} (le : ∀j,0<j→j≤d→f j≤g j)
    {s : Nat} (sp : 0<s) (sb : s≤d) (strict : f s<g s) : sum d f<sum d g := by
  induction d with
  | zero=>omega
  | succ d ih=>
    have low:=sum_le d (fun j jp jb=>le j jp (by omega))
    have last:=le (d+1) (by omega) (by omega)
    rw [sum,sum]
    by_cases e:s=d+1
    · rw [←e];omega
    · have :=ih (fun j jp jb=>le j jp (by omega)) (by omega);omega

private theorem pair_sums (l t d l' t' : Nat) :
    cost l t d+cost l' t' d=sum d (fun j=>surcharge j l t+surcharge j l' t') := by
  rw [sum_add,←cost_sum,←cost_sum]

private theorem row_threshold (j l : Nat) : 2^(j+l)≤2^(j+(l+1)) :=
  Nat.pow_le_pow_right (by decide) (by omega)

private theorem positive_cut {d l t : Nat} (legal : l+1≤t) (below : t<d+(l+1)) :
    0<t-l ∧ t-l≤d ∧ surcharge (t-l) l t=0 ∧ surcharge (t-l) (l+1) t=2^t := by
  have e : t-l+l=t := by omega
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [surcharge,e,Nat.sub_self]
  · rw [surcharge,show t-l+(l+1)=t+1 by omega,Nat.pow_succ];omega

/-- Any occupied positive-cost row following a hole can be moved one slot
left at strictly lower cost. -/
theorem move_strict {d l t : Nat} (legal : l+1≤t) (below : t<d+(l+1)) :
    cost l t d<cost (l+1) t d := by
  rw [cost_sum,cost_sum]
  obtain ⟨p,b,e,z⟩:=positive_cut legal below
  apply sum_lt d (fun j _ _=>Nat.sub_le_sub_right (row_threshold j l) _) p b
  change surcharge (t-l) l t<surcharge (t-l) (l+1) t
  rw [e,z];exact Nat.pow_pos (by decide)

/-- Equal output exponents merge by a binary carry; a positive-cost
second row makes the gain strict. -/
theorem merge_strict {d l t : Nat} (legal : l+1≤t) (below : t<d+(l+1)) :
    cost l (t+1) d<cost l t d+cost (l+1) t d := by
  have weak : cost l (t+1) d≤cost l t d := by
    rw [cost_sum,cost_sum]
    apply sum_le;intro j _ _;unfold surcharge
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide) (by omega)) _
  have :=move_strict legal below
  omega

/-- Adjacent inverted exponents have strictly larger cost whenever the
second one costs anything. The summand j=t−l witnesses strictness. -/
theorem swap_strict {d l t u : Nat} (legal : l+1≤t) (below : t<d+(l+1)) (inv : t<u) :
    cost l t d+cost (l+1) u d<cost l u d+cost (l+1) t d := by
  rw [pair_sums,pair_sums]
  obtain ⟨p,b,e,z⟩:=positive_cut legal below
  have power:=Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤u by omega)
  have tpow:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt inv)
  apply sum_lt d (fun j _ _=>by
    have :=row_threshold j l
    dsimp only [surcharge];omega) p b
  dsimp only
  rw [e,z]
  have k : surcharge (t-l) (l+1) u=0 := by unfold surcharge;rw [show t-l+(l+1)=t+1 by omega];omega
  rw [k,Nat.zero_add]
  have pos:=Nat.pow_pos (by decide : 0<2) (n:=t)
  omega

private theorem tail_min {d l : Nat} {r : Row} {w : List Row} (m : Minimal d l (r::w)) :
    Minimal d (l+1) w := by
  cases r with
  | none=>
    refine ⟨m.legal,?_⟩;intro v len leg same
    exact m.least (none::v) (by simp [len]) leg same
  | some t=>
    refine ⟨m.legal.2,?_⟩;intro v len leg same
    have e:=m.least (some t::v) (by simp [len]) ⟨m.legal.1,leg⟩ (by simp [mass,same])
    change cost l t d+expense d (l+1) w≤cost l t d+expense d (l+1) v at e
    omega

private theorem predecessor {d l t : Nat} {r : Row} {w : List Row}
    (m : Minimal d l (r::some t::w)) (below : t<d+(l+1)) : ∃u,r=some u ∧ u<t := by
  have tail:=tail_min m
  obtain ⟨ltw,leg⟩:=tail.legal
  cases r with
  | none=>
    have diff:=move_strict ltw below
    have e:=m.least (some t::none::w) rfl ⟨by omega,leg⟩ rfl
    change cost (l+1) t d+expense d (l+1+1) w≤cost l t d+expense d (l+1+1) w at e
    omega
  | some u=>
    by_cases lt:u<t
    · exact ⟨u,rfl,lt⟩
    by_cases eq:u=t
    · subst u;have diff:=merge_strict ltw below
      have e:=m.least (some (t+1)::none::w) rfl ⟨by omega,leg⟩ (by simp [mass,Nat.pow_succ];omega)
      change cost l t d+(cost (l+1) t d+expense d (l+1+1) w)≤cost l (t+1) d+expense d (l+1+1) w at e
      omega
    · have diff:=swap_strict ltw below (by omega : t<u)
      have e:=m.least (some t::some u::w) rfl ⟨by omega,by omega,leg⟩ (by simp [mass];omega)
      change cost l u d+(cost (l+1) t d+expense d (l+1+1) w)≤cost l t d+(cost (l+1) u d+expense d (l+1+1) w) at e
      omega

def Free (d : Nat) : Nat→List Row→Prop
  | _,[]=>True
  | l,none::w=>Free d (l+1) w
  | l,some t::w=>d+l≤t ∧ Free d (l+1) w

def Active (d : Nat) : Nat→List Nat→Prop
  | _,[]=>True
  | l,t::w=>l≤t ∧ t<d+l ∧ Active d (l+1) w

/-- All positive-cost factors of a minimum form one initial run. The
exponents of this run are exactly the least occupied bits of the target. -/
theorem normal {d l : Nat} (w : List Row) (m : Minimal d l w) :
    ∃ pre : List Nat,∃tail : List Row,w=pre.map some++tail ∧ pre.Pairwise (·<·) ∧
      Active d l pre ∧ Free d (l+pre.length) tail := by
  induction w generalizing l with
  | nil=>exact ⟨[],[],rfl,.nil,trivial,trivial⟩
  | cons r w ih=>
    obtain ⟨pre,tail,eq,inc,act,free⟩:=ih (tail_min m)
    cases pre with
    | nil=>
      change w=tail at eq;subst tail
      change Free d (l+1) w at free
      cases r with
      | none=>exact ⟨[],none::w,rfl,.nil,trivial,free⟩
      | some t=>
        by_cases h:t<d+l
        · exact ⟨[t],w,rfl,by simp,⟨m.legal.1,h,trivial⟩,free⟩
        · exact ⟨[],some t::w,rfl,.nil,trivial,by change d+l≤t ∧ _;exact ⟨by omega,free⟩⟩
    | cons t pre=>
      change w=some t::(pre.map some++tail) at eq;subst w
      obtain ⟨u,rfl,ut⟩:=predecessor m act.2.1
      refine ⟨u::t::pre,tail,rfl,List.pairwise_cons.mpr ⟨?_,inc⟩,⟨m.legal.1,by have :=act.2.1;omega,act⟩,?_⟩
      · intro k hk;rcases List.mem_cons.mp hk with e|h
        · exact e ▸ ut
        · exact Nat.lt_trans ut ((List.pairwise_cons.mp inc).1 k h)
      · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using free

/-- This is exactly the integral order of the normalized Carlitz
coefficient g_i at rank d, multiplied by its binary Frobenius factor. -/
theorem cost_slope (l i d : Nat) : cost l (i+l) d=2^l*ThakurGauss.slope 2 d i := by
  induction d with
  | zero=>simp [cost,ThakurGauss.slope,ThakurGauss.gamma]
  | succ d ih=>
    rw [cost,ih]
    by_cases le : i≤d
    · simp only [ThakurGauss.slope,show d+1-i=(d-i)+1 by omega,ThakurGauss.gamma_step (by decide : 1<2),
        Nat.mul_add]
      unfold surcharge
      have ex : 2^(d+1+l)=2^(i+l)*2^(d-i+1) := by rw [←Nat.pow_add];congr 1;omega
      simp only [ex,Nat.mul_sub,Nat.mul_one]
      rw [Nat.pow_add,show 2^i*2^l=2^l*2^i from Nat.mul_comm ..,Nat.mul_assoc]
    · have sm : d+1≤i:=by omega
      have b:=Nat.pow_le_pow_right (by decide : 0<2) (show d+1+l≤i+l by omega)
      simp [ThakurGauss.slope,ThakurGauss.gamma,surcharge,Nat.sub_eq_zero_of_le sm,
        Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge le)),Nat.sub_eq_zero_of_le b]

private theorem active_bound {d l : Nat} {pre : List Nat} (active : Active d l pre) :
    ∀i∈pre,i+1<d+l+pre.length := by
  induction pre generalizing l with
  | nil=>simp
  | cons t ts ih=>
    intro i mem
    rcases List.mem_cons.mp mem with eq|h
    · have :=active.2.1;simp only [List.length_cons];omega
    · have b:=ih active.2.2 i h;simp only [List.length_cons];omega

private theorem sorted_count (w : List Nat) (inc : w.Pairwise (·<·)) (i : Nat) :
    w.count i=if i∈w then 1 else 0 := by
  induction w with
  | nil=>simp
  | cons t ws ih=>
    by_cases eq:i=t
    · subst t;have no : i∉ws:=fun e=>Nat.lt_irrefl _ ((List.pairwise_cons.mp inc).1 i e)
      simp [List.count_cons,no,List.count_eq_zero.mpr no]
    · simp [List.count_cons,eq,Ne.symm eq,ih (List.pairwise_cons.mp inc).2]

private theorem close_range {n : Nat} {w : List Nat} (inc : w.Pairwise (·<·)) (cap : ∀t∈w,t<n) :
    ∃z, z.Pairwise (·<·) ∧ (∀i∈z,i<n) ∧ w.length+z.length=n ∧
      Packets.raw 2 w+Packets.raw 2 z+1=2^n := by
  let f:=fun i=>decide (i∈w)
  let lo:=(List.range n).filter f
  let z:=(List.range n).filter (fun i=> !f i)
  have inc0 := (List.pairwise_lt_range (n:=n)).filter f
  have perm : lo.Perm w := by
    apply List.perm_iff_count.mpr;intro i
    rw [sorted_count lo inc0,sorted_count w inc]
    have same : i∈lo ↔ i∈w := by simp [lo,f];exact cap i
    simp only [same]
  have full : (lo++z).Perm (List.range n) := List.filter_append_perm f _
  have equal :=full.length_eq
  rw [List.length_append,List.length_range,perm.length_eq] at equal
  refine ⟨z,List.pairwise_lt_range.filter _,fun i m=>List.mem_range.mp (List.mem_filter.mp m).1,equal,?_⟩
  have raw :=ExtensionGrowth.raw_perm 2 full
  rw [Packets.raw_join,ExtensionGrowth.raw_perm 2 perm] at raw
  rw [raw]
  induction n with
  | zero=>rfl
  | succ n ih=>
    have rec (k : Nat) : Packets.raw 2 (List.range k)+1=2^k := by
      induction k with
      | zero=>rfl
      | succ k h=>rw [List.range_succ,Packets.raw_join,Nat.pow_succ]
                  change Packets.raw 2 (List.range k)+(2^k+0)+1=2^k*2;omega
    exact rec _

private theorem free_dvd {d l : Nat} {w : List Row} (free : Free d l w) :
    2^(d+l)∣mass w := by
  induction w generalizing l with
  | nil=>exact Nat.dvd_zero _
  | cons r w ih=>
    have dv : 2^(d+l)∣2^(d+(l+1)):=Nat.pow_dvd_pow 2 (by omega)
    cases r with
    | none=>exact Nat.dvd_trans dv (ih free)
    | some t=>exact Nat.dvd_add (Nat.pow_dvd_pow 2 free.1) (Nat.dvd_trans dv (ih free.2))

theorem mass_split (low : List Nat) (rest : List Row) :
    mass (low.map some++rest)=Packets.raw 2 low+mass rest := by
  induction low with
  | nil=>simp [Packets.raw,Packets.total]
  | cons i low ih=>simp only [List.map_cons,List.cons_append,mass,ih];exact (Nat.add_assoc (2^i) (Packets.raw 2 low) (mass rest)).symm

/-- The top digit boundary in every minimizing row selection gives precisely the
genuine C_d(a). The residual index a′ equals a+sum of the minimizing Sheats
packets divided by 2^(d+k), where k is the length of the forced run. -/
theorem normal_index {d : Nat} (w : List Row) (m : Minimal d 0 w) :
    ∃ pre : List Nat,∃tail : List Row,∃B : Nat,
      w=pre.map some++tail ∧ pre.Pairwise (·<·) ∧ Active d 0 pre ∧ Free d pre.length tail ∧
      mass tail=2^(d+pre.length)*B ∧ BinaryShape.after (mass w+1) d=2^(d+pre.length)*(B+1) := by
  obtain ⟨pre,tail,split,inc,active,free⟩:=normal w m
  simp only [Nat.zero_add] at free
  let n:=d+pre.length
  have ab : ∀i∈pre,i<n := fun i mem=>by have:=active_bound active i mem;dsimp [n];omega
  obtain ⟨z,zi,zb,len,v⟩:=close_range inc ab
  obtain ⟨B,be⟩:=free_dvd free
  refine ⟨pre,tail,B,split,inc,active,free,be,?_⟩
  have val : mass w+1+Packets.raw 2 z=2^n*(B+1) := by rw [split,mass_split,be,Nat.mul_succ];change Packets.raw 2 pre+2^n*B+1+Packets.raw 2 z=2^n*B+2^n;omega
  have zl : z.length=d := by dsimp [n] at len;omega
  have a:=BinaryShape.after_take_multiple (Nat.succ_pos _) z zi val
    (fun i mem=>Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i+1≤n by have:=zb i mem;omega)) (Nat.dvd_mul_right ..)) d (by omega)
  rw [←zl,List.take_length] at a
  exact (zl ▸ a).trans val

theorem free_zero {d l : Nat} {w : List Row} (f : Free d l w) : expense d l w=0 := by
  induction w generalizing l with
  | nil=>rfl
  | cons r w ih=>
    cases r with
    | none=>exact ih f
    | some t=>
      have dv:=f.1
      change cost l t d+expense d (l+1) w=0
      rw [ih f.2,Nat.add_zero,cost_sum]
      have z : ∀ k,k≤d→sum k (fun j=>surcharge j l t)=0 := by
        intro k;induction k with
        | zero=>intro _;rfl
        | succ k ih=>intro le;rw [sum,ih (by omega),Nat.zero_add,surcharge]
                     exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact z d (Nat.le_refl _)

theorem pre_expense (d l : Nat) (pre : List Nat) (tail : List Row) :
    expense d l (pre.map some++tail)=expense d l (pre.map some)+expense d (l+pre.length) tail := by
  induction pre generalizing l with
  | nil=>simp [expense]
  | cons i pre ih=>
    simp only [List.map_cons,List.cons_append,expense,ih,List.length_cons]
    rw [show l+1+pre.length=l+(pre.length+1) by omega,Nat.add_assoc]

theorem top_and_low {d : Nat} (dp : 0<d) {w : List Row} {pre : List Nat} {tail : List Row}
    (split : w=pre.map some++tail) (inc : pre.Pairwise (·<·)) (act : Active d 0 pre)
    (free : Free d pre.length tail) :
    let n:=d+pre.length
    let A:=mass w+1
    let c:=BinaryShape.after A d
    2^(n-1)≤c-A ∧ c-A<2^n ∧ Packets.raw 2 pre=mass w%2^n := by
  let n:=d+pre.length
  have np : 0<n := by dsimp [n];omega
  have nstep : 2^n=2*2^(n-1) := by conv=>lhs;rw [show n=n-1+1 by omega,Nat.pow_succ']
  have ab : ∀i∈pre,i<n-1 := fun i mem=>by have:=active_bound act i mem;dsimp [n];omega
  have range:=SheatsExchange.low_raw (by decide : 1<2) (n-1) pre ab (fun i=>by rw [sorted_count pre inc];split <;> decide)
  obtain ⟨z,zi,zb,len,v⟩:=close_range (n:=n) inc (fun i mem=>Nat.lt_of_lt_of_le (ab i mem) (Nat.sub_le ..))
  obtain ⟨B,be⟩:=free_dvd free
  change mass tail=2^n*B at be
  have val : mass w+1+Packets.raw 2 z=2^n*(B+1) := by rw [split,mass_split,be,Nat.mul_succ];omega
  have zl : z.length=d:=by dsimp [n] at len;omega
  have y:=BinaryShape.after_take_multiple (Nat.succ_pos _) z zi val
    (fun i mem=>Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i+1≤n by have:=zb i mem;omega)) (Nat.dvd_mul_right ..)) d (by omega)
  rw [←zl,List.take_length,zl] at y
  change 2^(n-1)≤BinaryShape.after (mass w+1) d-(mass w+1) ∧
    BinaryShape.after (mass w+1) d-(mass w+1)<2^n ∧ _ 
  rw [y];refine ⟨by omega,by omega,?_⟩
  change Packets.raw 2 pre=mass w%2^n
  rw [split,mass_split,be,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem same_run {d : Nat} (dp : 0<d) {u v : List Row} {a b : List Nat} {s t : List Row}
    (massEq : mass u=mass v) (eu : u=a.map some++s) (ev : v=b.map some++t)
    (ia : a.Pairwise (·<·)) (ib : b.Pairwise (·<·)) (aa : Active d 0 a) (ab : Active d 0 b)
    (fs : Free d a.length s) (ft : Free d b.length t) : a=b := by
  obtain ⟨al,ah,av⟩:=top_and_low dp eu ia aa fs
  obtain ⟨bl,bh,bv⟩:=top_and_low dp ev ib ab ft
  rw [←massEq] at bl bh bv
  have length : a.length=b.length := by
    by_cases lt:a.length<b.length
    · have :=Nat.pow_le_pow_right (by decide : 0<2) (show d+a.length≤d+b.length-1 by omega);omega
    by_cases rt:b.length<a.length
    · have :=Nat.pow_le_pow_right (by decide : 0<2) (show d+b.length≤d+a.length-1 by omega);omega
    omega
  rw [←length,←av] at bv
  apply List.Perm.eq_of_sorted (le:=(·≤·)) (fun x y _ _ u v=>by omega)
    (ia.imp (fun h=>Nat.le_of_lt h)) (ib.imp (fun h=>Nat.le_of_lt h))
  apply List.perm_iff_count.mpr;intro i
  have digits (w : List Nat) (inc : w.Pairwise (·<·)) :
      Packets.digit 2 (Packets.raw 2 w) i=w.count i := by
    have fits : Packets.fits 2 1 w := by
      intro j;change Packets.digit 2 0 j+w.count j<2
      simp only [Packets.digit,Nat.zero_div,Nat.zero_mod,Nat.zero_add,sorted_count w inc];split <;> decide
    simpa [Packets.digit] using Packets.raw_digits (by decide : 1<2) 1 w fits i
  rw [←digits a ia,←digits b ib,bv]

end MZV.ThakurVisibility.BinaryChart
