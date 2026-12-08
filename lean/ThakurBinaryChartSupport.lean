import ThakurBinaryChartMinimum

namespace MZV.ThakurVisibility.BinaryChart
open Thakur CutoffRing Carlitz CarlitzSubspace FieldMoments FiniteFieldAverage

def shift (D : Nat) (w : List Row) := w.map (Option.map (D+·))

theorem shift_inj (D : Nat) {u v : List Row} (eq : shift D u=shift D v) : u=v := by
  have sh (w : List Row) : (shift D w).map (Option.map (·-D))=w := by
    induction w with
    | nil=>rfl
    | cons s w ih=>cases s <;> simp [shift,List.map_map,Function.comp_def,Nat.add_sub_cancel_left] at ih ⊢ <;> exact ih
  exact (sh u).symm.trans ((congrArg (List.map (Option.map (·-D))) eq).trans (sh v))

theorem shift_mass (D : Nat) (u : List Row) : mass (shift D u)=2^D*mass u := by
  induction u with
  | nil=>simp [shift,mass]
  | cons r u ih=>cases r with
    | none=>exact ih
    | some t=>change 2^(D+t)+mass (shift D u)=2^D*(2^t+mass u);rw [ih,Nat.mul_add,Nat.pow_add]

private theorem shift_free (d m l : Nat) {u : List Row} (leg : admissible l u) :
    Free d (m+l) (shift (d+m) u) := by
  induction u generalizing l with
  | nil=>trivial
  | cons s u ih=>
    cases s with
    | none=>exact ih (l+1) leg
    | some t=>exact ⟨by change d+(m+l)≤d+m+t;have:=leg.1;omega,ih (l+1) leg.2⟩

private theorem unshift (d m l : Nat) {w : List Row} (free : Free d (m+l) w) :
    ∃u,w=shift (d+m) u ∧ admissible l u := by
  induction w generalizing l with
  | nil=>exact ⟨[],rfl,trivial⟩
  | cons s w ih=>
    cases s with
    | none=>obtain ⟨u,rfl,leg⟩:=ih (l+1) free;exact ⟨none::u,rfl,leg⟩
    | some t=>
      obtain ⟨u,rfl,leg⟩:=ih (l+1) free.2
      have bd:=free.1
      exact ⟨some (t-(d+m))::u,by simp [shift,show d+m+(t-(d+m))=t by omega],by exact ⟨by omega,leg⟩⟩

private theorem free_legal {d l : Nat} {w : List Row} (f : Free d l w) : admissible l w := by
  induction w generalizing l with
  | nil=>trivial
  | cons r w ih=>cases r with
    | none=>exact ih f
    | some t=>exact ⟨by have:=f.1;omega,ih f.2⟩

private theorem pre_legal {d l : Nat} {pre : List Nat} {w : List Row}
    (act : Active d l pre) (leg : admissible (l+pre.length) w) : admissible l (pre.map some++w) := by
  induction pre generalizing l with
  | nil=>exact leg
  | cons t pre ih=>exact ⟨act.1,ih act.2.2 (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using leg)⟩

private theorem plan_nodup (H n l : Nat) : (plans H l n).Nodup := by
  induction n generalizing l with
  | zero=>simp [plans]
  | succ n ih=>
    have nu : (options H l).Nodup := by
      apply List.nodup_cons.mpr;refine ⟨by simp,?_⟩
      exact List.pairwise_map.mpr (List.nodup_range.imp (by intro x y ne eq;apply ne;simpa using eq))
    apply List.pairwise_flatMap.mpr;constructor
    · intro i _;exact List.pairwise_map.mpr ((ih (l+1)).imp (fun ne eq=>ne (List.cons.inj eq).2))
    · apply nu.imp;intro i j neq x hx y hy eq
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx;obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
      exact neq (List.cons.inj eq).1

private theorem perm_of_members {α : Type u} [DecidableEq α] (u v : List α) (nu : u.Nodup) (nv : v.Nodup)
    (mem : ∀x,x∈u↔x∈v) : u.Perm v := by
  have counts (w : List α) (nd : w.Nodup) (x : α) : w.count x=if x∈w then 1 else 0 := by
    induction w with
    | nil=>simp
    | cons a w ih=>
      by_cases e:x=a
      · subst a;rw [List.count_cons_self,List.count_eq_zero.mpr (List.nodup_cons.mp nd).1];simp
      · simp [List.count_cons,e,Ne.symm e,ih (List.nodup_cons.mp nd).2]
  exact List.perm_iff_count.mpr (fun x=>by simp only [counts u nu,counts v nv,mem])

def attach (d : Nat) (pre : List Nat) (w : List Row) :=
  pre.map some++shift (d+pre.length) w

/-- The minimum selections are in bijection with an entire ordinary set of
origin-packet selections at the smaller residual index B. -/
theorem support_permutation {d H L k : Nat} (dp : 0<d) (room : k<H) {v : List Row}
    (lv : v.length=L) (mv : mass v=k) (opt : Minimal d 0 v) {pre : List Nat} {tail : List Row} {B : Nat}
    (s : v=pre.map some++tail) (inc : pre.Pairwise (·<·)) (act : Active d 0 pre)
    (free : Free d pre.length tail) (rt : mass tail=2^(d+pre.length)*B) :
    ((plans H 0 L).filter (fun w=>decide (mass w=k ∧ expense d 0 w=expense d 0 v))).Perm
      (((plans H 0 (L-pre.length)).filter (fun u=>decide (mass u=B))).map (attach d pre)) := by
  let D:=d+pre.length
  have lm : pre.length+tail.length=L := by simpa [s] using lv
  have gm : Packets.raw 2 pre+2^D*B=k := by rw [s,mass_split,rt] at mv;exact mv
  have bound : B<H := by have:=Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide):0<2^D);omega
  have baseC : expense d 0 v=expense d 0 (pre.map some) := by
    rw [s,pre_expense,Nat.zero_add,free_zero free,Nat.add_zero]
  apply perm_of_members
  · exact (plan_nodup ..).filter _
  · apply List.pairwise_map.mpr
    apply ((plan_nodup H (L-pre.length) 0).filter _).imp
    intro x y ne eq;apply ne;apply shift_inj D
    exact List.append_cancel_left eq
  · intro w;constructor
    · intro h
      rcases List.mem_filter.mp h with ⟨inplan,ok⟩
      obtain ⟨mw,ct⟩:=of_decide_eq_true ok
      obtain ⟨lw,lg⟩:=plan_legal inplan
      have mn : Minimal d 0 w := ⟨lg,fun u lu gu mu=>by
        rw [ct];exact opt.least _ (lu.trans (lw.trans lv.symm)) gu (mu.trans (mw.trans mv.symm))⟩
      obtain ⟨pre',tail',sp,ord,ac,ft⟩:=normal w mn
      simp only [Nat.zero_add] at ft
      have eq:=same_run dp (mw.trans mv.symm) sp s ord inc ac act ft free
      subst pre'
      obtain ⟨u,ue,ul⟩:=unshift d pre.length 0 ft
      have sz : u.length=L-pre.length := by rw [sp,ue] at lw;simp [shift] at lw;omega
      have mU : mass u=B := by
        rw [sp,mass_split,ue,shift_mass] at mw
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide):0<2^D)
        change 2^D*mass u=2^D*B;change Packets.raw 2 pre+2^D*mass u=k at mw;omega
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨represents_all sz ul (by omega),by simp [mU]⟩,by rw [sp,ue];rfl⟩
    · intro h
      obtain ⟨u,iu,rfl⟩:=List.mem_map.mp h
      rcases List.mem_filter.mp iu with ⟨pu,good⟩
      have mu : mass u=B:=of_decide_eq_true good
      obtain ⟨su,lu⟩:=plan_legal pu
      have far:=shift_free d pre.length 0 lu
      simp only [Nat.add_zero] at far
      have size : (attach d pre u).length=L := by simp [attach,shift,su];omega
      have massV : mass (attach d pre u)=k := by rw [attach,mass_split,shift_mass,mu];exact gm
      have minV : expense d 0 (attach d pre u)=expense d 0 v := by
        rw [attach,pre_expense,Nat.zero_add,free_zero far,Nat.add_zero,baseC]
      exact List.mem_filter.mpr ⟨represents_all size (pre_legal act (by simpa using free_legal far)) (by omega),by simp [massV,minV]⟩

end MZV.ThakurVisibility.BinaryChart
