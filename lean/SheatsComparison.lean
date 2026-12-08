import SheatsCapacity
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

def InPool (p f : Nat) (xs : List Nat) (rows : List (List Nat)) : Prop :=
  (∀r∈rows,packet p (p^f) r) ∧ ∀i,rows.flatten.count i≤xs.count i

def cost (p : Nat) (rows : List (List Nat)) := offsetCost 0 (rows.map (raw p))

def Best (p f : Nat) (xs : List Nat) (rows : List (List Nat)) : Prop :=
  InPool p f xs rows ∧ ∀ys : List (List Nat), ys.length=rows.length →
    InPool p f xs ys → cost p rows ≤ cost p ys

/-- A failure of the assertion that a cost optimum minimizes the total
value of its paid packets. -/
def Bad (p f : Nat) (xs : List Nat) (d : Nat) : Prop :=
  ∃ a b : List (List Nat), a.length=d ∧ b.length=d ∧ Best p f xs a ∧
    InPool p f xs b ∧ raw p b.flatten<raw p a.flatten

def CountBound (p : Nat) (xs : List Nat) := ∀i,xs.count i<p

theorem extra {as bs : List Nat} (cap : ∀i,as.count i≤bs.count i) :
    ∃ free : List Nat, bs.Perm (free++as) := by
  induction as generalizing bs with
  | nil => exact ⟨bs,by simp⟩
  | cons a as ih =>
    have v := cap a
    simp only [List.count_cons,beq_self_eq_true,if_true] at v
    have mem : a∈bs := List.count_pos_iff.mp (by omega)
    have e := List.perm_cons_erase mem
    have bound (i : Nat) : as.count i≤(bs.erase a).count i := by
      have hh := cap i
      rw [e.count_eq] at hh;simp only [List.count_cons] at hh;omega
    obtain ⟨fs,pr⟩ := ih bound
    exact ⟨fs,(e.trans (pr.cons a)).trans List.perm_middle.symm⟩

theorem budget_digits {p : Nat} (hp : 1<p) (xs : List Nat) (cap : CountBound p xs) (i : Nat) :
    digit p (raw p xs) i=xs.count i := by
  have fits' : fits p 1 xs := fun j => by simpa [digit] using cap j
  simpa [digit] using raw_digits hp 1 xs fits' i

theorem optimal_at {p f : Nat} (hp : 1<p) (xs : List Nat) (cap : CountBound p xs)
    (rows : List (List Nat)) : Best p f xs rows ↔ Optimal p f (raw p xs) rows := by
  have rel (rs : List (List Nat)) : InPool p f xs rs ↔ RowsFeasible p (p^f) (raw p xs) rs := by
    simp only [InPool,RowsFeasible,budget_digits hp xs cap]
  constructor
  · intro h;exact ⟨(rel _).mp h.1,fun r l v => h.2 _ l ((rel _).mpr v)⟩
  · intro h;exact ⟨(rel _).mpr h.1,fun r l v => h.2 _ l ((rel _).mp v)⟩

theorem free_erase {p f : Nat} {U F : List Nat} {rs : List (List Nat)}
    (pr : U.Perm (F++rs.flatten)) {x : Nat} (xf : x∈F)
    (best : Best p f U rs) : Best p f (U.erase x) rs := by
  have mx : x∈U := pr.mem_iff.mpr (List.mem_append_left _ xf)
  have er := List.perm_cons_erase mx
  refine ⟨⟨best.1.1,?_⟩,?_⟩
  · intro i
    have eq := pr.count_eq i;rw [List.count_append] at eq
    have ee := er.count_eq i
    simp only [List.count_cons,beq_iff_eq] at ee
    split at ee <;> rename_i h
    · subst i;have pos := List.count_pos_iff.mpr xf;omega
    · omega
  · intro r len val
    exact best.2 r len ⟨val.1,fun i => Nat.le_trans (val.2 i) (List.erase_sublist.count_le i)⟩

theorem spent_div {p f : Nat} (rs : List (List Nat)) (h : ∀r∈rs,packet p (p^f) r) :
    p^f-1∣raw p rs.flatten := by
  induction rs with
  | nil => exact Nat.dvd_zero _
  | cons a rs ih =>
    rw [List.flatten_cons,raw_join];exact Nat.dvd_add (h a (by simp)).2 (ih (fun r hr => h r (by simp [hr])))

structure Witness (p f d : Nat) (U : List Nat) where
  A : List (List Nat)
  B : List (List Nat)
  F : List Nat
  G : List Nat
  aLen : A.length=d
  bLen : B.length=d
  best : Best p f U A
  other : InPool p f U B
  aBal : U.Perm (F++A.flatten)
  bBal : U.Perm (G++B.flatten)
  better : raw p B.flatten<raw p A.flatten

theorem witness_of_bad {p f d : Nat} {U : List Nat} (bad : Bad p f U d) :
    Nonempty (Witness p f d U) := by
  obtain ⟨a,b,al,bl,ba,bv,lt⟩ := bad
  obtain ⟨F,af⟩ := extra ba.1.2
  obtain ⟨G,bg⟩ := extra bv.2
  exact ⟨⟨a,b,F,G,al,bl,ba,bv,af,bg,lt⟩⟩

theorem free_better {p f d : Nat} {U : List Nat} (w : Witness p f d U) :
    raw p w.F<raw p w.G := by
  have a := raw_perm p w.aBal
  have b := raw_perm p w.bBal
  have h := w.better
  rw [raw_join] at a b
  omega

theorem free_nonempty {p f d : Nat} (hp : 1<p) (hf : 0<f)
    {U : List Nat} (cap : CountBound p U) (w : Witness p f d U) : w.F≠[] := by
  intro empty
  have a := w.aBal
  rw [empty,List.nil_append] at a
  have ref : (w.G::w.B).flatten.Perm w.A.flatten := w.bBal.symm.trans a
  have vg : packet p (p^f) w.G := by
    constructor
    · intro z;have v := free_better w;rw [z] at v;exact Nat.not_lt_zero _ v
    · have h := spent_div w.A w.best.1.1
      rw [←raw_perm p ref, List.flatten_cons, raw_join] at h
      exact (Nat.dvd_add_iff_left (spent_div w.B w.other.1)).mpr h
  apply no_refinement hp hf w.A ((optimal_at hp U cap w.A).mp w.best) (w.G::w.B) ?_ ref
  · simp [w.aLen,w.bLen]
  · intro r hr;exact (List.mem_cons.mp hr).elim (fun e => e ▸ vg) (w.other.1 r)

theorem disjoint_free {p f d : Nat} {U : List Nat} (w : Witness p f d U)
    (smaller : ∀V : List Nat,V.Sublist U → V.length<U.length → ¬Bad p f V d) {x : Nat} (xf : x∈w.F) :
    x∉w.G := by
  intro xg
  have best := free_erase w.aBal xf w.best
  have view (i : Nat) : w.B.flatten.count i≤(U.erase x).count i := by
    have h := w.bBal.count_eq i
    rw [List.count_append] at h
    have z := List.count_pos_iff.mpr xg
    by_cases eq : i=x
    · subst i;rw [List.count_erase_self];omega
    · rw [List.count_erase_of_ne eq];omega
  have mem : x∈U := w.aBal.mem_iff.mpr (List.mem_append_left _ xf)
  have length := (List.perm_cons_erase mem).length_eq
  exact smaller (U.erase x) List.erase_sublist (by simp only [List.length_cons] at length;omega)
    ⟨w.A,w.B,w.aLen,w.bLen,best,⟨w.other.1,view⟩,w.better⟩

theorem high_free {p f d : Nat} (hp : 1<p) {U : List Nat} (cap : CountBound p U)
    (w : Witness p f d U) (smaller : ∀V : List Nat,V.Sublist U → V.length<U.length → ¬Bad p f V d) :
    ∃y, y∈w.G ∧ (∀x∈w.F,x<y) ∧ raw p w.F<p^y := by
  have more := free_better w
  have ne : w.G≠[] := by intro e;rw [e] at more;exact Nat.not_lt_zero _ more
  obtain ⟨y,ym,top⟩ := greatest _ ne
  have caps (F : List Nat) (rs : List (List Nat)) (pr : U.Perm (F++rs.flatten)) (i : Nat) : F.count i<p := by
    have c := pr.count_eq i;rw [List.count_append] at c;have h := cap i;omega
  have gb := low_raw hp (y+1) _ (fun i hi => Nat.lt_succ_of_le (top i hi)) (caps _ _ w.bBal)
  have bound (x : Nat) (xf : x∈w.F) : x<y := by
    by_cases eq : x=y
    · exact False.elim (disjoint_free w smaller xf (eq ▸ ym))
    · apply Nat.lt_of_not_ge
      intro z
      have hh := Nat.pow_le_pow_right (by omega : 0<p) (show y+1≤x by omega)
      have hx := raw_mem p _ xf
      omega
  exact ⟨y,ym,bound,low_raw hp y _ bound (caps _ _ w.aBal)⟩

theorem incompatible_pair {p f d : Nat} (hp : 1<p) {U : List Nat} (w : Witness p f d U)
    (smaller : ∀V : List Nat,V.Sublist U → V.length<U.length → ¬Bad p f V d) {x y : Nat}
    (xf : x∈w.F) (yg : y∈w.G) (high : raw p w.F<p^y) : ¬Holds p f d ((U.erase x).erase y) := by
  rintro ⟨rs,rl,rg,rc⟩
  have neq : x≠y := fun eq => disjoint_free w smaller xf (eq ▸ yg)
  have ym : y∈U := w.bBal.mem_iff.mpr (List.mem_append_left _ yg)
  have xm : x∈U := w.aBal.mem_iff.mpr (List.mem_append_left _ xf)
  have ym' : y∈U.erase x := by
    apply List.count_pos_iff.mp;rw [List.count_erase_of_ne (Ne.symm neq)]
    exact List.count_pos_iff.mpr ym
  obtain ⟨fr,pr⟩ := extra rc
  have v := raw_perm p pr
  rw [raw_join] at v
  have e1 := raw_perm p (List.perm_cons_erase xm)
  have e2 := raw_perm p (List.perm_cons_erase ym')
  change raw p U=p^x+raw p (U.erase x) at e1
  change raw p (U.erase x)=p^y+raw p ((U.erase x).erase y) at e2
  have e3 := raw_perm p w.aBal;rw [raw_join] at e3
  have best := free_erase w.aBal xf w.best
  have len := (List.perm_cons_erase xm).length_eq
  exact smaller (U.erase x) List.erase_sublist (by simp only [List.length_cons] at len;omega)
    ⟨w.A,rs,w.aLen,rl,best,⟨rg,fun i => Nat.le_trans (rc i) (List.erase_sublist.count_le i)⟩,by omega⟩

end MZV.SheatsExchange


