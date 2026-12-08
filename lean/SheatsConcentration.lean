import ExtensionGrowthMatrix

/-! Concentration of one exponent in a single q-even packet. A direct
two-packet proof of the redistribution used in Sheats, Propositions 4.6–4.7. -/
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

def Collected (input : List (List Nat)) (free : List Nat) (other : List (List Nat)) : Prop :=
  ∀ i, free.count i + other.flatten.count i = input.flatten.count i

private theorem concentrate_aux {p f x : Nat} (hp : 1<p) (hf : 0<f) (rows : List (List Nat))
    (carrier : List Nat) (hcar : packet p (p^f) carrier) (contains : x∈carrier)
    (valid : ∀r∈rows,packet p (p^f) r) (bound : carrier.count x+rows.flatten.count x<p) :
    ∃ new rest, packet p (p^f) new ∧ x∈new ∧ rest.length=rows.length ∧
      (∀r∈rest,packet p (p^f) r ∧ x∉r) ∧ Collected (carrier::rows) new rest := by
  induction rows generalizing carrier with
  | nil => exact ⟨carrier,[],hcar,contains,rfl,by simp,by intro i;simp [Collected]⟩
  | cons a rows ih =>
    have va := valid a (by simp)
    have vr : ∀r∈rows,packet p (p^f) r := fun r hr => valid r (by simp [hr])
    simp only [List.flatten_cons,List.count_append] at bound
    obtain ⟨out,nonempty,sub,div⟩ := packet_after_deletion hp hf carrier a hcar.1 va.1 hcar.2 va.2 x
      (by rw [List.count_append];omega)
    have avoid : x∉out := fun h => by have := sub.subset h;simp at this
    have sub' : out.Sublist (carrier++a) := sub.trans (List.filter_sublist ..)
    obtain ⟨rem,perm⟩ := sub'.exists_perm_append
    have balance (i : Nat) : carrier.count i+a.count i=out.count i+rem.count i := by
      simpa only [List.count_append] using perm.count_eq i
    have remx : x∈rem := by
      have be := balance x
      rw [List.count_eq_zero.mpr avoid] at be
      have pos := List.count_pos_iff.mpr contains
      exact List.count_pos_iff.mp (by omega)
    have remDiv : p^f-1 ∣ raw p rem := by
      have both : p^f-1 ∣ raw p (carrier++a) := by rw [raw_join];exact Nat.dvd_add hcar.2 va.2
      rw [raw_perm p perm,raw_join] at both
      exact (Nat.dvd_add_iff_right div).mpr both
    obtain ⟨new,rest,fv,mem,len,good,hits⟩ := ih rem ⟨fun e => by simp [e] at remx,remDiv⟩ remx vr (by
      have be := balance x; omega)
    refine ⟨new,out::rest,fv,mem,by simp [len],?_,?_⟩
    · intro r mr
      rcases List.mem_cons.mp mr with eq|m
      · exact eq ▸ ⟨⟨nonempty,div⟩,avoid⟩
      · exact good r m
    · intro i
      have h := hits i
      have be := balance i
      simp only [List.flatten_cons,List.count_append] at h ⊢
      omega

/-- One distinguished packet receives every occurrence of a chosen exponent. -/
theorem concentrate {p f x : Nat} (hp : 1<p) (hf : 0<f) (rows : List (List Nat))
    (valid : ∀r∈rows,packet p (p^f) r) (mem : x∈rows.flatten) (cap : rows.flatten.count x<p) :
    ∃ new rest, packet p (p^f) new ∧ x∈new ∧ rest.length+1=rows.length ∧
      (∀r∈rest,packet p (p^f) r ∧ x∉r) ∧ Collected rows new rest := by
  obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp mem
  obtain ⟨pre,post,er,_⟩ := List.eq_append_cons_of_mem hr
  subst rows
  have ord : (pre++r::post).Perm (r::(pre++post)) := List.perm_middle
  have flat := ord.flatten
  have eq (i : Nat) : (pre++r::post).flatten.count i = r.count i+(pre++post).flatten.count i := by
    simpa only [List.flatten_cons,List.count_append] using flat.count_eq i
  obtain ⟨new,rest,hn,mem,len,good,hits⟩ := concentrate_aux hp hf (pre++post) r (valid r hr) hm
    (fun t ht => valid t (by simpa only [List.mem_append,List.mem_cons] using (List.mem_append.mp ht).imp_right (Or.inr (a:=t=r)))) (eq x ▸ cap)
  refine ⟨new,rest,hn,mem,?_,good,?_⟩
  · have e := ord.length_eq; simp only [List.length_cons] at e; omega
  · intro i
    have h := hits i
    simpa only [eq i,List.flatten_cons,List.count_append] using h

theorem low_raw {p : Nat} (_hp : 1<p) (n : Nat) (xs : List Nat)
    (bound : ∀i∈xs,i<n) (cap : ∀i,xs.count i<p) : raw p xs<p^n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_lt_one
    | cons a xs => have bad := bound a (by simp);omega
  | succ n ih =>
    let ys := xs.filter (fun i => decide (i≠n))
    have low (i : Nat) (hi : i∈ys) : i<n := by
      have hh := List.mem_filter.mp hi
      have lt := bound i hh.1;have ne := of_decide_eq_true hh.2;omega
    have lower := ih ys low (fun i => Nat.lt_of_le_of_lt ((List.filter_sublist ..).count_le i) (cap i))
    have exactSum (as : List Nat) :
        raw p as=raw p (as.filter (fun i => decide (i≠n))) + as.count n*p^n := by
      induction as with
      | nil => simp [raw,total]
      | cons a as ih =>
        by_cases eq : a=n
        · subst a; simp [raw,total,List.count_cons,Nat.add_mul,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *;exact ih
        · have be : (a==n)=false := by simp [eq]
          change p^a+raw p as=_
          simp only [List.filter_cons,decide_eq_true_eq,if_pos eq,List.count_cons,be,Bool.false_eq_true,if_false,
            Nat.add_zero,ih]
          exact (Nat.add_assoc (p^a) _ _).symm
    have e := exactSum xs
    change raw p xs=raw p ys+_ at e
    have lim := Nat.mul_le_mul_right (p^n) (show xs.count n+1≤p from cap n)
    rw [Nat.succ_mul] at lim
    rw [Nat.pow_succ'];omega

theorem greatest (xs : List Nat) (ne : xs≠[]) : ∃j, j∈xs ∧ ∀k∈xs,k≤j := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    by_cases emp : as=[]
    · subst as;exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,bm,top⟩ := ih emp
      have m : max a b∈a::as := by
        by_cases le : a≤b
        · rw [Nat.max_eq_right le];simp [bm]
        · rw [Nat.max_eq_left (by omega)];simp
      exact ⟨max a b,m, fun k hk =>
        (List.mem_cons.mp hk).elim (fun e => e ▸ Nat.le_max_left ..)
          (fun h => Nat.le_trans (top k h) (Nat.le_max_right ..))⟩

theorem raw_flat_sum (p : Nat) (rows : List (List Nat)) :
    raw p rows.flatten=(rows.map (raw p)).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [raw_join,ih]

private theorem collected_raw {p : Nat} {rows : List (List Nat)} {r : List Nat} {rs : List (List Nat)}
    (h : Collected rows r rs) : raw p r+raw p rs.flatten=raw p rows.flatten := by
  rw [←raw_join]
  apply raw_perm
  exact List.perm_iff_count.mpr (fun i => by rw [List.count_append];exact h i)

theorem raw_mem (p : Nat) (xs : List Nat) {a : Nat} (h : a∈xs) : p^a≤raw p xs := by
  have pm := List.perm_cons_erase h
  rw [raw_perm p pm]
  exact Nat.le_add_right .. 

/-- In a carry-free partition into d+1 positive q-even packets one can
leave a single q-even packet unpaid so that the cost of the remaining
d packets, with weights 1,...,d, is strictly below the entire value. -/
theorem cheap_arrangement {p f : Nat} (hp : 1<p) (hf : 0<f) (d : Nat) (rows : List (List Nat))
    (len : rows.length=d+1) (good : ∀r∈rows,packet p (p^f) r) (cap : ∀i,rows.flatten.count i<p) :
    ∃ free rest, packet p (p^f) free ∧ rest.length=d ∧ (∀r∈rest,packet p (p^f) r) ∧
      Collected rows free rest ∧ offsetCost 0 (rest.map (raw p))<raw p rows.flatten := by
  have notNil : rows.flatten≠[] := by
    cases rows with
    | nil => simp at len
    | cons a rows =>
      have ne := (good a (by simp)).1
      cases a with
      | nil => exact False.elim (ne rfl)
      | cons b a => simp
  obtain ⟨x,hx,top⟩ := greatest rows.flatten notNil
  obtain ⟨free,rest,hfree,contains,rl,valid,count⟩ := concentrate hp hf rows good hx (cap x)
  have lenn : rest.length=d := by omega
  have vr : ∀r∈rest,packet p (p^f) r := fun r hr => (valid r hr).1
  have rc (i : Nat) : rest.flatten.count i<p := by have h := count i;have b := cap i;omega
  have low (i : Nat) (mem : i∈rest.flatten) : i<x := by
    have eq := count i
    have pos := List.count_pos_iff.mpr mem
    have prev : i∈rows.flatten := List.count_pos_iff.mp (by omega)
    have le := top i prev
    apply Nat.lt_of_le_of_ne le
    intro e
    subst i
    obtain ⟨a,ha,hm⟩ := List.mem_flatten.mp mem
    exact (valid _ ha).2 hm
  have lt : raw p rest.flatten < raw p free := Nat.lt_of_lt_of_le (low_raw hp x _ low rc) (raw_mem p free contains)
  have original := collected_raw (p:=p) count
  cases d with
  | zero =>
    have emp := List.length_eq_zero_iff.mp lenn
    subst rest
    refine ⟨free,[],hfree,rfl,by simp,count,?_⟩
    change 0 < raw p rows.flatten
    have hpos := Nat.pow_pos (n:=x) (by omega : 0<p)
    have bound := raw_mem p rows.flatten hx
    omega
  | succ d =>
    have recurse : ∃ free' rest', packet p (p^f) free' ∧ rest'.length=d ∧
        (∀r∈rest',packet p (p^f) r) ∧ Collected rest free' rest' ∧
        offsetCost 0 (rest'.map (raw p))<raw p rest.flatten := by
      exact cheap_arrangement hp hf d rest lenn vr rc
    obtain ⟨r,rs,v,l,w,col,cost⟩ := recurse
    refine ⟨free,r::rs,hfree,by simp [l],?_,?_,?_⟩
    · intro a ha
      exact (List.mem_cons.mp ha).elim (fun e => e ▸ v) (w a)
    · intro i
      have h := count i
      have g := col i
      simp only [List.flatten_cons,List.count_append]
      omega
    · change offsetCost 0 (raw p r::rs.map (raw p))<_
      rw [PrimeGrowth.cost_cons,List.sum_cons,←raw_flat_sum,collected_raw col]
      omega
termination_by d

/-- The paid rows in a minimizing allocation cannot jointly be decomposed
into one more positive q-even packet. -/
theorem no_refinement {p f N : Nat} (hp : 1<p) (hf : 0<f) (rows : List (List Nat))
    (opt : Optimal p f N rows) (ref : List (List Nat)) (good : ∀r∈ref,packet p (p^f) r)
    (same : ref.flatten.Perm rows.flatten) : ref.length≠rows.length+1 := by
  intro len
  have cap (i : Nat) : ref.flatten.count i<p := by
    rw [same.count_eq];exact Nat.lt_of_le_of_lt (opt.1.2 i) (Nat.mod_lt _ (by omega))
  obtain ⟨free,rest,_,hlen,vr,cc,strict⟩ := cheap_arrangement hp hf _ ref len good cap
  have feasible : RowsFeasible p (p^f) N rest := ⟨vr,fun i => by
    have hh := cc i; rw [same.count_eq] at hh;have cap := opt.1.2 i;omega⟩
  have lower := opt.2 rest hlen feasible
  have sumCost (ns : List Nat) : ns.sum≤offsetCost 0 ns := by
    cases ns with
    | nil => exact Nat.le_refl _
    | cons a as => rw [PrimeGrowth.cost_cons];exact Nat.le_add_right ..
  rw [raw_perm p same,raw_flat_sum] at strict
  have z := sumCost (rows.map (raw p))
  omega

end MZV.SheatsExchange
