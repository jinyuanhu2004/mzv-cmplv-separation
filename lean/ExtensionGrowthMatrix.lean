import ExtensionGrowth

/-! Among minimizers, the numbers of digit units in each residue class
in each row determine the entries of the vector uniquely. -/
namespace MZV.ExtensionGrowth

open Packets GeneralGrowth

def residues (f r : Nat) (xs : List Nat) := xs.filter (fun i => i%f == r)

def InitialDigits (p f N : Nat) (xs : List Nat) : Prop :=
  (∀ i, xs.count i ≤ digit p N i) ∧
    ∀ x y, x<y → x%f=y%f → y∈xs → xs.count x=digit p N x

private theorem perm_of_le {xs ys : List Nat} (len : xs.length=ys.length)
    (le : ∀ i,xs.count i≤ys.count i) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    have ha : a∈ys := by
      have hh := le a
      simp only [List.count_cons,beq_self_eq_true,if_true] at hh
      exact List.count_pos_iff.mp (by omega)
    have per := List.perm_cons_erase ha
    have eq (i : Nat) := per.count_eq i
    have rem : xs.Perm (ys.erase a) := by
      apply ih
      · have lng := per.length_eq
        simp only [List.length_cons] at len lng
        omega
      · intro i
        have h := le i
        rw [eq i] at h
        simp only [List.count_cons] at h
        omega
    exact (rem.cons a).trans per.symm

private theorem scarcity {f x : Nat} {xs ys : List Nat}
    (hl : (residues f (x%f) xs).length=(residues f (x%f) ys).length)
    (h : ys.count x < xs.count x) : ∃y, y%f=x%f ∧ xs.count y<ys.count y := by
  apply Classical.byContradiction
  intro bad
  have le : ∀ i, (residues f (x%f) ys).count i ≤ (residues f (x%f) xs).count i := by
    intro i
    by_cases hi : i%f=x%f
    · have hh : ys.count i≤xs.count i := by
        apply Nat.le_of_not_lt
        intro z
        exact bad ⟨i,hi,by omega⟩
      simpa [residues,List.count_filter,hi] using hh
    · have ey : i∉residues f (x%f) ys := by simp [residues,hi]
      simp [List.count_eq_zero.mpr ey]
  have eq := (perm_of_le hl.symm le).count_eq x
  simp [residues,List.count_filter] at eq
  omega

/-- An initial selection in each exponent residue is uniquely specified by
the cardinalities of those selections. -/
theorem initial_perm {p f N : Nat} {xs ys : List Nat}
    (hx : InitialDigits p f N xs) (hy : InitialDigits p f N ys)
    (len : ∀r, (residues f r xs).length=(residues f r ys).length) : xs.Perm ys := by
  have le {as bs : List Nat} (ha : InitialDigits p f N as) (hb : InitialDigits p f N bs)
      (l : ∀r, (residues f r as).length=(residues f r bs).length) (x : Nat) :
      as.count x ≤ bs.count x := by
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨y,res,hh⟩ := scarcity (l (x%f)) h
    have ax : x∈as := List.count_pos_iff.mp (by omega)
    have by' : y∈bs := List.count_pos_iff.mp (by omega)
    rcases Nat.lt_trichotomy x y with lt|eq|gt
    · have hby := hb.2 x y lt res.symm by'
      have hax := ha.1 x
      omega
    · subst y; omega
    · have hax := ha.2 y x gt res ax
      have hby := hb.1 y
      omega
  exact List.perm_iff_count.mpr (fun i => Nat.le_antisymm (le hx hy len i)
    (le hy hx (fun r => (len r).symm) i))

theorem raw_perm (p : Nat) {xs ys : List Nat} (h : xs.Perm ys) : raw p xs=raw p ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (p^a + ·) ih
  | swap a b xs => change p^b+(p^a+_)=p^a+(p^b+_); omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def Optimal (p f N : Nat) (rows : List (List Nat)) : Prop :=
  RowsFeasible p (p^f) N rows ∧ ∀ ys : List (List Nat), ys.length=rows.length →
    RowsFeasible p (p^f) N ys → offsetCost 0 (rows.map (raw p)) ≤ offsetCost 0 (ys.map (raw p))

private theorem rearrange {p f N : Nat} {a b : List Nat} (pre post : List (List Nat))
    (perm : a.Perm b) (opt : Optimal p f N (pre++a::post)) : Optimal p f N (pre++b::post) := by
  have value : raw p a=raw p b := raw_perm p perm
  constructor
  · constructor
    · intro r mr
      rcases (by simpa only [List.mem_append,List.mem_cons] using mr : r∈pre ∨ r=b ∨ r∈post) with h|h|h
      · exact opt.1.1 r (by simp [h])
      · subst r
        obtain ⟨ha,hd⟩ := opt.1.1 a (by simp)
        refine ⟨?_,value ▸ hd⟩
        intro eb
        have lend := perm.length_eq
        rw [eb] at lend
        exact ha (List.length_eq_zero_iff.mp lend)
      · exact opt.1.1 r (by simp [h])
    · intro k
      have cap := opt.1.2 k
      simpa only [List.flatten_append,List.flatten_cons,List.count_append,←perm.count_eq k] using cap
  · intro ys hl hy
    have h := opt.2 ys (by simpa using hl) hy
    simpa only [List.map_append,List.map_cons,value] using h

private theorem exclude_spare {p f N x y : Nat} (hp : 1<p) (hf : 0<f) (xy : x<y) (res : x%f=y%f)
    (pre post : List (List Nat)) (r : List Nat) (yr : y∈r) (opt : Optimal p f N (pre++r::post)) :
    (pre++r::post).flatten.count x = digit p N x := by
  have hcap := opt.1.2 x
  apply Nat.le_antisymm hcap
  apply Nat.le_of_not_lt
  intro lt
  have pm := List.perm_cons_erase yr
  have h := rearrange pre post pm opt
  have sp : (pre++(y::r.erase y)::post).flatten.count x < digit p N x := by
    simpa only [List.flatten_append,List.flatten_cons,List.count_append,←pm.count_eq x] using lt
  obtain ⟨fv,smaller⟩ := exchange_unused hp hf xy res pre post (r.erase y) h.1 sp
  have optimal := h.2 _ (by simp) fv
  omega

private theorem exclude_inversion {p f N x y : Nat} (hp : 1<p) (hf : 0<f) (xy : x<y) (res : x%f=y%f)
    (before mid after : List (List Nat)) (a b : List Nat) (hx : x∈a) (hy : y∈b)
    (opt : Optimal p f N (before++a::(mid++b::after))) : False := by
  have ha := rearrange before (mid++b::after) (List.perm_cons_erase hx) opt
  let a' := x::a.erase x
  have ha' : Optimal p f N ((before++a'::mid)++b::after) := by simpa [a',List.append_assoc] using ha
  have hb := rearrange (before++a'::mid) after (List.perm_cons_erase hy) ha'
  have h : Optimal p f N (before++(x::a.erase x)::(mid++(y::b.erase y)::after)) := by
    simpa [a',List.append_assoc] using hb
  obtain ⟨fv,smaller⟩ := exchange_inverted_rows hp hf xy res before mid after (a.erase x) (b.erase y) h.1
  have better := h.2 _ (by simp) fv
  omega

/-- Every suffix of a minimum takes an initial segment of the available
p-power exponents in each residue class modulo f. -/
theorem suffix_initial {p f N : Nat} (hp : 1<p) (hf : 0<f) (pre post : List (List Nat))
    (opt : Optimal p f N (pre++post)) : InitialDigits p f N post.flatten := by
  constructor
  · intro i
    have hc := opt.1.2 i
    rw [List.flatten_append,List.count_append] at hc
    omega
  · intro x y xy res hy
    obtain ⟨b,hb,hyb⟩ := List.mem_flatten.mp hy
    obtain ⟨post',after,ep,_⟩ := List.eq_append_cons_of_mem hb
    subst post
    by_cases full : x∈pre.flatten
    · obtain ⟨a,ha,hxa⟩ := List.mem_flatten.mp full
      obtain ⟨before,pre',eb,_⟩ := List.eq_append_cons_of_mem ha
      subst pre
      exact False.elim (exclude_inversion hp hf xy res before (pre'++post') after a b hxa hyb
        (by simpa [List.append_assoc] using opt))
    · have eq := exclude_spare hp hf xy res (pre++post') after b hyb
        (by simpa [List.append_assoc] using opt)
      have no := List.count_eq_zero.mpr full
      simpa [List.flatten_append,List.count_append,no,Nat.add_assoc] using eq

def matrix (f : Nat) (rows : List (List Nat)) : List (Nat → Nat) :=
  rows.map (fun row r => (residues f r row).length)

private theorem same_total_residues (f : Nat) (as bs : List (List Nat)) (h : matrix f as=matrix f bs) (r : Nat) :
    (residues f r as.flatten).length=(residues f r bs.flatten).length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [matrix]
  | cons a as ih =>
    cases bs with
    | nil => simp [matrix] at h
    | cons b bs =>
      obtain ⟨he,ht⟩ := List.cons.inj h
      have eq := congrFun he r
      have rec := ih bs ht
      simp only [residues,List.flatten_cons,List.filter_append,List.length_append] at eq rec ⊢
      omega

/-- Two optimal allocations with identical row-by-residue multiplicities
have identical integer parts. -/
theorem optimal_vectors_eq_of_matrix_eq {p f N : Nat} (hp : 1<p) (hf : 0<f)
    (as bs : List (List Nat)) (oa : Optimal p f N as) (ob : Optimal p f N bs)
    (m : matrix f as=matrix f bs) : as.map (raw p)=bs.map (raw p) := by
  suffices general : ∀ (rows other pre pre' : List (List Nat)), Optimal p f N (pre++rows) →
      Optimal p f N (pre'++other) → matrix f rows=matrix f other →
      rows.map (raw p)=other.map (raw p) by
    exact general as bs [] [] oa ob m
  intro rows
  induction rows with
  | nil =>
    intro other _ _ _ _ mh
    cases other <;> simp_all [matrix]
  | cons a rows ih =>
    intro other pre pre' opt opt' mh
    cases other with
    | nil => simp [matrix] at mh
    | cons b other =>
      have ht := (List.cons.inj mh).2
      have pa : Optimal p f N ((pre++[a])++rows) := by simpa [List.append_assoc] using opt
      have pb : Optimal p f N ((pre'++[b])++other) := by simpa [List.append_assoc] using opt'
      have totalEq := raw_perm p (initial_perm (suffix_initial hp hf pre _ opt)
        (suffix_initial hp hf pre' _ opt') (same_total_residues f _ _ mh))
      have tailEq := raw_perm p (initial_perm (suffix_initial hp hf _ _ pa)
        (suffix_initial hp hf _ _ pb) (same_total_residues f _ _ ht))
      simp only [List.flatten_cons,raw_join] at totalEq
      simp only [List.map_cons,ih other _ _ pa pb ht]
      congr 1
      omega

private theorem min_exists {P : Nat → Prop} (h : ∃n,P n) : ∃n,P n ∧ ∀m,P m → n≤m := by
  obtain ⟨t,ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lower : ∃s,s<t ∧ P s
    · obtain ⟨s,hs,hp⟩ := lower
      exact ih s hs hp
    · exact ⟨t,ht,fun m hm => Nat.le_of_not_lt (fun lt => lower ⟨m,lt,hm⟩)⟩

/-- This is the remaining extension-field assertion. The competing
multiplicities refer to residue classes, so all permutations of digit units
in the same class have already been eliminated. -/
def OptimalMatrixUnique (p f : Nat) : Prop :=
  ∀ N (as bs : List (List Nat)), as.length=bs.length → Optimal p f N as → Optimal p f N bs →
    matrix f as=matrix f bs

theorem finite_minimum_of_matrix_unique {p f : Nat} (hp : 1<p) (hf : 0<f)
    (H : OptimalMatrixUnique p f) : FiniteUniqueMinimum p (p^f) := by
  intro N d feasible
  obtain ⟨ks,hk,hv⟩ := feasible
  obtain ⟨rs,hr,hv'⟩ := parts_to_rows hp ks hv
  let cost (rows : List (List Nat)) := offsetCost 0 (rows.map (raw p))
  let P (n : Nat) := ∃ rows : List (List Nat), rows.length=d ∧ RowsFeasible p (p^f) N rows ∧ cost rows=n
  have rl : rs.length=d := by simpa [←hr] using hk
  obtain ⟨n,⟨opt,ol,ov,oc⟩,small⟩ := min_exists (P:=P) ⟨_,rs,rl,hv',rfl⟩
  have best : Optimal p f N opt :=
    ⟨ov,fun ys hl hy => by
      change cost opt ≤ cost ys
      rw [oc]
      exact small _ ⟨ys,hl.trans ol,hy,rfl⟩⟩
  refine ⟨opt.map (raw p),by simp [ol],rows_to_parts hp _ ov,?_⟩
  intro ys hy fy
  obtain ⟨ss,es,fv⟩ := parts_to_rows hp ys fy
  have sl : ss.length=opt.length := by simpa [←es,ol] using hy
  have v := best.2 ss sl fv
  rw [es] at v
  refine ⟨v,?_⟩
  intro tie
  have ob : Optimal p f N ss := ⟨fv,fun zz zl zf => by
    rw [es,tie]
    exact best.2 zz (zl.trans sl) zf⟩
  rw [←es]
  exact optimal_vectors_eq_of_matrix_eq hp hf ss opt ob best (H N ss opt sl ob best)

end MZV.ExtensionGrowth
