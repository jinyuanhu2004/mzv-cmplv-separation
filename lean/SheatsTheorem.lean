import SheatsOptimality

/-! The no-carry minimum theorem of Carlitz–Sheats.  The case of an
arbitrary prime-power field uses the exchange argument in §§5–7 of
J. Sheats, *The Riemann Hypothesis for the Goss zeta function for
F_q[T]* (J. Number Theory 71 (1998), 121–157). -/
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth PacketCoefficients

theorem no_bad {p f : Nat} (hp : 1<p) (hf : 0<f) (d : Nat)
    (U : List Nat) (cap : CountBound p U) : ¬Bad p f U d := by
  let n := U.length
  have bySize (n : Nat) (U : List Nat) (len : U.length=n) (cap : CountBound p U) : ¬Bad p f U d := by
    induction n using Nat.strongRecOn generalizing U with
    | ind n ih =>
      intro bad
      obtain ⟨w⟩ := witness_of_bad bad
      obtain ⟨I⟩ := make_interval hp hf cap w (fun V sub small =>
        ih V.length (by omega) V rfl (fun i => Nat.lt_of_le_of_lt (sub.count_le i) (cap i)))
      have strict := I.shallower hp hf cap
      have le := w.best.2 _ ((I.candidate_length hp hf).trans w.aLen.symm) (I.candidate_feasible hp hf)
      omega
  exact bySize n U rfl cap

theorem same_total {p f : Nat} (hp : 1<p) (hf : 0<f) (U : List Nat) (cap : CountBound p U)
    (A B : List (List Nat)) (len : A.length=B.length) (a : Best p f U A) (b : Best p f U B) :
    raw p A.flatten=raw p B.flatten := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun lt => no_bad hp hf _ U cap ⟨A,B,rfl,len.symm,a,b.1,lt⟩)
  · exact Nat.le_of_not_lt (fun lt => no_bad hp hf _ U cap ⟨B,A,rfl,len,b,a.1,lt⟩)

theorem cost_cons (p : Nat) (a : List Nat) (rs : List (List Nat)) :
    cost p (a::rs)=raw p (a::rs).flatten+cost p rs := by
  change offsetCost 0 (raw p a::rs.map (raw p))=_
  rw [PrimeGrowth.cost_cons,List.sum_cons,←raw_flat_sum,List.flatten_cons,raw_join];rfl

theorem source_lower {p f : Nat} (hp : 1<p) (hf : 0<f) {U : List Nat} (cap : CountBound p U)
    (a : List Nat) (rs : List (List Nat)) (opt : Best p f U (a::rs)) :
    cost p rs<raw p (a::rs).flatten := by
  let A := a::rs
  obtain ⟨z,tail,vz,hl,vt,cols,strict⟩ := cheap_arrangement hp hf rs.length A rfl opt.1.1
    (fun i => Nat.lt_of_le_of_lt (opt.1.2 i) (cap i))
  have perm : (z::tail).flatten.Perm A.flatten := List.perm_iff_count.mpr (fun i => by
    simp only [List.flatten_cons,List.count_append];exact cols i)
  have fit : InPool p f U (z::tail) := ⟨fun j hj =>
    (List.mem_cons.mp hj).elim (fun e => e ▸ vz) (vt j),fun i => (perm.count_eq i) ▸ opt.1.2 i⟩
  have lower := opt.2 (z::tail) (by simp [hl]) fit
  rw [cost_cons,cost_cons,raw_perm p perm] at lower
  change cost p tail<raw p A.flatten at strict
  change raw p A.flatten+cost p rs≤_ at lower
  change cost p rs<raw p A.flatten
  omega

theorem tail_best {p f : Nat} (hp : 1<p) (hf : 0<f) {U : List Nat} (cap : CountBound p U)
    (a : List Nat) (rs : List (List Nat)) (opt : Best p f U (a::rs)) :
    Best p f (a::rs).flatten rs := by
  let T := (a::rs).flatten
  refine ⟨⟨fun j hj => opt.1.1 j (List.mem_cons_of_mem _ hj), fun i => by simp [List.count_append]⟩,?_⟩
  intro ys len val
  obtain ⟨free,perm⟩ := extra val.2
  have full := raw_perm p perm
  rw [raw_join] at full
  by_cases en : free=[]
  · rw [en] at full
    change raw p T=0+raw p ys.flatten at full
    have early := source_lower hp hf cap a rs opt
    change cost p rs<raw p T at early
    have ge : raw p ys.flatten≤cost p ys := by
      cases ys with
      | nil => exact Nat.le_refl 0
      | cons y ys => rw [cost_cons];exact Nat.le_add_right ..
    omega
  · have dv : p^f-1∣raw p free := (Nat.dvd_add_iff_left (spent_div ys val.1)).mpr
      (full ▸ spent_div (a::rs) opt.1.1)
    have fit : InPool p f U (free::ys) := by
      refine ⟨fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ ⟨en,dv⟩) (val.1 j),?_⟩
      intro i
      rw [List.flatten_cons,←perm.count_eq];exact opt.1.2 i
    have ord := opt.2 (free::ys) (by simp [len]) fit
    rw [cost_cons,cost_cons,List.flatten_cons (l:=free),←raw_perm p perm] at ord
    omega

theorem best_vectors_unique {p f : Nat} (hp : 1<p) (hf : 0<f) (U : List Nat) (cap : CountBound p U)
    (A B : List (List Nat)) (len : A.length=B.length) (a : Best p f U A) (b : Best p f U B) :
    A.map (raw p)=B.map (raw p) := by
  induction A generalizing U B with
  | nil =>
    have e : B=[] := List.length_eq_zero_iff.mp len.symm
    simp [e]
  | cons x A ih =>
    cases B with
    | nil => simp at len
    | cons y B =>
      have eq := same_total hp hf U cap _ _ len a b
      let T := (x::A).flatten
      let V := (y::B).flatten
      have act : CountBound p T := fun i => Nat.lt_of_le_of_lt (a.1.2 i) (cap i)
      have bct : CountBound p V := fun i => Nat.lt_of_le_of_lt (b.1.2 i) (cap i)
      have same (i : Nat) : T.count i=V.count i := by
        rw [←budget_digits hp T act,←budget_digits hp V bct]
        change digit p (raw p (x::A).flatten) i=_
        rw [eq]
      have tailA := tail_best hp hf cap x A a
      have tailB := tail_best hp hf cap y B b
      have move (Z : List (List Nat)) : InPool p f T Z ↔ InPool p f V Z :=
        ⟨fun h => ⟨h.1,fun i => (same i) ▸ h.2 i⟩,fun h => ⟨h.1,fun i => (same i) ▸ h.2 i⟩⟩
      have tailB' : Best p f T B :=
        ⟨(move B).mpr tailB.1,fun Z l v => tailB.2 Z l ((move Z).mp v)⟩
      have rec := ih T act B (by simpa using len) tailA tailB'
      have te : raw p A.flatten=raw p B.flatten := by rw [raw_flat_sum,raw_flat_sum,rec]
      simp only [List.flatten_cons,raw_join] at eq
      simp only [List.map_cons,rec]
      congr 1;omega

private theorem least_amount {P : Nat → Prop} (n : Nat) (h : P n) : ∃k,P k ∧ ∀m,P m → k≤m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃m,m<n ∧ P m
    · obtain ⟨m,ml,hm⟩ := b;exact ih m ml hm
    · exact ⟨n,h,fun m hm => Nat.le_of_not_lt (fun hi => b ⟨m,hi,hm⟩)⟩

/-- Unique minimum of the finite, weighted, carry-free packet problem
over every prime-power cardinality. -/
theorem finite_unique_minimum {p f : Nat} (hp : 1<p) (hf : 0<f) :
    FiniteUniqueMinimum p (p^f) := by
  intro N d feasible
  obtain ⟨U,ur,uc⟩ := digit_list hp N
  have cap : CountBound p U := fun i => (uc i) ▸ Nat.mod_lt _ (by omega : 0<p)
  have bridge (rs : List (List Nat)) : RowsFeasible p (p^f) N rs ↔ InPool p f U rs := by
    simp only [RowsFeasible,InPool,uc]
  obtain ⟨ks,lks,vks⟩ := feasible
  obtain ⟨rs,er,vr⟩ := parts_to_rows hp ks vks
  let P := fun n => ∃R : List (List Nat), R.length=d ∧ InPool p f U R ∧ cost p R=n
  have ex : P (cost p rs) := ⟨rs,by simpa [←er] using lks,(bridge _).mp vr,rfl⟩
  obtain ⟨n,⟨opt,ol,ov,oc⟩,minimum⟩ := least_amount (P:=P) _ ex
  have best : Best p f U opt := ⟨ov,fun V vl vv => by rw [oc];exact minimum _ ⟨V,vl.trans ol,vv,rfl⟩⟩
  refine ⟨opt.map (raw p),by simp [ol],rows_to_parts hp _ ((bridge _).mpr ov),?_⟩
  intro ys ly vy
  obtain ⟨Y,yr,yv⟩ := parts_to_rows hp ys vy
  have yl : Y.length=opt.length := by simpa [←yr,ol] using ly
  have v := best.2 Y yl ((bridge _).mp yv)
  change offsetCost 0 (opt.map (raw p))≤offsetCost 0 (Y.map (raw p)) at v
  rw [yr] at v
  refine ⟨v,?_⟩
  intro tie
  have eq : cost p Y=cost p opt := by change offsetCost _ _=_;rw [yr];exact tie
  have by' : Best p f U Y := ⟨(bridge _).mp yv,fun V vl vv => by rw [eq];exact best.2 _ (vl.trans yl) vv⟩
  rw [←yr];exact best_vectors_unique hp hf U cap Y opt yl by' best

/-- Exact orders of the degree-d Thakur power sums strictly increase
with d for every positive exponent, over every field in the concrete
finite-field model. -/
theorem degree_growth {K : Type u} [CutoffRing K] (A : Thakur.Alphabet K) {p f : Nat}
    (hp : FieldMoments.PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (hOne : (1:K)≠0) (hd : Joint.DomainLaw K) :
    Joint.DegreeGrowth A hOne hd := by
  have hf : 0<f := by
    apply Nat.pos_of_ne_zero;intro eq;rw [size,eq,Nat.pow_zero] at hq;omega
  apply degree_growth_of_carlitz_sheats A hp size hq hOne hd
  rw [size];exact finite_unique_minimum hp.1 hf

end MZV.SheatsExchange
