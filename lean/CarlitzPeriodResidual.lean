import CarlitzAnalyticJets
import CarlitzJets

/-! Replace the abstract terminal-chart agreement in the unrestricted
Carlitz reduction by the period-line conclusion of the coaction on the two
actual residual values. -/

namespace MZV.Joint
open Thakur CutoffRing WordCuts Carlitz Analytic Geometric Jets

variable {K : Type u} [CutoffRing K]

/-- Coaction input after removing a common prefix: some nonzero finite-field
multiple makes the residual difference a homogeneous period. -/
def ResidualPeriodLine {q : Nat} (C : CutData (li (K:=K) q)) : Prop :=
  ∀ u a b E F, 0<a → a<b → E≠[] → F≠[] → C.hidden E → C.hidden F →
    Linked (li (K:=K) q) (u++a::E) (u++b::F) →
    ∃ c : K, c≠0 ∧ PeriodLine q (a::E).sum (li q (a::E)-monomial 0 c*li q (b::F))

private theorem hidden_all_euler {q : Nat} (C : CutData (li (K:=K) q))
    (H : ∀ W, W≠[] → Positive W → C.hidden W → Eulerian K q W)
    {W : Word} (pos : Positive W) (hw : C.hidden W) : EulerianSuffixes K q W := by
  induction W with
  | nil => trivial
  | cons a W ih =>
    refine ⟨H _ (by simp) pos hw,?_⟩
    cases W with
    | nil => trivial
    | cons z Z =>
      exact ih (fun t ht => pos t (List.mem_cons_of_mem _ ht))
        (C.suffix (v:=[a]) hw rfl (by simp))

private theorem indexed_end {q s : Nat} {E : Word} (ht : Tail q s E.reverse) : ∃ u, E=u++[s] := by
  have ex {L : Word} (hh : Tail q s L) : ∃ r, L=s::r := by
    cases hh with
    | single => exact ⟨_,rfl⟩
    | duplicate => exact ⟨_,rfl⟩
    | step => exact ⟨_,rfl⟩
  obtain ⟨r,hr⟩:=ex ht
  exact ⟨r.reverse,by simpa using congrArg List.reverse hr⟩

private theorem sum_cat (u E : Word) : (u++E).sum=u.sum+E.sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih,Nat.add_assoc]

/-- Actual period-line differences suffice to recover the common terminal;
no chart, root-order or jet-agreement input is needed. -/
theorem sameTerminalShapes_of_period_residuals (A : Alphabet K) {p f : Nat}
    (hp : FieldMoments.PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (C : CutData (li (K:=K) A.elems.length))
    (classify : ∀ W, W≠[] → Positive W → C.hidden W → ∃ i n, Family p A.elems.length i n W)
    (hiddenEuler : ∀ W, W≠[] → Positive W → C.hidden W → Eulerian K A.elems.length W)
    (residual : ResidualPeriodLine C) : SameTerminalShapes C := by
  intro u a b E F ha hab en fn eh fh link
  let q := A.elems.length
  have pe : Positive E := fun t ht => link.2.2.1 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  have pf : Positive F := fun t ht => link.2.2.2.1 t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
  obtain ⟨i,n,fi⟩:=classify E en pe eh
  obtain ⟨j,m,fj⟩:=classify F fn pf fh
  have toPower (t h : Nat) : q^t*((q-1)*p^h)=(q-1)*p^(f*t+h) := by
    rw [Nat.pow_add,Nat.pow_mul,←eq]; dsimp only [q]; ac_rfl
  have tE := family_tail (by have:=hp.1; omega : 0<p) hq fi
  have tF := family_tail (by have:=hp.1; omega : 0<p) hq fj
  change Tail q (q^n*((q-1)*p^i)) E.reverse at tE
  change Tail q (q^m*((q-1)*p^j)) F.reverse at tF
  rw [toPower] at tE tF
  obtain ⟨U,eU⟩:=indexed_end tE
  obtain ⟨V,eV⟩:=indexed_end tF
  have allE := hidden_all_euler C hiddenEuler pe eh
  have allF := hidden_all_euler C hiddenEuler pf fh
  have wt := C.weight link
  rw [sum_cat,sum_cat] at wt
  have scal : (a::E).sum=(b::F).sum := Nat.add_left_cancel wt
  obtain ⟨c,hc,rel⟩:=residual u a b E F ha hab en fn eh fh link
  have equal : p^(f*n+i)=p^(f*m+j) := by
    subst E; subst F
    exact terminal_eq_of_period_difference A hp hq eq ha (by omega) hOne hd c hc U V
      (fun t ht => pe t (List.mem_append_left _ ht)) (fun t ht => pf t (List.mem_append_left _ ht))
      allE allF scal rel
  exact ⟨_,tE,equal ▸ tF⟩

/-- Unrestricted separation reduced to actual Eulerian visibility,
classification bounds, graded cut data, and the period-line consequence
of the coaction. -/
theorem carlitz_separation_of_period_residuals (A : Alphabet K) {p f : Nat}
    (hp : FieldMoments.PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (C : CutData (li (K:=K) A.elems.length))
    (bounds : FamilyDegreeBounds p A.elems.length (Eulerian K A.elems.length))
    (hiddenEuler : ∀ W, W≠[] → Positive W → C.hidden W → Eulerian K A.elems.length W)
    (residual : ResidualPeriodLine C) : Separation (li (K:=K) A.elems.length) := by
  apply carlitz_separation_of_cuts_and_shapes hq hOne hd C
  exact sameTerminalShapes_of_period_residuals A hp hq eq hOne hd C
    (fun W ne pw h => family_of_eulerian hp.1 hq eq bounds ne pw (hiddenEuler W ne pw h))
    hiddenEuler residual

end MZV.Joint
