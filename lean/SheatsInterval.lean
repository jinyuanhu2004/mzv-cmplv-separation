import SheatsHeightsMatrix

/-! The perturbation interval [α,β] of Sheats, Lemma 6.1.
All indices are measured in the common minimum phase. -/
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

private theorem all_height_lower {p f : Nat} (hp : 1<p) (hf : 0<f) (s : Nat)
    (rows : List (List Nat)) (v : ∀r∈rows,packet p (p^f) r) (r : Nat) :
    rows.length≤height p f s rows.flatten r := by
  have b := (flatten_large hp hf rows v (s+(f-r))).1
  have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  exact (Nat.le_div_iff_mul_le (by omega : 0<p^f-1)).mpr b

private theorem pick_last (P : Nat → Prop) (β : Nat) (z : P 0) :
    ∃a, a≤β ∧ P a ∧ ∀t,a<t → t≤β → ¬P t := by
  induction β with
  | zero => exact ⟨0,Nat.le_refl _,z,fun t x y => by omega⟩
  | succ β ih =>
    by_cases test : P (β+1)
    · exact ⟨_,Nat.le_refl _,test,fun t x y => by omega⟩
    · obtain ⟨a,le,yes,top⟩ := ih
      exact ⟨a,by omega,yes,fun t x y => by
        by_cases e : t=β+1
        · exact e ▸ test
        · exact top t x (by omega)⟩

structure Interval (p f d : Nat) (U : List Nat) (w : Witness p f d U) where
  s : Nat
  sLt : s<f
  x : Nat
  free : w.F=[x]
  y : Nat
  larger : x<y
  inG : y∈w.G
  alpha : Nat
  left : alpha<idx f s x
  atom : ∀row∈w.A,total (weight p f s) row=p^f-1
  alphaTight : height p f s w.A.flatten alpha=d
  active : ∀r, alpha<r → r≤idx f s x → d<height p f s w.A.flatten r
  support : ∀i∈w.G, alpha≤idx f s i ∧ idx f s i<idx f s x

theorem make_interval {p f d : Nat} (hp : 1<p) (hf : 0<f) {U : List Nat} (cap : CountBound p U)
    (w : Witness p f d U) (smaller : ∀V : List Nat,V.Sublist U → V.length<U.length → ¬Bad p f V d) :
    Nonempty (Interval p f d U w) := by
  obtain ⟨x,free⟩ := singleton_free hp hf cap w smaller
  obtain ⟨y,yg,lower,high⟩ := high_free hp cap w smaller
  have xx : x∈w.F := by simp [free]
  have xy := lower x xx
  obtain ⟨s,sl,atom⟩ := shared_unit_rotation hp hf w.A ((optimal_at hp U cap w.A).mp w.best)
  let β := idx f s x
  let mA := height p f s w.A.flatten
  let mB := height p f s w.B.flatten
  have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  have unitA : mA 0=d := by
    have h := height_at_zero hp hf s w.A w.best.1.1 atom w.A.length (Nat.le_refl _)
    rw [layerCoins,List.take_length] at h
    exact h.trans w.aLen
  have bl (i : Nat) : d≤mB i := w.bLen ▸ all_height_lower hp hf s w.B w.other.1 i
  have al (i : Nat) : d≤mA i := w.aLen ▸ all_height_lower hp hf s w.A w.best.1.1 i
  have A0 := recover_mass hp hf s w.A.flatten (spent_div w.A w.best.1.1) 0
  have B0 := recover_mass hp hf s w.B.flatten (spent_div w.B w.other.1) 0
  rw [mass_zero] at A0 B0
  change (p^f-1)*mA 0=_ at A0
  change (p^f-1)*mB 0=_ at B0
  rw [unitA] at A0
  have af := total_perm (weight p f s) w.aBal
  have bf := total_perm (weight p f s) w.bBal
  rw [total_append,free] at af;rw [total_append] at bf
  change _=weight p f s x+0+_ at af
  have wcap : weight p f s x≤p^f-1 := by
    dsimp [weight]; have t := Nat.pow_lt_pow_of_lt hp (Nat.mod_lt (x+s) hf);omega
  have wg : 0<total (weight p f s) w.G := by
    apply total_pos hp;intro e;simp [e] at yg
  have Bsame : mB 0=d := by
    apply Nat.le_antisymm _ (bl 0)
    apply Nat.le_of_not_lt
    intro h
    have t := Nat.mul_le_mul_left (p^f-1) (show d+1≤mB 0 by omega)
    rw [Nat.mul_succ] at t;omega
  rw [Bsame] at B0
  have gMass : total (weight p f s) w.G=p^β := by change _=weight p f s x;omega
  have gLow (i : Nat) (im : i∈w.G) : idx f s i<β := by
    have pm := List.perm_cons_erase im
    have split := total_perm (weight p f s) pm
    change _=p^idx f s i+total _ (w.G.erase i) at split
    by_cases eq : idx f s i=β
    · have z : total (weight p f s) (w.G.erase i)=0 := by rw [eq] at split;omega
      have emp : w.G.erase i=[] := Classical.byContradiction (fun ne => by have t : 0<total (weight p f s) (w.G.erase i) := total_pos hp s ne;omega)
      rw [emp] at pm
      have g : w.G=[i] := List.perm_singleton.mp pm
      have ii : y=i := by simpa [g] using yg
      subst i
      have used : y∈w.A.flatten := by
        have gu := w.bBal.mem_iff.mpr (List.mem_append_left _ yg)
        exact (List.mem_append.mp (w.aBal.mem_iff.mp gu)).resolve_left (fun ym => disjoint_free w smaller ym yg)
      exact False.elim (no_substitution hp hf w sl used high (ys:=[x]) (free ▸ List.Sublist.refl _) (by
        change p^idx f s x+0=p^idx f s y;rw [eq,Nat.add_zero]))
    · apply Nat.lt_of_not_ge
      intro ge
      have lt := Nat.pow_lt_pow_of_lt hp (show β<idx f s i by omega);omega
  have βlt : β<f := Nat.mod_lt _ hf
  have prefixSplit (r : Nat) (rl : r<β) :
      p*mA (r+1)+mB r=p*mB (r+1)+mA r+countClass f s w.G r := by
    have ha := heights_step hp hf s w.A.flatten (spent_div w.A w.best.1.1) r (by omega)
    have hb := heights_step hp hf s w.B.flatten (spent_div w.B w.other.1) r (by omega)
    have count (as bs : List Nat) (e : as.Perm bs) : countClass f s as r=countClass f s bs r :=
      (e.map (idx f s)).count_eq _
    have qa := count _ _ w.aBal;have qb := count _ _ w.bBal
    rw [class_add,free] at qa;rw [class_add] at qb
    have zero : countClass f s [x] r=0 := by
      simp [countClass,List.count_cons,show idx f s x≠r from (by change β≠r;omega)]
    rw [zero] at qa
    dsimp only [mA,mB];omega
  have nested (r : Nat) (le : r≤β) : mB r≤mA r := by
    induction r with
    | zero => rw [Bsame,unitA];exact Nat.le_refl _
    | succ r ih =>
      have rec := ih (by omega)
      have h := prefixSplit r (by omega)
      exact Nat.le_of_mul_le_mul_left (by omega : p*mB (r+1)≤p*mA (r+1)) (by omega)
  have carries (i : Nat) (ii : i∈w.G) (r : Nat) (lt : idx f s i<r) (rb : r≤β) : mB r<mA r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have prev := nested r (by omega)
      have e := prefixSplit r (by omega)
      by_cases eq : idx f s i=r
      · have pos : 0<countClass f s w.G r := List.count_pos_iff.mpr (List.mem_map.mpr ⟨i,ii,eq⟩)
        exact Nat.lt_of_mul_lt_mul_left (by omega : p*mB (r+1)<p*mA (r+1))
      · have strict := ih (by omega) (by omega)
        exact Nat.lt_of_mul_lt_mul_left (by omega : p*mB (r+1)<p*mA (r+1))
  obtain ⟨a,ab,atA,between⟩ := pick_last (fun r => mA r=d) β unitA
  have mβ := carries y yg β (gLow y yg) (Nat.le_refl _)
  have aless : a<β := by have e := bl β;apply Nat.lt_of_le_of_ne ab;intro eq;rw [eq] at atA;omega
  refine ⟨⟨s,sl,x,free,y,xy,yg,a,aless,atom,atA,fun r ar rb => by
    change d<mA r;have e := between r ar rb;have l := al r;omega,fun i hi => ⟨?_,gLow i hi⟩⟩⟩
  apply Nat.le_of_not_lt
  intro ia
  have c := carries i hi a ia ab
  have e := bl a;omega

end MZV.SheatsExchange


