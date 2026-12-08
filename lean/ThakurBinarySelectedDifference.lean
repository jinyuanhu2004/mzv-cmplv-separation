import ThakurBinaryFirstDifference
import ThakurBinarySelectedJet

namespace MZV.BinaryGrowth
open ThakurVisibility.BinaryShape
open Thakur CutoffRing

private theorem gap_one (p : Nat) (ws : List Nat) (sort : ws.Pairwise (·<·)) (low : ∀i∈ws,p<i) :
    Gaps 1 p ws := by
  induction ws generalizing p with
  | nil=>trivial
  | cons w ws ih=>
    obtain ⟨l,s⟩:=List.pairwise_cons.mp sort
    exact ⟨low w (List.mem_cons_self ..),ih w s l⟩

theorem exponent_gaps (es : List Nat) (sort : es.Pairwise (·<·)) : Gaps 1 0 (unitsOf es) :=
  gap_one _ _ (List.pairwise_map.mpr (sort.imp (fun h=>Nat.pow_lt_pow_of_lt (by decide : 1<2) h)))
    (by intro x hx;obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx;exact Nat.pow_pos (by decide))

/-- All digits strictly above the comparison digit leave its low jet unchanged. -/
theorem ignore_higher_units (pre rest : List Nat) {k j : Nat} (small : j<2^k)
    (sort : (pre++rest).Pairwise (·<·)) (high : ∀i∈rest,k<i) :
    fullJet (unitsOf (pre++rest)) j=fullJet (unitsOf pre) j := by
  induction rest using snocInduction with
  | nil=>simp
  | snoc rest b ih=>
    rw [←List.append_assoc] at sort ⊢
    obtain ⟨s,_,between⟩:=List.pairwise_append.mp sort
    have gt:=high b (List.mem_append_right _ (List.mem_singleton_self _))
    have pk:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤b from gt);rw [Nat.pow_succ] at pk
    let T:=unitsOf (pre++rest);let B:=2^b
    have bound:lastDigit 0 T≤B/2:=lastBound _ 0 _ (Nat.zero_le _) (by
      intro x hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      have q:=Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤b from between a ha b (List.mem_singleton_self _))
      rw [Nat.pow_succ] at q;dsimp[B];omega)
    have g:=exponent_gaps _ sort
    have map:unitsOf ((pre++rest)++[b])=T++[B]:=by simp [T,B,unitsOf]
    rw [map] at g ⊢
    rw [full_jet_snoc _ _ (gaps_zero g) (by dsimp[B] at bound ⊢;omega)]
    exact ih s (fun i h=>high i (List.mem_append_left _ h))

/-- If the first differing unit L follows a common last unit H, the two
selected jets disagree precisely at the offset L−H needed by the comparison. -/
theorem selected_difference (pre left right : List Nat) {g k : Nat} (less : g<k)
    (sx : ((pre++[g,k])++left).Pairwise (·<·)) (sd : ((pre++[g])++right).Pairwise (·<·))
    (xl : ∀a∈left,k<a) (dr : ∀a∈right,k<a) :
    fullJet (unitsOf ((pre++[g,k])++left)) (2^k-2^g) ≠
      fullJet (unitsOf ((pre++[g])++right)) (2^k-2^g) := by
  have h:2^g<2^k:=Nat.pow_lt_pow_of_lt (by decide) less
  have hp:0<2^g:=Nat.pow_pos (by decide)
  have small:2^k-2^g<2^k:=by omega
  rw [ignore_higher_units _ _ small sx xl,ignore_higher_units _ _ small sd dr]
  have sorted:=(List.pairwise_append.mp sx).1
  have gap:=exponent_gaps _ sorted
  have x:unitsOf (pre++[g,k])=unitsOf pre++[2^g,2^k]:=by simp[unitsOf]
  have d:unitsOf (pre++[g])=unitsOf pre++[2^g]:=by simp[unitsOf]
  rw [x] at gap ⊢;rw [d,first_flip _ gap]
  have flip (a : B) : (1:B)+a≠a := by decide +revert
  exact flip _

private theorem full_singleton (w j : Nat) (pos : 0<j) : fullJet [w] j=0 := by
  classical
  have empty:hit [w] 1 (w+j)=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr;intro l mem
    obtain ⟨cf,cov,cc⟩:=hit_iff.mp mem
    have len:=((mem_configs ..).mp cf).1
    cases l with
    | nil=>simp at len
    | cons a l=>
      have l0:l=[]:=List.length_eq_zero_iff.mp (by change l.length+1=1 at len;omega)
      subst l
      have a1:=cov 1 (by decide) (by decide);have eq:=List.mem_singleton.mp a1
      rw [←eq] at cc;change w*1+0=w+j at cc;omega
  unfold fullJet
  change (digitSum 1 [w]).coeff (w*1+0+j)=0
  rw [Nat.mul_one,Nat.add_zero,coeff_hit,empty];rfl

theorem odd_selected_boundary (es : List Nat) {k : Nat} (kp : 0<k)
    (sort : (0::k::es).Pairwise (·<·)) (high : ∀a∈es,k<a) :
    fullJet (unitsOf (0::k::es)) (2^k-1)=1 := by
  have p:1<2^k:=Nat.one_lt_two_pow (by omega)
  have j:2^k-1<2^k:=by omega
  have cut:=ignore_higher_units [0,k] es j sort high
  have gap:=exponent_gaps [0,k] (List.pairwise_cons.mpr ⟨by simpa using kp,by simp⟩)
  change Gaps 1 0 ([]++[1,2^k]) at gap
  have flip:=first_flip [] gap
  change fullJet [1,2^k] (2^k-1)=1+fullJet [1] (2^k-1) at flip
  rw [full_singleton 1 _ (by omega),add_zero] at flip
  exact cut.trans flip

theorem even_selected_boundary {ws : List Nat} (all : ∀a∈ws,2∣a) (j : Nat) (odd : ¬2∣j) :
    fullJet ws j=0 := by
  classical
  have even (weights labs : List Nat) (ev : ∀a∈weights,2∣a) : 2∣cost weights labs:=by
    induction weights generalizing labs with
    | nil=>exact Nat.dvd_zero _
    | cons h t ih=>cases labs with
      | nil=>exact Nat.dvd_zero _
      | cons l ls=>
        exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd (ev h (List.mem_cons_self ..)) _)
          (ih ls (fun a ha=>ev a (List.mem_cons_of_mem h ha)))
  let base:=cost ws (greedy ws.length ws.length)
  have eb:2∣base:=even ws _ all
  have empty:hit ws ws.length (base+j)=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr;intro l mem
    have e:=(hit_iff.mp mem).2.2;have z:=even ws l all
    omega
  change (digitSum ws.length ws).coeff (base+j)=0
  rw [coeff_hit,empty];rfl

end MZV.BinaryGrowth
