import ThakurBinaryCriticalJetComparison

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments WordCuts Packets BinaryGrowth
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)

private theorem interval_high {i n j : Nat} (mem : j∈interval i n) : j<i+n := by
  induction n generalizing i with
  | zero=>simp [interval] at mem
  | succ n ih=>
    rcases List.mem_cons.mp mem with h|h
    · omega
    · have l:=ih h;omega

theorem pad_digits {i n a : Nat} (cap : i≤n) (xs : List Nat) (sort : xs.Pairwise (·<·))
    (low : ∀j∈xs,j<i) (val : a+raw 2 xs=2^i) :
    let ext:=interval i (n-i)
    (xs++ext).Pairwise (·<·) ∧ (∀j∈xs++ext,j<n) ∧ a+raw 2 (xs++ext)=2^n := by
  let ext:=interval i (n-i)
  have eq:i+(n-i)=n:=by omega
  refine ⟨List.pairwise_append.mpr ⟨sort,interval_sorted ..,fun j hj z hz=>Nat.lt_of_lt_of_le (low j hj) (interval_mem _ _ hz)⟩,?_,?_⟩
  · intro z mem;rcases List.mem_append.mp mem with m|m
    · have:=low _ m;omega
    · have:=interval_high m;omega
  · have b:=interval_raw i (n-i);rw [eq] at b
    rw [raw_join,←Nat.add_assoc,val];exact b

theorem zero_selected {a i : Nat} (pos : 0<i) (xs : List Nat) (tot : a+raw 2 xs=2^i) (odd : ¬2∣a) : 0∈xs:=by
  apply Classical.byContradiction;intro none
  have div (ys : List Nat) (no : 0∉ys) : 2∣raw 2 ys:=by
    induction ys with
    | nil=>exact Nat.dvd_zero _
    | cons j ys ih=>
      have pos:0<j:=by by_cases e:j=0;exact False.elim (no (List.mem_cons.mpr (Or.inl e.symm)));omega
      exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_refl 2) (Nat.pow_dvd_pow 2 pos)) (ih (fun h=>no (List.mem_cons_of_mem j h)))
  have b:=div xs none
  have even:2∣2^i:=Nat.pow_dvd_pow 2 pos
  omega

private theorem snoc_nonempty (pre : List Nat) (ne : pre≠[]) : ∃q g,pre=q++[g] := by
  induction pre using snocInduction with
  | nil=>exact False.elim (ne rfl)
  | snoc q g _=>exact ⟨q,g,rfl⟩

private theorem head_bounds {ys : List Nat} {j : Nat} (he : ys.head?=some j) (s : ys.Pairwise (·<·)) :
    ∃tail,ys=j::tail ∧ ∀a∈tail,j<a := by
  cases ys with
  | nil=>simp at he
  | cons a ys=>have e:a=j:=Option.some.inj he
               subst a;exact ⟨ys,rfl,(List.pairwise_cons.mp s).1⟩

include one dom size
/-- At every odd primitive singleton prefix and odd nonsaturated excess,
the first differing binary digit contradicts the four surviving terms. -/
theorem Obstruction.no_strict_odd_odd {p b c i k e : Nat} (o : Obstruction A [p] b c)
    (po : ¬2∣p) (eo : ¬2∣e) (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e)
    (ep : 0<e) (strict : p+e<2^i) : False := by
  let h:=2^i;let n:=k+2;let N:=2^n;let H:=2^(k+1)
  have pp:=o.data.positive p (by simp)
  have ip:0<i:=by by_cases z:i=0;rw [z] at strict;change p+e<1 at strict;omega;omega
  have less:i<n:=by dsimp[n];omega
  have half:N=2*H:=Nat.pow_succ' ..
  change b+h=N at head;change c=N+e at tail;change p+e<h at strict
  obtain ⟨xs,sx,bx,lx⟩:=sorted_budget (h-p) i (by change h-p<h;omega)
  obtain ⟨ds,sd,bd,ld⟩:=sorted_budget (h-e) i (by change h-e<h;omega)
  have count:=o.more_terminal_units A one dom size less head tail ep strict xs ds sx sd bx bd lx ld
  have vx:p+raw 2 xs=h:=by omega
  have vd:e+raw 2 ds=h:=by omega
  have zx:=zero_selected ip xs vx po
  have zd:=zero_selected ip ds vd eo
  have ne:xs≠ds:=by intro eq;rw [eq] at count;omega
  obtain ⟨pre,j,x,d,xe,de,low,mark⟩:=prefix_difference xs ds sx sd ne
  have jp:2^j≤p:=first_unit_bound sx sd lx ld (by omega) count xe de mark
  have prepos:pre≠[]:=by
    intro empty;rw [empty,List.nil_append] at xe de;rw [xe] at zx;rw [de] at zd
    rcases mark with a|a
    · have:=a.2 _ zd;omega
    · have:=a.2 _ zx;omega
  obtain ⟨before,g,split⟩:=snoc_nonempty pre prepos
  have gj:g<j:=low g (split ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have jm:j<i:=by
    rcases mark with a|a
    · obtain ⟨t,xt,_⟩:=head_bounds a.1 (List.pairwise_append.mp (xe ▸ sx)).2.1
      exact lx _ (xe ▸ List.mem_append_right _ (xt ▸ List.mem_cons_self ..))
    · obtain ⟨t,dt,_⟩:=head_bounds a.1 (List.pairwise_append.mp (de ▸ sd)).2.1
      exact ld _ (de ▸ List.mem_append_right _ (dt ▸ List.mem_cons_self ..))
  let X:=interval i (n-i);let D:=interval i ((k+1)-i)
  obtain ⟨sx',lx',bx'⟩:=pad_digits (Nat.le_of_lt less) xs sx lx vx
  obtain ⟨sd',ld',bd'⟩:=pad_digits dy ds sd ld vd
  change (xs++X).Pairwise (·<·) at sx';change (ds++D).Pairwise (·<·) at sd'
  have ct:c+raw 2 (ds++D)=3*H:=by change e+raw 2 (ds++D)=H at bd';omega
  have hp:0<2^g:=Nat.pow_pos (by decide)
  let m:=2^j-2^g
  have ml:m<2^j:=by dsimp[m];have:=Nat.pow_pos (by decide : 0<2) (n:=j);omega
  have small:2^j≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
  have ag:=o.selected_jet_equality A one dom size dy head tail ep strict (L:=m+1) (by omega) (by omega)
    (by omega) (xs++X) (ds++D) sx' sd' lx' ld' bx' ct m (by omega)
  have highX:∀a∈X,j<a:=fun a ha=>Nat.lt_of_lt_of_le jm (interval_mem _ _ ha)
  have highD:∀a∈D,j<a:=fun a ha=>Nat.lt_of_lt_of_le jm (interval_mem _ _ ha)
  rcases mark with a|a
  · obtain ⟨t,xt,top⟩:=head_bounds a.1 (List.pairwise_append.mp (xe ▸ sx)).2.1
    have ex:xs++X=(before++[g,j])++(t++X):=by rw [xe,split,xt];simp[List.append_assoc]
    have ed:ds++D=(before++[g])++(d++D):=by rw [de,split,List.append_assoc]
    rw [ex] at sx' ag;rw [ed] at sd' ag
    exact selected_difference before (t++X) (d++D) gj sx' sd'
      (fun z h=>(List.mem_append.mp h).elim (top z) (highX z)) (fun z h=>(List.mem_append.mp h).elim (a.2 z) (highD z)) ag
  · obtain ⟨t,dt,top⟩:=head_bounds a.1 (List.pairwise_append.mp (de ▸ sd)).2.1
    have ed:ds++D=(before++[g,j])++(t++D):=by rw [de,split,dt];simp[List.append_assoc]
    have ex:xs++X=(before++[g])++(x++X):=by rw [xe,split,List.append_assoc]
    rw [ex] at sx' ag;rw [ed] at sd' ag
    exact selected_difference before (t++D) (x++X) gj sd' sx'
      (fun z h=>(List.mem_append.mp h).elim (top z) (highD z)) (fun z h=>(List.mem_append.mp h).elim (a.2 z) (highX z)) ag.symm

end MZV.ThakurVisibility.BinaryShape
