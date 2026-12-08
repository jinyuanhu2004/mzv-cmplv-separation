import ThakurBinaryJetStability

namespace MZV.BinaryGrowth

/-- The greedy assignment with its final two labels interchanged. -/
def lastSwap : Nat→List Nat
  | 0=>[1,2]
  | n+1=>(n+3)::lastSwap n

private theorem swap_sum (n : Nat) : (lastSwap n).sum=triangular (n+2) := by
  induction n with
  | zero=>rfl
  | succ n ih=>change n+3+(lastSwap n).sum=(n+3)+triangular (n+2);rw [ih]

/-- When the last slot is not occupied by label 1, the cheapest assignment
costs one final adjacent gap, and it is unique. -/
theorem boundary_assignment {H L p u v : Nat} (pre labs : List Nat) (len : labs.length=pre.length)
    (sort : Gaps 1 p (pre++[H,L])) (fl : TailFloor (pre.length+2) (labs++[u,v]))
    (last : 2≤v)
    (small : surplus p (pre.length+2) (pre++[H,L]) (labs++[u,v])≤L-H) :
    surplus p (pre.length+2) (pre++[H,L]) (labs++[u,v])=L-H ∧
    labs++[u,v]=lastSwap pre.length := by
  induction pre generalizing labs p with
  | nil=>
    cases labs with
    | cons a labs=>simp at len
    | nil=>
      have a:=sort.1;have b:=sort.2.1;change p+1≤H at a;change H+1≤L at b
      have floor:=fl 0;change 3≤u+(v+0) at floor
      change (H-p)*((u+(v+0))-3)+((L-H)*((v+0)-1)+0)≤L-H at small
      have low:=Nat.le_mul_of_pos_right (L-H) (show 0<v+0-1 by omega)
      have equal : (H-p)*(u+(v+0)-3)=0:=by omega
      have sum:u+(v+0)=3:=(Nat.mul_eq_zero.mp equal).elim (fun h=>False.elim (by omega)) (fun h=>by omega)
      have vv:v=2:=by
        by_cases h:v=2
        · exact h
        have many:=Nat.mul_le_mul_left (L-H) (show 2≤v+0-1 by omega)
        rw [Nat.mul_two] at many;omega
      have uu:u=1:=by omega
      subst u;subst v
      exact ⟨by simp [surplus,triangular],rfl⟩
  | cons w ws ih=>
    cases labs with
    | nil=>simp at len
    | cons a rest=>
      have len':rest.length=ws.length:=by simpa using len
      have f:TailFloor (ws.length+2) (rest++[u,v]):=fl.tail
      have s:surplus w (ws.length+2) (ws++[H,L]) (rest++[u,v])≤L-H:=by
        change _+surplus w (ws.length+2) (ws++[H,L]) (rest++[u,v])≤L-H at small;omega
      obtain ⟨e,shape⟩:=ih rest len' sort.2 f s
      change (w-p)*((a::(rest++[u,v])).sum-triangular (ws.length+3))+
        surplus w (ws.length+2) (ws++[H,L]) (rest++[u,v])≤L-H at small
      have part:(w-p)*((a::(rest++[u,v])).sum-triangular (ws.length+3))=0:=by omega
      have gap:=sort.1;change p+1≤w at gap
      have floor:=fl 0;change triangular (ws.length+3)≤(a::(rest++[u,v])).sum at floor
      have total:(a::(rest++[u,v])).sum=triangular (ws.length+3):=(Nat.mul_eq_zero.mp part).elim
        (fun h=>False.elim (by omega)) (fun h=>by omega)
      change a+(rest++[u,v]).sum=ws.length+3+triangular (ws.length+2) at total
      rw [shape,swap_sum] at total
      have head:a=ws.length+3:=by omega
      refine ⟨?_,?_⟩
      · change (w-p)*((a::(rest++[u,v])).sum-triangular (ws.length+3))+surplus w (ws.length+2) (ws++[H,L]) (rest++[u,v])=L-H
        rw [part,e,Nat.zero_add]
      · change a::(rest++[u,v])=(ws.length+3)::lastSwap ws.length
        rw [shape,head]

private theorem swap_perm (n : Nat) : (lastSwap n).Perm (greedy (n+2) (n+2)) := by
  induction n with
  | zero=>exact List.Perm.swap 2 1 []
  | succ n ih=>exact List.Perm.cons (n+3) ih

private theorem swap_cost (ws : List Nat) (H L : Nat) (le : H≤L) :
    cost (ws++[H,L]) (lastSwap ws.length)=
      cost (ws++[H,L]) (greedy (ws.length+2) (ws.length+2))+(L-H) := by
  induction ws with
  | nil=>simp [lastSwap,greedy,cost,Nat.mul_two];omega
  | cons w ws ih=>
    change w*(ws.length+3)+cost (ws++[H,L]) (lastSwap ws.length)=
      (w*(ws.length+3)+cost (ws++[H,L]) (greedy (ws.length+2) (ws.length+2)))+(L-H)
    rw [ih,Nat.add_assoc]

private theorem end_two {α : Type} (l : List α) (n : Nat) (len : l.length=n+2) :
    ∃u a b,l=u++[a,b] ∧ u.length=n := by
  induction n generalizing l with
  | zero=>cases l with
    | nil=>simp at len
    | cons a l=>cases l with
      | nil=>simp at len
      | cons b l=>have e:l.length=0:=by change l.length+1+1=0+2 at len;omega
                  rw [List.length_eq_zero_iff.mp e];exact ⟨[],a,b,rfl,rfl⟩
  | succ n ih=>cases l with
    | nil=>simp at len
    | cons a l=>obtain ⟨u,b,c,e,ul⟩:=ih l (by simp at len;omega)
                exact ⟨a::u,b,c,congrArg (a::·) e,by simp [ul]⟩

private theorem change_last (ws labs : List Nat) (H L u v : Nat) (len : labs.length=ws.length) :
    cost (ws++[H,L+1]) (labs++[u,v])=cost (ws++[H,L]) (labs++[u,v])+v := by
  rw [cost_cat _ _ _ _ len.symm,cost_cat _ _ _ _ len.symm];simp [cost,Nat.succ_mul,Nat.add_assoc]

private theorem greater_gap {p : Nat} (pre : List Nat) (H L : Nat)
    (gaps : Gaps 1 p (pre++[H,L])) : Gaps 1 p (pre++[H,L+1]) := by
  induction pre generalizing p with
  | nil=>exact ⟨gaps.1,by have:=gaps.2.1;exact ⟨by omega,trivial⟩⟩
  | cons a pre ih=>exact ⟨gaps.1,ih gaps.2⟩

private theorem last_swap_digit {v : Nat} (pre labs : List Nat) (u : Nat)
    (len : labs.length=pre.length) (word : labs++[u,v]=lastSwap pre.length) : v=2 := by
  induction pre generalizing labs with
  | nil=>cases labs with
    | nil=>exact (List.cons.inj (List.cons.inj word).2).1
    | cons a labs=>simp at len
  | cons a pre ih=>cases labs with
    | nil=>simp at len
    | cons b labs=>exact ih labs (by simpa using len) (List.cons.inj word).2

private theorem final_gap {p : Nat} (pre : List Nat) {H L : Nat} (gap : Gaps 1 p (pre++[H,L])) : H<L := by
  induction pre generalizing p with
  | nil=>exact gap.2.1
  | cons a pre ih=>exact ih gap.2

private theorem one_edge (pre : List Nat) {H L : Nat} (gap : Gaps 1 0 (pre++[H,L])) :
    let W:=pre++[H,L];let W':=pre++[H,L+1];let d:=pre.length+2;let j:=L-H
    let base:=cost W (greedy d d);let base':=cost W' (greedy d d)
    (hit W d (base+j)).Perm (lastSwap pre.length::hit W' d (base'+j)) := by
  classical
  let Q:=pre++[H];let W:=pre++[H,L];let W':=pre++[H,L+1];let d:=pre.length+2;let j:=L-H
  let base:=cost W (greedy d d);let base':=cost W' (greedy d d)
  have s:W.length=d:=by simp[W,d]
  have t:W'.length=d:=by simp[W',d]
  have h:Q.length+1=d:=by simp[Q,d]
  have g':=greater_gap pre H L gap;have hl:=final_gap pre gap
  have bw:cost W (greedy d W.length)=base:=by rw [s]
  have bt:cost W' (greedy d W'.length)=base':=by rw [t]
  have bshift:base'=base+1:=by
    have b:=(baseline Q L []).2;have b':=(baseline Q (L+1) []).2
    change cost (Q++[L]) (greedy (Q.length+1) (Q++[L]).length)=_ at b
    change cost (Q++[L+1]) (greedy (Q.length+1) (Q++[L+1]).length)=_ at b'
    have w:Q++[L]=W:=by simp[Q,W]
    have w':Q++[L+1]=W':=by simp[Q,W']
    rw [w,h,bw] at b;rw [w',h,bt] at b';omega
  have convert_cfg (l : List Nat) : l∈configs d W.length ↔ l∈configs d W'.length:=by rw [s,t]
  have unique {l : List Nat} (mem:l∈hit W d (base+j)) :
      (∃labs u,l=labs++[u,1] ∧ labs.length=pre.length) ∨ l=lastSwap pre.length := by
    obtain ⟨cf,cov,cs⟩:=hit_iff.mp mem;have len:=((mem_configs ..).mp cf).1.trans s
    obtain ⟨labs,u,v,word,ls⟩:=end_two l pre.length len;subst l
    have perm:=cover_perm len cov
    have pos:0<v:=(mem_labels.mp (perm.mem_iff.mp (List.mem_append_right _ (by simp)))).1
    by_cases unit:v=1
    · exact Or.inl ⟨labs,u,by rw [unit],ls⟩
    · have exc:=cost_excess ((mem_configs ..).mp cf).1 (gaps_zero gap) cov
      rw [bw,cs] at exc
      exact Or.inr (boundary_assignment pre labs ls gap (tail_floor_of_cover cov) (by omega) (by
        change surplus 0 d W (labs++[u,v])≤j;omega)).2
  have new_unit {l : List Nat} (mem:l∈hit W' d (base'+j)) : ∃labs u,l=labs++[u,1] ∧ labs.length=pre.length := by
    obtain ⟨cf,cov,cs⟩:=hit_iff.mp mem;have len:=((mem_configs ..).mp cf).1.trans t
    obtain ⟨labs,u,v,word,ls⟩:=end_two l pre.length len;subst l
    have perm:=cover_perm len cov
    have pos:0<v:=(mem_labels.mp (perm.mem_iff.mp (List.mem_append_right _ (by simp)))).1
    have exc:=cost_excess ((mem_configs ..).mp cf).1 (gaps_zero g') cov
    rw [bt,cs] at exc
    by_cases unit:v=1
    · exact ⟨labs,u,by rw [unit],ls⟩
    · have small:surplus 0 d W' (labs++[u,v])≤L+1-H:=by dsimp[j] at exc;omega
      have eq:=(boundary_assignment pre labs ls g' (tail_floor_of_cover cov) (by omega) small).1
      change surplus 0 d W' (labs++[u,v])=L+1-H at eq
      dsimp[j] at exc;omega
  have except:lastSwap pre.length∉hit W' d (base'+j):=by
    intro mem;obtain ⟨labs,u,word,len⟩:=new_unit mem
    have bad:=last_swap_digit pre labs u len word.symm;omega
  have swapin:lastSwap pre.length∈hit W d (base+j):=by
    have per:=swap_perm pre.length
    have gc:=((mem_configs ..).mp (greedy_mem_configs d d))
    have cc:=greedy_covers (Nat.le_refl d)
    apply hit_iff.mpr;refine ⟨(mem_configs ..).mpr ⟨?_,?_⟩,?_,swap_cost pre H L (Nat.le_of_lt hl)⟩
    · exact per.length_eq.trans (gc.1.trans s.symm)
    · intro a ha;exact gc.2 a (per.mem_iff.mp ha)
    · intro a ap ad;exact per.mem_iff.mpr (cc a ap ad)
  have nod {ws : List Nat} {a m : Nat} : (hit ws a m).Nodup:=(configs_nodup a ws.length).filter _
  apply perm_same nod (List.nodup_cons.mpr ⟨except,nod⟩)
  intro l;constructor
  · intro mem;rcases unique mem with ⟨labs,u,word,len⟩|word
    · apply List.mem_cons.mpr;right
      obtain ⟨cf,cov,cs⟩:=hit_iff.mp mem;apply hit_iff.mpr;refine ⟨(convert_cfg l).mp cf,cov,?_⟩
      rw [word] at cs ⊢
      have eq:=change_last pre labs H L u 1 len
      change cost W' (labs++[u,1])=cost W (labs++[u,1])+1 at eq
      change cost W (labs++[u,1])=base+j at cs
      change cost W' (labs++[u,1])=base'+j
      omega
    · exact List.mem_cons.mpr (Or.inl word)
  · intro mem;rcases List.mem_cons.mp mem with word|mem
    · exact word ▸ swapin
    · obtain ⟨labs,u,word,len⟩:=new_unit mem
      obtain ⟨cf,cov,cs⟩:=hit_iff.mp mem;apply hit_iff.mpr;refine ⟨(convert_cfg l).mpr cf,cov,?_⟩
      rw [word] at cs ⊢
      have eq:=change_last pre labs H L u 1 len
      change cost W' (labs++[u,1])=cost W (labs++[u,1])+1 at eq
      change cost W' (labs++[u,1])=base'+j at cs
      change cost W (labs++[u,1])=base+j
      omega

/-- Normalized finite digit polynomial, with as many labels as selected units. -/
def fullJet (ws : List Nat) (j : Nat) : B :=
  (digitSum ws.length ws).coeff (cost ws (greedy ws.length ws.length)+j)

theorem full_jet_snoc (pre : List Nat) (w : Nat) {j : Nat}
    (sort : Gaps 0 0 (pre++[w])) (away : lastDigit 0 pre+j<w) :
    fullJet (pre++[w]) j=fullJet pre j := by
  have gaps:Gaps (j+1) (lastDigit 0 pre) [w]:=⟨by omega,trivial⟩
  have st:=stable_digit_jet pre w [] (Nat.lt_succ_self j) sort gaps
  have iso:=isolated_digit_jet pre w [] (Nat.lt_succ_self j) sort gaps
  have len:(pre++[w]).length=pre.length+1:=by simp
  unfold fullJet;rw [len];simpa only [len] using st.symm.trans iso

private theorem last_snoc (p : Nat) (pre : List Nat) (H : Nat) :
    lastDigit p (pre++[H])=H := by
  induction pre generalizing p with
  | nil=>rfl
  | cons a pre ih=>exact ih _

/-- Adding one selected binary unit first changes the normalized polynomial
at the gap with the last unit. Its coefficient there flips in characteristic two. -/
theorem first_flip (pre : List Nat) {H L : Nat} (gap : Gaps 1 0 (pre++[H,L])) :
    fullJet (pre++[H,L]) (L-H)=(1:B)+fullJet (pre++[H]) (L-H) := by
  let Q:=pre++[H];let W:=pre++[H,L];let W':=pre++[H,L+1];let d:=pre.length+2;let j:=L-H
  have len:W.length=d:=by simp[W,d]
  have len':W'.length=d:=by simp[W',d]
  have per:=one_edge pre gap
  have bridge:fullJet W j=(1:B)+fullJet W' j:=by
    unfold fullJet;rw [len,len',coeff_hit,coeff_hit,per.length_eq];rfl
  rw [bridge]
  apply congrArg ((1:B)+·)
  have w':Q++[L+1]=W':=by simp[Q,W']
  rw [←w'];apply full_jet_snoc
  · rw [w'];exact gaps_zero (greater_gap pre H L gap)
  · change lastDigit 0 (pre++[H])+j<L+1;rw [last_snoc];have:=final_gap pre gap;dsimp[j];omega

end MZV.BinaryGrowth
