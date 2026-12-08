import BinaryGrowthMinimum

namespace MZV.BinaryGrowth

/-- Removing i assigned digits from a covering destroys at most i of the
required labels. Every remaining tail has at least the triangular label sum. -/
def TailFloor (d : Nat) (labels : List Nat) := ∀i,triangular (d-i)≤(labels.drop i).sum

private theorem mapped_sum (l : Nat) (labels : List Nat) :
    (labels.map (dropLabel l)).sum≤labels.sum := by
  induction labels with
  | nil=>exact Nat.le_refl _
  | cons h t ih=>exact Nat.add_le_add (drop_le l h) ih

theorem tail_floor_of_cover {d : Nat} {labels : List Nat} (h : Covers d labels) : TailFloor d labels := by
  intro i
  induction i generalizing d labels with
  | zero=>simpa using (cover_bounds h).2
  | succ i ih=>
    cases d with
    | zero=>simp [triangular]
    | succ d=>
      cases labels with
      | nil=>exact False.elim ((List.not_mem_nil (a:=d+1)) (h _ (by omega) (by omega)))
      | cons l labels=>
        have lo:=ih (cover_drop h)
        rw [←List.map_drop] at lo
        have hi:=mapped_sum l (labels.drop i)
        simpa only [Nat.succ_sub_succ_eq_sub,List.drop_succ_cons] using Nat.le_trans lo hi

theorem TailFloor.tail {d l : Nat} {ls : List Nat} (h : TailFloor d (l::ls)) :
    TailFloor (d-1) ls := by
  intro i;have a:=h (i+1)
  rwa [List.drop_succ_cons,show d-(i+1)=d-1-i by omega] at a

/-- Weighted surplus of every tail's label sum over the best possible sum. -/
def surplus (p d : Nat) : List Nat→List Nat→Nat
  | w::ws,l::ls=>(w-p)*((l::ls).sum-triangular d)+surplus w (d-1) ws ls
  | _,_=>0

def floorCost (p d : Nat) : List Nat→Nat
  | []=>0
  | w::ws=>(w-p)*triangular d+floorCost w (d-1) ws

def Gaps (L p : Nat) : List Nat→Prop
  | []=>True
  | w::ws=>p+L≤w ∧ Gaps L w ws

theorem gaps_zero {L p : Nat} {ws : List Nat} (h : Gaps L p ws) : Gaps 0 p ws := by
  induction ws generalizing p with
  | nil=>trivial
  | cons w ws ih=>exact ⟨by have :=h.1;omega,ih h.2⟩

theorem cost_layers {ws ls : List Nat} (p d : Nat) (len : ls.length=ws.length)
    (sort : Gaps 0 p ws) (floor : TailFloor d ls) :
    cost ws ls=p*ls.sum+floorCost p d ws+surplus p d ws ls := by
  induction ws generalizing ls p d with
  | nil=>cases ls <;> simp_all [cost,floorCost,surplus]
  | cons w ws ih=>
    cases ls with
    | nil=>simp at len
    | cons l ls=>
      have le:=floor 0;change triangular d≤l+ls.sum at le
      have pw:=sort.1;change p+0≤w at pw
      have rest:=ih w (d-1) (by simpa using len) sort.2 floor.tail
      have hs:triangular d+(l+ls.sum-triangular d)=l+ls.sum:=by omega
      have hw:p+(w-p)=w:=by omega
      have split : p*(l+ls.sum)+(w-p)*triangular d+(w-p)*(l+ls.sum-triangular d)=w*(l+ls.sum):=by
        rw [Nat.add_assoc,←Nat.mul_add,hs,←Nat.add_mul,hw]
      simp only [cost,List.sum_cons,floorCost,surplus] at ⊢
      rw [rest,Nat.mul_add w l ls.sum] at *
      omega

theorem greedy_label_sum (d m : Nat) (len : d≤m) : (greedy d m).sum=triangular d := by
  induction m generalizing d with
  | zero=>simp [show d=0 by omega,greedy,triangular]
  | succ m ih=>cases d with
    | zero=>simpa [greedy,triangular] using ih 0 (Nat.zero_le m)
    | succ d=>simp only [greedy,List.sum_cons,Nat.succ_sub_one,triangular,ih d (by omega)]

theorem greedy_surplus (p d : Nat) (ws : List Nat) (len : d≤ws.length) :
    surplus p d ws (greedy d ws.length)=0 := by
  induction ws generalizing p d with
  | nil=>rfl
  | cons w ws ih=>
    change (w-p)*((greedy d (ws.length+1)).sum-triangular d)+surplus w (d-1) ws _=0
    rw [greedy_label_sum d (ws.length+1) (by simpa using len),Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact ih _ _ (by simpa using Nat.sub_le_sub_right len 1)

theorem cost_excess {d : Nat} {ws ls : List Nat} (len : ls.length=ws.length) (sort : Gaps 0 0 ws)
    (cov : Covers d ls) : cost ws ls=cost ws (greedy d ws.length)+surplus 0 d ws ls := by
  have dlen: d≤ws.length:=len ▸ (cover_bounds cov).1
  have gr:=(mem_configs ..).mp (greedy_mem_configs d ws.length)
  have lc:=cost_layers 0 d len sort (tail_floor_of_cover cov)
  have gc:=cost_layers 0 d gr.1 sort (tail_floor_of_cover (greedy_covers dlen))
  rw [greedy_surplus _ _ _ dlen,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at gc
  simpa [gc] using lc

theorem saturated {p L w d l : Nat} {ws ls : List Nat} (gap : p+L≤w)
    (floor : TailFloor d (l::ls)) (near : surplus p d (w::ws) (l::ls)<L) :
    (l::ls).sum=triangular d := by
  have lo:=floor 0;change triangular d≤(l::ls).sum at lo
  by_cases full : (l::ls).sum=triangular d
  · exact full
  have pos : 0<(l::ls).sum-triangular d:=by omega
  have mul:=Nat.le_mul_of_pos_right (w-p) pos
  change (w-p)*((l::ls).sum-triangular d)+_ <L at near
  omega

/-- If all remaining digit gaps exceed the jet precision, the assignment
must be precisely greedy on the remaining labels. -/
theorem freeze {p L d : Nat} {ws ls : List Nat} (len : ls.length=ws.length)
    (gaps : Gaps L p ws) (floor : TailFloor d ls) (near : surplus p d ws ls<L) :
    ls=greedy d ws.length := by
  induction ws generalizing p d ls with
  | nil=>cases ls <;> simp_all [greedy]
  | cons w ws ih=>
    cases ls with
    | nil=>simp at len
    | cons l ls=>
      have eq:=saturated gaps.1 floor near
      have nlen : ls.length=ws.length:=by simpa using len
      have small : surplus w (d-1) ws ls<L:=by change _+surplus w (d-1) ws ls<L at near;omega
      have f:=ih nlen gaps.2 floor.tail small
      have dlen : d≤ws.length+1 := by
        have late:=floor (ls.length+1)
        rw [show (l::ls).drop (ls.length+1)=[] from List.drop_length] at late
        have triPos (k : Nat) : k≤triangular k:=by cases k with
          | zero=>decide
          | succ k=>exact Nat.le_add_right .. 
        have a:=triPos (d-(ls.length+1));change triangular (d-(ls.length+1))≤0 at late;omega
      have tail:=greedy_label_sum (d-1) ws.length (by omega)
      rw [←f] at tail
      have tri : triangular d=d+triangular (d-1):=by cases d <;> rfl
      change l+ls.sum=triangular d at eq
      have head : l=d:=by omega
      rw [head,f];rfl

/-- For an odd weight, its first two missing digit units are 1 and L.
All other digit gaps are at least L. Below the Lth excess place, the
only surviving configurations are greedy and the transposition of those
first two units. -/
theorem odd_first_two {L d : Nat} {ws ls : List Nat} (pL : 1<L)
    (gaps : Gaps L L ws) (cfg : ls∈configs (d+2) (ws.length+2))
    (cov : Covers (d+2) ls) (near : cost (1::L::ws) ls<
      cost (1::L::ws) (greedy (d+2) (ws.length+2))+L) :
    ls=(d+2)::(d+1)::greedy d ws.length ∨ ls=(d+1)::(d+2)::greedy d ws.length := by
  have len:=((mem_configs ..).mp cfg).1
  have full : Gaps 0 0 (1::L::ws):=⟨by decide,by exact ⟨by omega,gaps_zero gaps⟩⟩
  have exc:=cost_excess (ws:=1::L::ws) (by simpa only [List.length_cons] using len) full cov
  cases ls with
  | nil=>simp at len
  | cons x ls=>
    cases ls with
    | nil=>simp at len
    | cons y ls=>
      have tl:ls.length=ws.length:=by simp only [List.length_cons] at len;omega
      have floor:=tail_floor_of_cover cov
      have nf : surplus L d ws ls<L:=by
        change cost (1::L::ws) _=cost (1::L::ws) (greedy (d+2) (ws.length+2))+
          (_+(_+surplus L d ws ls)) at exc
        omega
      have clipped:=freeze tl gaps floor.tail.tail nf
      change ls=greedy d ws.length at clipped
      have small:=((mem_configs ..).mp (greedy_mem_configs d ws.length)).2
      rw [clipped] at cov ⊢
      have inPair (i : Nat) (b:d<i) (hi:i≤d+2) : i=x ∨ i=y := by
        have h:=cov i (by omega) hi
        simp only [List.mem_cons] at h
        exact h.elim Or.inl (fun a=>a.elim Or.inr (fun mem=>False.elim (Nat.not_lt_of_ge (small i mem) b)))
      have a:=inPair (d+1) (by omega) (by omega)
      have b:=inPair (d+2) (by omega) (by omega)
      rcases a with a|a <;> rcases b with b|b
      · omega
      · right;rw [←a,←b]
      · left;rw [←a,←b]
      · omega

theorem swapped_cost (L d : Nat) (ws : List Nat) (pL : 0<L) :
    cost (1::L::ws) ((d+1)::(d+2)::greedy d ws.length)=
      cost (1::L::ws) (greedy (d+2) (ws.length+2))+(L-1) := by
  simp only [greedy,cost,Nat.succ_sub_one,Nat.one_mul,Nat.mul_succ]
  omega

end MZV.BinaryGrowth
