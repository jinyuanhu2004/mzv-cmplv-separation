import ThakurBinaryOddJet

namespace MZV.BinaryGrowth

/-- The last consumed digit weight (or p for an empty block). -/
def lastDigit (p : Nat) : List Nat→Nat
  | []=>p
  | w::ws=>lastDigit w ws

theorem tail_surplus (p d : Nat) (pre suf labs tail : List Nat) (len : pre.length=labs.length) :
    surplus (lastDigit p pre) (d-pre.length) suf tail≤surplus p d (pre++suf) (labs++tail) := by
  induction pre generalizing p d labs with
  | nil=>cases labs <;> simp_all [lastDigit]
  | cons w ws ih=>cases labs with
    | nil=>simp at len
    | cons l ls=>
      have e:=ih w (d-1) ls (by simpa using len)
      simp only [lastDigit,List.cons_append,List.length_cons,surplus]
      rw [show d-(ws.length+1)=d-1-ws.length by omega];omega

theorem floor_drop {d : Nat} {labels : List Nat} (floor : TailFloor d labels) (i : Nat) :
    TailFloor (d-i) (labels.drop i) := by
  intro j;have h:=floor (i+j)
  simpa only [List.drop_drop,show (d-i)-j=d-(i+j) by omega] using h

theorem frozen_suffix {d L : Nat} (pre suf : List Nat) {labels : List Nat}
    (sort : Gaps 0 0 (pre++suf)) (gaps : Gaps L (lastDigit 0 pre) suf)
    (cfg : labels∈configs d (pre++suf).length) (cov : Covers d labels)
    (near : cost (pre++suf) labels<cost (pre++suf) (greedy d (pre++suf).length)+L) :
    labels.drop pre.length=greedy (d-pre.length) suf.length := by
  have len:=((mem_configs ..).mp cfg).1
  let a:=labels.take pre.length;let h:=labels.drop pre.length
  have pl:pre.length≤labels.length:=by rw [len,List.length_append];omega
  have la:pre.length=a.length:=by simp [a,Nat.min_eq_left pl]
  have ht:h.length=suf.length:=by simp [h,len];omega
  have e:=tail_surplus 0 d pre suf a h la
  have cat:a++h=labels:=List.take_append_drop ..
  rw [cat] at e
  have lo:=cost_excess len sort cov
  have small : surplus (lastDigit 0 pre) (d-pre.length) suf h<L:=by omega
  exact freeze ht gaps (floor_drop (tail_floor_of_cover cov) _) small

theorem greedy_zero (n : Nat) : greedy 0 n=List.replicate n 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [greedy,Nat.zero_sub,List.replicate_succ,ih]

private theorem perm_by_size {α : Type u} {l r : List α} (nd : l.Nodup)
    (sub : ∀a∈l,a∈r) (eq : l.length=r.length) : l.Perm r := by
  classical
  induction l generalizing r with
  | nil=>cases r <;> simp_all
  | cons x xs ih=>
    obtain ⟨nx,nt⟩:=List.nodup_cons.mp nd
    have mem:=sub x (List.mem_cons_self ..)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨mem,ih nt ?_ ?_⟩
    · intro y hy;have ne:y≠x:=by intro e;subst y;exact nx hy
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem mem,←eq];simp

theorem perm_same {α : Type u} {l r : List α} (nl : l.Nodup) (nr : r.Nodup)
    (eq : ∀a,a∈l↔a∈r) : l.Perm r := by
  have le {s t : List α} (ns:s.Nodup) (sub:∀a∈s,a∈t) : s.length≤t.length:=by
    classical
    induction s generalizing t with
    | nil=>simp
    | cons x xs ih=>
      obtain ⟨nx,nt⟩:=List.nodup_cons.mp ns
      have mem:=sub x (List.mem_cons_self ..)
      have lo:=ih (t:=t.erase x) nt (fun a h=>(List.mem_erase_of_ne (show a≠x by intro eq;subst a;exact nx h)).mpr (sub a (List.mem_cons_of_mem _ h)))
      rw [List.length_erase_of_mem mem] at lo
      have pos:=List.length_pos_iff.mpr (show t≠[] by intro eq;rw [eq] at mem;exact List.not_mem_nil mem)
      simp;omega
  exact perm_by_size nl (fun a h=>(eq a).1 h)
    (Nat.le_antisymm (le nl (fun a h=>(eq a).1 h)) (le nr (fun a h=>(eq a).2 h)))

def labels (d : Nat) := (List.range d).map Nat.succ
theorem mem_labels {i d : Nat} : i∈labels d ↔ 0<i ∧ i≤d := by
  constructor
  · intro h;obtain ⟨j,hj,e⟩:=List.mem_map.mp h;have :=List.mem_range.mp hj;omega
  · rintro ⟨p,b⟩;exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

theorem cover_perm {d : Nat} {u : List Nat} (len : u.length=d) (cov : Covers d u) :
    u.Perm (labels d) := by
  apply List.Perm.symm
  apply perm_by_size (List.pairwise_map.mpr (List.nodup_range.imp (by intro x y h e;exact h (Nat.succ.inj e))))
    (fun i h=>cov i (mem_labels.mp h).1 (mem_labels.mp h).2) (by simp [labels,len])

/-- Ordered prefix sums need only the first d certainly selected digits.
No particular ordering of the positive labels is fixed. -/
theorem near_lower_shape {L : Nat} (pre suf : List Nat) {l : List Nat}
    (sort : Gaps 0 0 (pre++suf)) (gaps : Gaps L (lastDigit 0 pre) suf)
    (cfg : l∈configs pre.length (pre++suf).length) (cov : Covers pre.length l)
    (near : cost (pre++suf) l<cost (pre++suf) (greedy pre.length (pre++suf).length)+L) :
    ∃u : List Nat,u.Perm (labels pre.length) ∧ l=u++List.replicate suf.length 0 := by
  let d:=pre.length
  have z:=frozen_suffix pre suf sort gaps cfg cov near
  rw [Nat.sub_self,greedy_zero] at z
  let u:=l.take d
  have all:=((mem_configs ..).mp cfg).1
  have len:u.length=d:=by simp [u,Nat.min_eq_left (show d≤l.length by rw [all,List.length_append];dsimp [d];omega)]
  have word : l=u++List.replicate suf.length 0:=by rw [←z];exact (List.take_append_drop ..).symm
  refine ⟨u,cover_perm len (fun i ip hi=>?_),word⟩
  have h:=cov i ip hi;rw [word] at h
  exact (List.mem_append.mp h).elim id (fun z=>False.elim (by have e:=(List.mem_replicate.mp z).2;omega))

theorem near_upper_shape {L w : Nat} (pre ts : List Nat) {l : List Nat}
    (sort : Gaps 0 0 (pre++w::ts)) (gaps : Gaps L (lastDigit 0 pre) (w::ts))
    (cfg : l∈configs (pre.length+1) (pre++w::ts).length) (cov : Covers (pre.length+1) l)
    (near : cost (pre++w::ts) l<cost (pre++w::ts) (greedy (pre.length+1) (pre++w::ts).length)+L) :
    ∃u : List Nat,u.Perm (labels pre.length) ∧ l=u.map Nat.succ++1::List.replicate ts.length 0 := by
  let d:=pre.length
  have z:=frozen_suffix pre (w::ts) sort gaps cfg cov near
  rw [show pre.length+1-pre.length=1 by omega] at z
  change l.drop pre.length=1::greedy 0 ts.length at z;rw [greedy_zero] at z
  let p:=l.take d
  have all:=((mem_configs ..).mp cfg).1
  have len:p.length=d:=by simp [p,Nat.min_eq_left (show d≤l.length by rw [all,List.length_append];dsimp [d];omega)]
  have word:l=p++1::List.replicate ts.length 0:=by rw [←z];exact (List.take_append_drop ..).symm
  let u:=p.map Nat.pred
  have plen : u.length=d:=by simp [u,len]
  have cup : Covers d u:=by
    intro i ip hi
    have h:=cov (i+1) (by omega) (by omega)
    rw [word] at h
    have m : i+1∈p:=(List.mem_append.mp h).elim id (fun q=>(List.mem_cons.mp q).elim (fun eq=>False.elim (by omega))
      (fun eq=>False.elim (by have e:=(List.mem_replicate.mp eq).2;omega)))
    exact List.mem_map.mpr ⟨i+1,m,rfl⟩
  have perm:=cover_perm plen cup
  have shift:u.map Nat.succ=p:=by
    rw [List.map_map];apply Eq.trans (b:=p.map id) _ (by simp)
    apply List.map_congr_left;intro i hi
    have m : i.pred∈u:=List.mem_map.mpr ⟨i,hi,rfl⟩
    have pos:=(mem_labels.mp (perm.mem_iff.mp m)).1
    change i.pred+1=i;cases i with
    | zero=>exact False.elim (Nat.not_lt_zero _ pos)
    | succ i=>rfl
  exact ⟨u,perm,by rw [shift,word]⟩

private theorem greedy_split_lower (d t : Nat) :
    greedy d (d+t)=greedy d d++List.replicate t 0 := by
  induction d with
  | zero=>simpa only [Nat.zero_add,greedy,List.nil_append] using greedy_zero t
  | succ d ih=>rw [Nat.succ_add,greedy,greedy,Nat.succ_sub_one,ih];rfl

private theorem greedy_split_upper (d t : Nat) :
    greedy (d+1) (d+(t+1))=(greedy d d).map Nat.succ++1::List.replicate t 0 := by
  induction d with
  | zero=>simp [greedy,greedy_zero]
  | succ d ih=>rw [show (d+1)+(t+1)=(d+(t+1))+1 by omega];change (d+2)::greedy (d+1) (d+(t+1))=(d+2)::((greedy d d).map Nat.succ++_);rw [ih]

theorem cost_cat (ws ls a b : List Nat) (len : ws.length=ls.length) :
    cost (ws++a) (ls++b)=cost ws ls+cost a b := by
  induction ws generalizing ls with
  | nil=>cases ls <;> simp_all [cost]
  | cons w ws ih=>cases ls with
    | nil=>simp at len
    | cons l ls=>simp only [List.cons_append,cost,ih ls (by simpa using len),Nat.add_assoc]

private theorem cost_zeros (ts : List Nat) : cost ts (List.replicate ts.length 0)=0 := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp [List.replicate_succ,cost,ih]

private theorem cost_shift (ws ls : List Nat) (len : ws.length=ls.length) :
    cost ws (ls.map Nat.succ)=cost ws ls+ws.sum := by
  induction ws generalizing ls with
  | nil=>rfl
  | cons w ws ih=>cases ls with
    | nil=>simp at len
    | cons h ts=>simp only [List.map_cons,List.sum_cons,cost,Nat.mul_succ,ih ts (by simpa using len)];omega

private def lowAttach (m : Nat) (u : List Nat) := u++List.replicate (m+1) 0
private def highAttach (m : Nat) (u : List Nat) := u.map Nat.succ++1::List.replicate m 0

private theorem attach_cost (pre : List Nat) (w : Nat) (ts u : List Nat) (len : u.length=pre.length) :
    cost (pre++w::ts) (lowAttach ts.length u)=cost pre u ∧
    cost (pre++w::ts) (highAttach ts.length u)=cost pre u+pre.sum+w := by
  constructor
  · rw [lowAttach,cost_cat _ _ _ _ len.symm,show ts.length+1=(w::ts).length from rfl,cost_zeros,Nat.add_zero]
  · rw [highAttach,cost_cat _ _ _ _ (by simpa using len.symm),cost_shift _ _ len.symm,cost,cost_zeros,Nat.mul_one,Nat.add_zero]

theorem baseline (pre : List Nat) (w : Nat) (ts : List Nat) :
    let W:=pre++w::ts;let d:=pre.length;let base:=cost pre (greedy d d)
    cost W (greedy d W.length)=base ∧ cost W (greedy (d+1) W.length)=base+pre.sum+w := by
  dsimp only
  have len:=((mem_configs ..).mp (greedy_mem_configs pre.length pre.length)).1
  have both:=attach_cost pre w ts _ len
  simpa only [List.length_append,List.length_cons,greedy_split_lower,greedy_split_upper,lowAttach,highAttach] using both

noncomputable def hit (ws : List Nat) (d n : Nat) : List (List Nat) := by
  classical
  exact (configs d ws.length).filter (fun l=>decide (Covers d l ∧ cost ws l=n))


theorem hit_iff {ws l : List Nat} {d n : Nat} :
    l∈hit ws d n ↔ l∈configs d ws.length ∧ Covers d l ∧ cost ws l=n := by classical simp [hit]

private theorem attach_good (pre : List Nat) (w : Nat) (ts : List Nat) {u : List Nat} (perm : u.Perm (labels pre.length)) :
    let W:=pre++w::ts;let d:=pre.length;let m:=ts.length
    (lowAttach m u∈configs d W.length ∧ Covers d (lowAttach m u)) ∧
    (highAttach m u∈configs (d+1) W.length ∧ Covers (d+1) (highAttach m u)) := by
  have len : u.length=pre.length:=by simpa [labels] using perm.length_eq
  have mem (i : Nat) : i∈u↔0<i ∧ i≤pre.length :=perm.mem_iff.trans mem_labels
  refine ⟨⟨(mem_configs ..).mpr ⟨by simp [lowAttach,len],?_⟩,?_⟩,
    ⟨(mem_configs ..).mpr ⟨by simp [highAttach,len],?_⟩,?_⟩⟩
  · intro i h;change i∈u++_ at h
    exact (List.mem_append.mp h).elim (fun m=>((mem i).1 m).2) (fun m=>by have e:=(List.mem_replicate.mp m).2;omega)
  · intro i ip il;exact List.mem_append_left _ ((mem i).2 ⟨ip,il⟩)
  · intro i h;change i∈u.map Nat.succ++_ at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h;have b:=((mem a).1 ha).2;omega
    · rcases List.mem_cons.mp h with e|e
      · omega
      · have e':=(List.mem_replicate.mp e).2;omega
  · intro i ip il;by_cases one:i=1
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl one))
    · apply List.mem_append_left;apply List.mem_map.mpr
      exact ⟨i-1,(mem _).2 ⟨by omega,by omega⟩,by omega⟩

private theorem hits_both (pre : List Nat) (w : Nat) (ts : List Nat) {j L : Nat} (small : j<L)
    (sort : Gaps 0 0 (pre++w::ts)) (gap : Gaps L (lastDigit 0 pre) (w::ts)) :
    let W:=pre++w::ts;let d:=pre.length;let base:=cost pre (greedy d d);let T:=hit pre d (base+j)
    (hit W d (base+j)).Perm (T.map (lowAttach ts.length)) ∧
    (hit W (d+1) (base+pre.sum+w+j)).Perm (T.map (highAttach ts.length)) := by
  classical
  let W:=pre++w::ts;let d:=pre.length;let base:=cost pre (greedy d d);let T:=hit pre d (base+j)
  have nod {ws : List Nat} {d k : Nat} : (hit ws d k).Nodup:=(configs_nodup d ws.length).filter _
  have loInj : ∀{a b : List Nat},lowAttach ts.length a=lowAttach ts.length b→a=b:=fun {a b} e=>List.append_cancel_right e
  have hiInj : ∀{a b : List Nat},highAttach ts.length a=highAttach ts.length b→a=b:=by
    intro a b e;have h : a.map Nat.succ=b.map Nat.succ:=List.append_cancel_right e
    have h2:=congrArg (List.map Nat.pred) h
    simpa only [List.map_map,show Nat.pred ∘ Nat.succ=id from rfl,List.map_id_fun] using h2
  have unpack {u : List Nat} (h:u∈T) : u.Perm (labels d) ∧ cost pre u=base+j :=by
    obtain ⟨cf,cv,cs⟩:=hit_iff.mp h;exact ⟨cover_perm ((mem_configs ..).mp cf).1 cv,cs⟩
  have toT {u : List Nat} (per:u.Perm (labels d)) (costeq : cost pre u=base+j) : u∈T:=by
    have len : u.length=d:=by simpa [labels] using per.length_eq
    have eq (i : Nat) : i∈u↔0<i∧i≤d:=per.mem_iff.trans mem_labels
    exact hit_iff.mpr ⟨(mem_configs ..).mpr ⟨len,fun i hi=>((eq i).1 hi).2⟩,fun i ip il=>(eq i).2 ⟨ip,il⟩,costeq⟩
  obtain ⟨bl,bh⟩:=baseline pre w ts
  constructor
  · apply perm_same nod (List.pairwise_map.mpr (nod.imp (fun ne e=>ne (loInj e))))
    intro l;constructor
    · intro h;obtain ⟨cf,cv,ct⟩:=hit_iff.mp h
      obtain ⟨u,per,word⟩:=near_lower_shape pre (w::ts) sort gap cf cv (by rw [bl,ct];omega)
      have len:u.length=d:=by simpa [labels] using per.length_eq
      change l=lowAttach ts.length u at word
      rw [word,(attach_cost pre w ts u len).1] at ct
      exact List.mem_map.mpr ⟨u,toT per ct,word.symm⟩
    · intro h;obtain ⟨u,hm,rfl⟩:=List.mem_map.mp h;obtain ⟨per,ct⟩:=unpack hm
      have len:u.length=d:=by simpa [labels] using per.length_eq
      have data:=(attach_good pre w ts per).1
      exact hit_iff.mpr ⟨data.1,data.2,((attach_cost pre w ts u len).1).trans ct⟩
  · apply perm_same nod (List.pairwise_map.mpr (nod.imp (fun ne e=>ne (hiInj e))))
    intro l;constructor
    · intro h;obtain ⟨cf,cv,ct⟩:=hit_iff.mp h
      obtain ⟨u,per,word⟩:=near_upper_shape pre ts sort gap cf cv (by rw [bh,ct];omega)
      have len:u.length=d:=by simpa [labels] using per.length_eq
      change l=highAttach ts.length u at word
      rw [word,(attach_cost pre w ts u len).2] at ct
      change cost pre u+pre.sum+w=base+pre.sum+w+j at ct
      exact List.mem_map.mpr ⟨u,toT per (by omega),word.symm⟩
    · intro h;obtain ⟨u,hm,rfl⟩:=List.mem_map.mp h;obtain ⟨per,ct⟩:=unpack hm
      have len:u.length=d:=by simpa [labels] using per.length_eq
      have data:=(attach_good pre w ts per).2
      apply hit_iff.mpr;refine ⟨data.1,data.2,?_⟩
      change cost (pre++w::ts) (highAttach ts.length u)=base+pre.sum+w+j
      rw [(attach_cost pre w ts u len).2,ct];omega

def countBit : Nat→B
  | 0=>0
  | n+1=>1+countBit n

private theorem sum_hits {α : Type} (ls : List α) (good : α→Prop) [DecidablePred good] :
    sumOver ls (fun a=>if good a then (1:B) else 0)=countBit (ls.filter (fun a=>decide (good a))).length := by
  induction ls with
  | nil=>rfl
  | cons a ls ih=>
    by_cases h:good a
    · change (if good a then (1:B) else 0)+_=_
      simp only [if_pos h,List.filter_cons,decide_true,h,if_true,List.length_cons,countBit];exact congrArg ((1:B)+·) ih
    · change (if good a then (1:B) else 0)+_=_
      simp only [if_neg h,List.filter_cons,decide_false,h,Bool.false_eq_true,if_false,CutoffRing.zero_add];exact ih

theorem coeff_hit (W : List Nat) (d n : Nat) :
    (digitSum d W).coeff n=countBit (hit W d n).length := by
  classical
  unfold digitSum
  rw [expand_monic_sum,sum_coeff]
  rw [show countBit (hit W d n).length=sumOver (configs d W.length) (fun l=>if Covers d l ∧ cost W l=n then (1:B) else 0)
    from (sum_hits _ _).symm]
  apply sum_congr;intro l _
  by_cases cov:Covers d l
  · rw [dif_pos cov];change (if n=cost W l then (1:B) else 0)=_;by_cases e:n=cost W l <;> simp [cov,e,Eq.comm]
  · rw [dif_neg cov];change (if n=cost W l then (0:B) else 0)=_;simp [cov]

/-- Across a gap in the list of missing binary units the two consecutive
normalized degree sums have the same coefficients through the gap precision. -/
theorem stable_digit_jet (pre : List Nat) (w : Nat) (ts : List Nat) {j L : Nat} (small : j<L)
    (sort : Gaps 0 0 (pre++w::ts)) (gap : Gaps L (lastDigit 0 pre) (w::ts)) :
    let W:=pre++w::ts;let d:=pre.length
    (digitSum d W).coeff (cost W (greedy d W.length)+j)=
      (digitSum (d+1) W).coeff (cost W (greedy (d+1) W.length)+j) := by
  dsimp only
  obtain ⟨l,r⟩:=hits_both pre w ts small sort gap
  obtain ⟨bl,bh⟩:=baseline pre w ts
  rw [bl,bh,coeff_hit,coeff_hit,l.length_eq,r.length_eq,List.length_map,List.length_map]

/-- When all larger missing-unit gaps exceed j, the normalized truncated
sum agrees with the normalized polynomial using only the selected units. -/
theorem isolated_digit_jet (pre : List Nat) (w : Nat) (ts : List Nat) {j L : Nat} (small : j<L)
    (sort : Gaps 0 0 (pre++w::ts)) (gap : Gaps L (lastDigit 0 pre) (w::ts)) :
    let W:=pre++w::ts;let d:=pre.length
    (digitSum d W).coeff (cost W (greedy d W.length)+j)=
      (digitSum d pre).coeff (cost pre (greedy d d)+j) := by
  dsimp only
  obtain ⟨l,_⟩:=hits_both pre w ts small sort gap
  rw [(baseline pre w ts).1,coeff_hit,coeff_hit,l.length_eq,List.length_map]

end MZV.BinaryGrowth
