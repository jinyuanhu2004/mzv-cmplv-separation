import SheatsComparison
namespace MZV.SheatsExchange
open Packets ExtensionGrowth GeneralGrowth

private theorem total_mem {g : Nat → Nat} (xs : List Nat) {i : Nat} (h : i∈xs) : g i≤total g xs := by
  rw [total_perm _ (List.perm_cons_erase h)]
  exact Nat.le_add_right ..

private theorem sub_raw (p : Nat) {xs ys : List Nat} (sub : xs.Sublist ys) : raw p xs ≤ raw p ys := by
  obtain ⟨extra,perm⟩ := sub.exists_perm_append
  rw [raw_perm p perm,raw_join];exact Nat.le_add_right ..

theorem powers_make_target {p : Nat} (_hp : 1<p) (index : Nat → Nat) (xs : List Nat) (t : Nat)
    (cap : ∀i∈xs,index i≤t) (ample : p^t≤total (fun i => p^(index i)) xs) :
    ∃ ys, ys.Sublist xs ∧ total (fun i => p^(index i)) ys=p^t := by
  let val := fun i => p^(index i)
  let ss := xs.mergeSort (fun x y => decide (index y≤index x))
  have perm : ss.Perm xs := List.mergeSort_perm ..
  have sort : ss.Pairwise (fun x y => index y≤index x) := by
    simpa [ss] using List.sorted_mergeSort (le:=fun x y => decide (index y≤index x))
      (fun a b c hab hbc => by simpa only [decide_eq_true_eq] using (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by simp;omega) xs
  have pick (as : List Nat) (sorted : as.Pairwise (fun x y => index y≤index x)) (n : Nat)
      (div : ∀i∈as,val i∣n) (enough : n≤total val as) : ∃ys,ys.Sublist as ∧ total val ys=n := by
    induction as generalizing n with
    | nil => exact ⟨[],.slnil,by change 0=n;change n≤0 at enough;omega⟩
    | cons a as ih =>
      by_cases zero : n=0
      · exact ⟨[],List.nil_sublist _,by subst n;rfl⟩
      obtain ⟨ord,rest⟩ := List.pairwise_cons.mp sorted
      have av := div a (by simp)
      have le := Nat.le_of_dvd (by omega : 0<n) av
      have t : ∀i∈as,val i∣n-val a := by
        intro i hi
        have e : val i∣val a := Nat.pow_dvd_pow p (ord i hi)
        exact Nat.dvd_sub (div i (by simp [hi])) e
      have en : n-val a≤total val as := by change n≤val a+_ at enough;omega
      obtain ⟨ys,sub,sz⟩ := ih rest _ t en
      exact ⟨a::ys,sub.cons₂ _,by change val a+total val ys=n;rw [sz];omega⟩
  have suff : p^t≤total val ss := (total_perm _ perm) ▸ ample
  obtain ⟨ys,sub,sz⟩ := pick ss sort _ (fun i hi => Nat.pow_dvd_pow _ (cap i (perm.mem_iff.mp hi))) suff
  obtain ⟨zs,pr,sub'⟩ := List.exists_perm_sublist sub perm
  exact ⟨zs,sub',(total_perm _ pr).trans sz⟩

private theorem add_after (j : Nat) (xs ys : List Nat) :
    offsetCost j (xs++ys)=offsetCost j xs+offsetCost (j+xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [offsetCost]
  | cons a xs ih =>
    simp only [List.cons_append,offsetCost,ih,List.length_cons]
    rw [show j+1+xs.length=j+(xs.length+1) by omega];omega

/-- Any subset of free coins matching the residue of a more expensive
single paid coin could replace it. -/
theorem no_substitution {p f d : Nat} (hp : 1<p) (hf : 0<f) {U : List Nat}
    (w : Witness p f d U) {y j : Nat} (jlt : j<f) (used : y∈w.A.flatten)
    (less : raw p w.F<p^y) {ys : List Nat} (sub : ys.Sublist w.F)
    (match' : total (weight p f j) ys=weight p f j y) : False := by
  have ny : ys≠[] := by
    intro z;rw [z] at match'
    have pos : 0<weight p f j y := Nat.pow_pos (by omega)
    change 0=_ at match';omega
  obtain ⟨r,hr,hy⟩ := List.mem_flatten.mp used
  obtain ⟨pre,post,ar,_⟩ := List.eq_append_cons_of_mem hr
  let tail := r.erase y
  have ord : r.Perm (y::tail) := List.perm_cons_erase hy
  let new := ys++tail
  have oldv := w.best.1.1 r hr
  have nd : p^f-1∣raw p new := by
    apply (raw_dvd hp hf new).mpr
    apply (rotated_dvd hp hf jlt new).mp
    have div := (rotated_dvd hp hf jlt r).mpr ((raw_dvd hp hf r).mp oldv.2)
    rw [total_perm _ ord] at div
    change p^f-1∣weight p f j y + total (weight p f j) tail at div
    rwa [←match',←total_append] at div
  have val : packet p (p^f) new := ⟨by intro emp;cases ys with
                                       | nil => exact ny rfl
                                       | cons a as => contradiction,nd⟩
  have vr : InPool p f U (pre++new::post) := by
    constructor
    · intro a ha
      rcases (by simpa only [List.mem_append,List.mem_cons] using ha : a∈pre ∨ a=new ∨ a∈post) with h|h|h
      · exact w.best.1.1 a (ar ▸ (by simp [h]))
      · exact h ▸ val
      · exact w.best.1.1 a (ar ▸ (by simp [h]))
    · intro i
      have use := w.aBal.count_eq i
      rw [ar,List.flatten_append,List.flatten_cons,List.count_append,List.count_append,List.count_append] at use
      have eq := ord.count_eq i
      have available := sub.count_le i
      simp only [new,List.flatten_append,List.flatten_cons,List.count_append]
      simp only [List.count_cons] at eq
      omega
  have optimal := w.best.2 _ (by simp [ar]) vr
  rw [ar] at optimal
  have ordless : raw p new<raw p r := by
    have lo := sub_raw p sub
    rw [raw_perm p ord]
    change raw p (ys++tail)<p^y+raw p tail
    rw [raw_join];omega
  simp only [cost,List.map_append,List.map_cons,add_after,List.length_map,Nat.zero_add,offsetCost] at optimal
  have t := Nat.mul_lt_mul_of_pos_left ordless (show 0<pre.length+1 by omega)
  omega

private theorem coin_le {p f : Nat} (hp : 1<p) (hf : 0<f) (j a : Nat) :
    weight p f j a≤p^f-1 := by
  have le := Nat.pow_lt_pow_of_lt hp (Nat.mod_lt (a+j) hf)
  dsimp [weight];omega

theorem free_rotation {p f d : Nat} (hp : 1<p) (hf : 0<f) {U : List Nat} (w : Witness p f d U)
    (smaller : ∀V : List Nat,V.Sublist U → V.length<U.length → ¬Bad p f V d) {x y : Nat}
    (xf : x∈w.F) (yg : y∈w.G) (high : raw p w.F<p^y) :
    ∃ j, j<f ∧ weight p f j y<weight p f j x ∧
      total (weight p f j) w.F < weight p f j x + weight p f j y ∧
      total (weight p f j) w.F = total (weight p f j) w.G := by
  let P := (U.erase x).erase y
  have bad := incompatible_pair hp w smaller xf yg high
  have fails : ¬∀j,d*(p^f-1)≤total (weight p f j) P := fun h => bad ((capacity_iff hp hf d P).mpr h)
  obtain ⟨j0,hj⟩ := Classical.not_forall.mp fails
  let j := j0%f
  let val := weight p f j
  let e := p^f-1
  have jlt : j<f := Nat.mod_lt _ hf
  have fail : total val P<d*e := by
    dsimp only [val,j,e];rw [phase_mod];omega
  have notF : y∉w.F := fun ym => disjoint_free w smaller ym yg
  have useY : y∈w.A.flatten := by
    have m := w.bBal.mem_iff.mpr (List.mem_append_left _ yg)
    exact (List.mem_append.mp (w.aBal.mem_iff.mp m)).resolve_left notF
  have ym : y∈U := w.aBal.mem_iff.mpr (List.mem_append_right _ useY)
  have xm : x∈U := w.aBal.mem_iff.mpr (List.mem_append_left _ xf)
  have neq : x≠y := fun eq => notF (eq ▸ xf)
  have ym' : y∈U.erase x := by apply List.count_pos_iff.mp;rw [List.count_erase_of_ne (Ne.symm neq)];exact List.count_pos_iff.mpr ym
  have a := total_perm val (List.perm_cons_erase xm)
  have b := total_perm val (List.perm_cons_erase ym')
  change total val U=val x+total val (U.erase x) at a
  change total val (U.erase x)=val y+total val P at b
  have lower (rows : List (List Nat)) (F : List Nat) (len : rows.length=d)
      (can : ∀r∈rows,packet p (p^f) r) (bal : U.Perm (F++rows.flatten))
      {z z' : Nat} (fz : z∈F) (zip : val x+val y=val z+val z') :
      total val rows.flatten=d*e := by
    have lhs := (flatten_large hp hf rows can j).1
    rw [len] at lhs
    have bound := total_mem (g:=val) F fz
    have all := total_perm val bal;rw [total_append] at all
    have ceil : val z'≤e := coin_le hp hf j z'
    obtain ⟨k,hk⟩ := V_div hp hf 0 j (spent_div rows can)
    change total (weight p f (0+j)) rows.flatten=_ at hk
    rw [Nat.zero_add] at hk
    change total val rows.flatten=e*k at hk
    have small' : e*k<(d+1)*e := by rw [Nat.succ_mul];omega
    have kd : k≤d := by
      rw [Nat.mul_comm] at small'
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right small')
    have upper := Nat.mul_le_mul_left e kd
    rw [Nat.mul_comm e d] at upper
    exact Nat.le_antisymm (by omega) lhs
  have pa := lower w.A w.F w.aLen w.best.1.1 w.aBal xf rfl
  have pb := lower w.B w.G w.bLen w.other.1 w.bBal yg (Nat.add_comm ..)
  have fa := total_perm val w.aBal;have fb := total_perm val w.bBal
  rw [total_append,pa] at fa;rw [total_append,pb] at fb
  have eq : total val w.F=total val w.G := by omega
  have bound : total val w.F<val x+val y := by omega
  refine ⟨j,jlt,?_,bound,eq⟩
  apply Nat.lt_of_not_ge
  intro ge
  change val x≤val y at ge
  have le (i : Nat) (im : i∈w.F) : (i+j)%f≤(y+j)%f := by
    apply Nat.le_of_not_lt
    intro lt
    have hi := total_mem (g:=val) w.F im
    have gap := Nat.pow_le_pow_right (by omega : 0<p) (show (y+j)%f+1≤(i+j)%f by omega)
    rw [Nat.pow_succ] at gap
    have t := Nat.mul_le_mul_left (val y) (show 2≤p by omega)
    change val y*p≤val i at gap
    rw [Nat.mul_two] at t
    omega
  have goal := total_mem (g:=val) w.G yg
  rw [←eq] at goal
  obtain ⟨ys,sub,exact'⟩ := powers_make_target hp (fun i => (i+j)%f) w.F ((y+j)%f) le goal
  exact no_substitution hp hf w jlt useY high sub exact'

private theorem cannot_reverse {f : Nat} (hf : 0<f) (a b c j k : Nat)
    (ab : (a+j)%f<(b+j)%f) (bc : (b+j)%f<(c+j)%f)
    (cb : (c+k)%f<(b+k)%f) (ba : (b+k)%f<(a+k)%f) : False := by
  have rot (n r : Nat) : (n+r)%f=n%f+r%f ∨ (n+r)%f+f=n%f+r%f := by
    have hn := Nat.mod_lt n hf
    have hr := Nat.mod_lt r hf
    rw [Nat.add_mod]
    by_cases lower : n%f+r%f<f
    · exact Or.inl (Nat.mod_eq_of_lt lower)
    · right
      rw [Nat.mod_eq_sub_mod (by omega : f≤n%f+r%f),Nat.mod_eq_of_lt (by omega)]
      omega
  have aj := rot a j;have bj := rot b j;have cj := rot c j
  have ak := rot a k;have bk := rot b k;have ck := rot c k
  have am := Nat.mod_lt (a+j) hf;have bm := Nat.mod_lt (b+j) hf;have cm := Nat.mod_lt (c+j) hf
  have am' := Nat.mod_lt (a+k) hf;have bm' := Nat.mod_lt (b+k) hf;have cm' := Nat.mod_lt (c+k) hf
  omega

private theorem exp_lt {p i j : Nat} (hp : 1<p) (h : p^i<p^j) : i<j :=
  Nat.lt_of_not_ge (fun ge => Nat.not_lt_of_ge (Nat.pow_le_pow_right (by omega) ge) h)

/-- In a shortest counterexample, the unpaid portion of the cost optimum
consists of a single base-p digit unit. This is the crucial reduction of
Sheats, Proposition 5.1(c). -/
theorem singleton_free {p f d : Nat} (hp : 1<p) (hf : 0<f) {U : List Nat} (cap : CountBound p U)
    (w : Witness p f d U) (smaller : ∀V : List Nat,V.Sublist U → V.length<U.length → ¬Bad p f V d) :
    ∃x,w.F=[x] := by
  obtain ⟨y,yg,_,high⟩ := high_free hp cap w smaller
  cases eq : w.F with
  | nil => exact False.elim (free_nonempty hp hf cap w eq)
  | cons x rest =>
    cases rest with
    | nil => exact ⟨x,rfl⟩
    | cons z zs =>
      have xx : x∈w.F := by rw [eq];simp
      have zz : z∈w.F := by rw [eq];simp
      obtain ⟨j,_,yx,jBound,_⟩ := free_rotation hp hf w smaller xx yg high
      obtain ⟨k,_,yz,kBound,_⟩ := free_rotation hp hf w smaller zz yg high
      rw [eq] at jBound kBound
      simp only [total] at jBound kBound
      have zy : weight p f j z<weight p f j y := by omega
      have xy : weight p f k x<weight p f k y := by omega
      exact False.elim (cannot_reverse hf z y x j k (exp_lt hp zy) (exp_lt hp yx) (exp_lt hp xy) (exp_lt hp yz))

end MZV.SheatsExchange


