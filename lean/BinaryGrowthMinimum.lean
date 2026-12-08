import BinaryGrowthExpansion

namespace MZV.BinaryGrowth

/-- The least-cost assignment, padded by zero to length m. -/
def greedy (d : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => d :: greedy (d-1) m

def triangular : Nat → Nat | 0 => 0 | d+1 => (d+1)+triangular d

private theorem sum_erase (ls : List Nat) (k : Nat) (hk : k∈ls) :
    k+(ls.erase k).sum=ls.sum := by
  induction ls with
  | nil => simp at hk
  | cons x ls ih =>
    by_cases he : x=k
    · subst x; simp
    · rw [List.erase_cons_tail (by simpa using he), List.sum_cons, List.sum_cons]
      have hr := ih ((List.mem_cons.mp hk).resolve_left (Ne.symm he))
      omega

/-- Each of the required labels occurs at least once. -/
theorem cover_bounds {d : Nat} {ls : List Nat} (h : Covers d ls) :
    d ≤ ls.length ∧ triangular d ≤ ls.sum := by
  induction d generalizing ls with
  | zero => simp [triangular]
  | succ d ih =>
    have hd := h (d+1) (by omega) (by omega)
    have hl : Covers d (ls.erase (d+1)) := fun i hi hid =>
      (List.mem_erase_of_ne (by omega)).mpr (h _ hi (by omega))
    obtain ⟨len,sm⟩ := ih hl
    rw [List.length_erase_of_mem hd] at len
    have nz := List.length_pos_iff.mpr (show ls≠[] by intro x; simp [x] at hd)
    have hs := sum_erase ls _ hd
    simp only [triangular]
    omega

theorem greedy_mem_configs (d m : Nat) : greedy d m ∈ configs d m := by
  apply (mem_configs ..).2
  induction m generalizing d with
  | zero => simp [greedy]
  | succ m ih =>
    obtain ⟨l,b⟩ := ih (d-1)
    exact ⟨by simp [greedy,l],fun i hi => (List.mem_cons.mp hi).elim
      (fun he => by omega) (fun hh => Nat.le_trans (b i hh) (Nat.sub_le _ _))⟩

theorem greedy_covers {d m : Nat} (h : d≤m) : Covers d (greedy d m) := by
  induction m generalizing d with
  | zero => intro i hi hil; omega
  | succ m ih =>
    intro i hi hil
    by_cases he : i=d
    · simp [greedy,he]
    · exact List.mem_cons_of_mem _ (ih (d:=d-1) (by omega) i hi (by omega))

private theorem greedy_sum {d m : Nat} (h : d≤m) : (greedy d m).sum=triangular d := by
  induction m generalizing d with
  | zero =>
    have hd : d=0 := by omega
    simp [hd,greedy,triangular]
  | succ m ih =>
    cases d with
    | zero => simpa [greedy,triangular] using ih (d:=0) (by omega)
    | succ d => simp [greedy,triangular, ih (d:=d) (by omega)]

/-- Remove the first chosen label, lowering higher labels by one. -/
def dropLabel (l i : Nat) : Nat := if i=l then 0 else if i<l then i else i-1

theorem drop_le (l i : Nat) : dropLabel l i≤i := by
  unfold dropLabel
  split
  · omega
  · split <;> omega

theorem cover_drop {d l : Nat} {ls : List Nat} (h : Covers (d+1) (l::ls)) :
    Covers d (ls.map (dropLabel l)) := by
  intro i hi hid
  by_cases less : i<l
  · have mem := (List.mem_cons.mp (h i hi (by omega))).resolve_left (by omega)
    exact List.mem_map.mpr ⟨i,mem,by simp [dropLabel,less,Nat.ne_of_lt less]⟩
  · have mem := (List.mem_cons.mp (h (i+1) (by omega) (by omega))).resolve_left (by omega)
    exact List.mem_map.mpr ⟨i+1,mem,by simp [dropLabel,show i+1≠l by omega,show ¬i+1<l by omega]⟩

private theorem weight_shift (w : Nat) (ws ls : List Nat) (h : ls.length=ws.length)
    (hw : ∀ v∈ws, w≤v) :
    cost ws ls = w*ls.sum + cost (ws.map (·-w)) ls := by
  induction ws generalizing ls with
  | nil => cases ls <;> simp_all [cost]
  | cons v vs ih =>
    cases ls with
    | nil => simp at h
    | cons l ls =>
      have hh := ih ls (by simpa using h) (fun x hx => hw x (by simp [hx]))
      have hv := hw v (by simp)
      have eqm : v*l=w*l+(v-w)*l := by rw [←Nat.add_mul,show w+(v-w)=v by omega]
      simp only [cost,List.map_cons,List.sum_cons,Nat.mul_add,hh]
      omega

private theorem cost_drop (l : Nat) (ws ls : List Nat) (h : ls.length=ws.length)
    (hp : ∀ w∈ws, 0<w) :
    cost ws (ls.map (dropLabel l)) ≤ cost ws ls ∧
    (cost ws (ls.map (dropLabel l)) = cost ws ls → ∀ i∈ls, dropLabel l i=i) := by
  induction ws generalizing ls with
  | nil => cases ls <;> simp_all [cost]
  | cons w ws ih =>
    cases ls with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨b,f⟩ := ih xs (by simpa using h) (fun t ht => hp t (by simp [ht]))
      have hw := hp w (by simp)
      have le := drop_le l x
      have bound := Nat.mul_le_mul_left w le
      simp only [List.map_cons,cost]
      refine ⟨by omega,?_⟩
      intro eq i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · apply Nat.eq_of_mul_eq_mul_left hw
        omega
      · exact f (by omega) _ hm

private theorem all_zero {ls : List Nat} (h : ∀ j∈ls, j≤0) : ls=greedy 0 ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have hh := h a (by simp)
    have hr := ih (fun j hj => h j (by simp [hj]))
    simp only [List.length_cons,greedy,Nat.zero_sub]
    rw [show a=0 by omega]
    exact congrArg (List.cons 0) hr

private theorem assignment_min (d : Nat) (ws ls : List Nat) (pw : ∀ w∈ws, 0<w)
    (inc : ws.Pairwise (·<·)) (len : ls.length=ws.length) (limit : ∀ i∈ls, i≤d)
    (cover : Covers d ls) :
    cost ws (greedy d ws.length) ≤ cost ws ls ∧
    (cost ws (greedy d ws.length) = cost ws ls → ls=greedy d ws.length) := by
  induction d generalizing ws ls with
  | zero =>
    have hh := all_zero limit
    rw [len] at hh
    rw [hh]
    simp
  | succ d ih =>
    cases ws with
    | nil =>
      have := (cover_bounds cover).1
      have he : ls.length=0 := len
      omega
    | cons w ws =>
      cases ls with
      | nil => simp at len
      | cons l ls =>
        obtain ⟨ltw,iw⟩ := List.pairwise_cons.mp inc
        have hl : ls.length=ws.length := by simpa using len
        have ll := limit l (by simp)
        let ts := ws.map (·-w)
        let xs := ls.map (dropLabel l)
        have tl : ts.length=ws.length := by simp [ts]
        have px : ∀ t∈ts, 0<t := by
          intro t ht
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
          have := ltw v hv
          omega
        have ix : ts.Pairwise (·<·) := List.pairwise_map.mpr
          (iw.imp_of_mem (fun hx hy hxy => by
            have h₁ := ltw _ hx
            have h₂ := ltw _ hy
            omega))
        have lx : xs.length=ts.length := by simp [xs,ts,hl]
        have xl : ∀ i∈xs, i≤d := by
          intro i hi
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
          have := limit v (List.mem_cons_of_mem _ hv)
          unfold dropLabel
          split <;> (first | omega | split <;> omega)
        obtain ⟨base,unique⟩ := ih ts xs px ix lx xl (cover_drop cover)
        rw [tl] at base unique
        obtain ⟨small,fixed⟩ := cost_drop l ts ls (by omega) px
        have ss := cover_bounds cover
        have enough : d+1≤(w::ws).length := by omega
        have gl := (mem_configs d ws.length _).mp (greedy_mem_configs d ws.length)
        have es := greedy_sum enough
        have sg : (d+1)+(greedy d ws.length).sum ≤ l+ls.sum := by
          simpa only [←es,List.length_cons,greedy,Nat.succ_sub_one,List.sum_cons] using ss.2
        have wm := Nat.mul_le_mul_left w sg
        have ev : ∀ v∈ws, w≤v := fun v hv => Nat.le_of_lt (ltw v hv)
        have a := weight_shift w ws ls hl ev
        have b := weight_shift w ws (greedy d ws.length) gl.1 ev
        change cost ws ls=w*ls.sum+cost ts ls at a
        change cost ws _=w*_+cost ts _ at b
        rw [Nat.mul_add w (d+1) _,Nat.mul_add w l _] at wm
        change cost ts (greedy d ws.length)≤cost ts xs at base
        change cost ts xs≤cost ts ls at small
        simp only [List.length_cons,greedy,Nat.succ_sub_one,cost]
        refine ⟨by omega, ?_⟩
        intro eq
        have ub : cost ts (greedy d ws.length)=cost ts xs := by omega
        have uf : cost ts xs=cost ts ls := by omega
        have fix := fixed uf
        have ld : l=d+1 := by
          apply Classical.byContradiction
          intro hn
          have mem := (List.mem_cons.mp (cover (d+1) (by omega) (by omega))).resolve_left (by omega)
          have fd := fix (d+1) mem
          simp [dropLabel,show d+1≠l by omega,show ¬d+1<l by omega] at fd
        have xx : xs=ls := by
          change ls.map (dropLabel l)=ls
          simpa using (List.map_congr_left (f:=dropLabel l) (g:=id) fix)
        rw [ld,←xx,unique ub]

/-- Each covering assignment has at least the greedy cost. Equality forces
the complete assignment, including the zero labels after the first d. -/
theorem cost_greedy_min {d : Nat} {ws ls : List Nat} (pw : ∀ w∈ws, 0<w)
    (inc : ws.Pairwise (·<·)) (config : ls∈configs d ws.length) (cover : Covers d ls) :
    cost ws (greedy d ws.length) ≤ cost ws ls ∧
    (cost ws (greedy d ws.length) = cost ws ls → ls=greedy d ws.length) := by
  obtain ⟨h,l⟩ := (mem_configs ..).1 config
  exact assignment_min d ws ls pw inc h l cover

theorem cost_greedy_mono (ws : List Nat) {d e : Nat} (h : d≤e) :
    cost ws (greedy d ws.length) ≤ cost ws (greedy e ws.length) := by
  induction ws generalizing d e with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have hr := ih (show d-1≤e-1 by omega)
    have := Nat.mul_le_mul_left w h
    change w*d+_≤w*e+_
    omega

end MZV.BinaryGrowth

