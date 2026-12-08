import SheatsCyclic
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

theorem cycle_unique {p f : Nat} (hp : 1<p) (hf : 0<f) (U T n : Nat → Nat)
    (loopU : U f=U 0) (loopT : T f=T 0)
    (stepU : ∀j,j<f → p*U j=U (j+1)+(p^f-1)*n j)
    (stepT : ∀j,j<f → p*T j=T (j+1)+(p^f-1)*n j) :
    ∀j,j≤f → U j=T j := by
  have invariant (j : Nat) (le : j≤f) : p^j*U 0+T j=p^j*T 0+U j := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      have e := congrArg (p*·) (ih (by omega))
      simp only [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ'] at e
      rw [stepU j (by omega),stepT j (by omega)] at e
      change p^j.succ*U 0+T (j+1)=p^j.succ*T 0+U (j+1)
      omega
  have e := invariant f (Nat.le_refl _)
  rw [loopU,loopT] at e
  have pe : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  have exp : p^f=(p^f-1)+1 := by omega
  rw [exp,Nat.succ_mul,Nat.succ_mul] at e
  have same : U 0=T 0 := Nat.eq_of_mul_eq_mul_left (show 0<p^f-1 by omega) (by omega)
  intro j le
  have h := invariant j le;rw [same] at h;omega

/-- Split off one packet using the cyclic height coordinates. The
complement retains at least m−1 packets' worth in every rotation. -/
theorem split_height {p f : Nat} (hp : 1<p) (hf : 0<f) (xs : List Nat)
    (dx : p^f-1∣raw p xs) (m : Nat) (hm : 0<m)
    (enough : ∀j,m*(p^f-1)≤total (weight p f j) xs) :
    ∃ ys zs, xs.Perm (ys++zs) ∧ packet p (p^f) ys ∧ p^f-1∣raw p zs ∧
      ∀j,(m-1)*(p^f-1)≤total (weight p f j) zs := by
  let e := p^f-1
  have qgt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  have ep : 0<e := by dsimp [e];omega
  obtain ⟨s,_,minphase⟩ := least_phase p hf xs
  let T := fun j => V p f s xs j/e
  have scale (j : Nat) : e*T j=V p f s xs j :=
    Nat.mul_div_cancel' (V_div hp hf s j dx)
  let M := T 0
  have tiny : m≤M := by
    apply Nat.le_of_mul_le_mul_left _ ep
    change e*m≤e*T 0
    rw [scale,Nat.mul_comm];simpa [V,e] using enough s
  have cap (j : Nat) : M≤T j := by
    apply Nat.le_of_mul_le_mul_left _ ep
    change e*T 0≤e*T j
    rw [scale,scale];simpa [V] using minphase (s+j)
  have hm' : 0<M := by omega
  let B := layer p M T
  let C := fun j => p*B j-B (j+1)
  have diff (j : Nat) (hj : j<f) : p*T j = T (j+1)+(xs.map (key f s)).count j := by
    apply Nat.eq_of_mul_eq_mul_left ep
    rw [Nat.mul_add,←Nat.mul_assoc e p,Nat.mul_comm e p, Nat.mul_assoc,scale,scale]
    exact V_step hp hf s j hj xs
  have fit (j : Nat) (hj : j<f) : C j≤(xs.map (key f s)).count j := by
    have low := layer_difference hp hm' T cap j
    rw [diff j hj] at low
    exact (by dsimp [C,B];omega)
  let ys := chooseUnits (key f s) C xs
  have count (j : Nat) (hj : j<f) : (ys.map (key f s)).count j=C j := by
    dsimp only [ys];rw [choose_count,Nat.min_eq_left (fit j hj)]
  have Tloop : T f=T 0 := by
    apply Nat.eq_of_mul_eq_mul_left ep
    rw [scale,scale];simpa using periodic p f s 0 xs
  have Bloop : B f=B 0 := by
    have b := layer_bounds hp hm' T cap f
    rw [Tloop] at b
    change B f=1
    change 0<B f ∧ B f+(M-1)≤M at b
    omega
  have recur (j : Nat) : p*(e*B j)=e*B (j+1)+(p^f-1)*C j := by
    have small : B (j+1)≤p*B j := Nat.min_le_left .. 
    rw [←Nat.mul_assoc,Nat.mul_comm p e,Nat.mul_assoc,←Nat.mul_add]
    congr 1;dsimp only [C];omega
  have eq (j : Nat) (hj : j≤f) : V p f s ys j=e*B j := by
    apply cycle_unique hp hf (V p f s ys) (fun j => e*B j) C ?_ ?_ ?_ (fun i _ => recur i) j hj
    · simpa using periodic p f s 0 ys
    · exact congrArg (e*·) Bloop
    · intro i hi;rw [←count i hi];exact V_step hp hf s i hi ys
  obtain ⟨zs,perm⟩ := (choose_sub (key f s) C xs).exists_perm_append
  have unit : total (weight p f s) ys=e := by simpa [V,B,layer] using eq 0 (Nat.zero_le f)
  have ny : ys≠[] := by intro z;simp [z,total] at unit;omega
  have dy : p^f-1∣raw p ys := by
    apply (raw_dvd hp hf ys).mpr
    apply (rotated_dvd hp hf (Nat.mod_lt s hf) ys).mp
    rw [phase_mod,unit];exact Nat.dvd_refl _
  have rh := raw_perm p perm
  rw [raw_join] at rh
  have dz : p^f-1∣raw p zs := (Nat.dvd_add_iff_right dy).mpr (rh ▸ dx)
  refine ⟨ys,zs,perm,⟨ny,dy⟩,dz,?_⟩
  intro j
  let i := ((j%f)+f-(s%f))%f
  have imod : (s+i)%f=j%f := by
    have u := Nat.mod_lt s hf
    have v := Nat.mod_lt j hf
    dsimp only [i]
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,show s%f+(j%f+f-s%f)=j%f+f by omega,Nat.add_mod_right,Nat.mod_mod]
  have samePhase (ws : List Nat) : V p f s ws i=total (weight p f j) ws := by
    unfold V
    rw [←phase_mod p f (s+i),imod,phase_mod]
  rw [←samePhase zs]
  have all : V p f s xs i=V p f s ys i+V p f s zs i := by
    exact (total_perm _ perm).trans (total_append ..)
  have hl := (layer_bounds hp hm' T cap i).2
  have le : e*(B i+(m-1))≤e*T i := Nat.mul_le_mul_left _ (by change B i+(M-1)≤T i at hl;omega)
  rw [Nat.mul_add,scale,all,eq i (Nat.le_of_lt (Nat.mod_lt _ hf))] at le
  change (m-1)*e ≤ _
  rw [Nat.mul_comm];omega

/-- The integer-coordinate part of Sheats's height criterion
(Proposition 4.3): a q-even pool can be partitioned into m nonempty
q-even pieces whenever each of its cyclic sums reaches m(q−1). -/
theorem partition_height {p f : Nat} (hp : 1<p) (hf : 0<f) (m : Nat) (hm : 0<m) (xs : List Nat)
    (div : p^f-1∣raw p xs) (enough : ∀ j,m*(p^f-1)≤total (weight p f j) xs) :
    ∃ rows : List (List Nat), rows.length=m ∧ (∀r∈rows,packet p (p^f) r) ∧ rows.flatten.Perm xs := by
  cases m with
  | zero => omega
  | succ m =>
    by_cases z : m=0
    · subst m
      have ne : xs≠[] := by
        intro e; have h := enough 0
        have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
        simp [e,total] at h;omega
      exact ⟨[xs],rfl,by simpa using (show packet p (p^f) xs from ⟨ne,div⟩),by simp⟩
    · obtain ⟨ys,zs,perm,v,dz,b⟩ := split_height hp hf xs div (m+1) hm enough
      obtain ⟨rs,rl,vr,pr⟩ := partition_height hp hf m (by omega) zs dz (by simpa using b)
      exact ⟨ys::rs,by simp [rl],by
        intro a ha;exact (List.mem_cons.mp ha).elim (fun e => e ▸ v) (vr a),
        (pr.append_left ys).trans perm.symm⟩
termination_by m

private theorem row_lower {p f : Nat} (hp : 1<p) (hf : 0<f) (r : List Nat) (v : packet p (p^f) r)
    (j : Nat) : p^f-1≤total (weight p f j) r := by
  exact Nat.le_of_dvd (total_pos hp j v.1) (by simpa [V] using V_div hp hf 0 j v.2)

theorem flatten_large {p f : Nat} (hp : 1<p) (hf : 0<f) (rows : List (List Nat))
    (good : ∀r∈rows,packet p (p^f) r) (j : Nat) :
    rows.length*(p^f-1)≤total (weight p f j) rows.flatten ∧
      (total (weight p f j) rows.flatten=rows.length*(p^f-1) →
        ∀r∈rows,total (weight p f j) r=p^f-1) := by
  induction rows with
  | nil => simp [total]
  | cons a rows ih =>
    obtain ⟨h1,h2⟩ := ih (fun r hr => good r (by simp [hr]))
    have ha := row_lower hp hf a (good a (by simp)) j
    simp only [List.length_cons,Nat.succ_mul,List.flatten_cons,total_append]
    refine ⟨by omega,?_⟩
    intro eq r mem
    exact (List.mem_cons.mp mem).elim (fun e => e ▸ (by omega)) (h2 (by omega) r)

theorem shared_unit_rotation {p f N : Nat} (hp : 1<p) (hf : 0<f) (rows : List (List Nat))
    (opt : Optimal p f N rows) :
    ∃j, j<f ∧ ∀r∈rows,total (weight p f j) r=p^f-1 := by
  obtain ⟨j,hj,minimal⟩ := least_phase p hf rows.flatten
  have base := flatten_large hp hf rows opt.1.1 j
  apply Exists.intro j
  refine ⟨hj,base.2 ?_⟩
  apply Nat.le_antisymm _ base.1
  apply Nat.le_of_not_lt
  intro strict
  have div : p^f-1∣raw p rows.flatten := by
    have all (rs : List (List Nat)) (hs : ∀r∈rs,packet p (p^f) r) : p^f-1∣raw p rs.flatten := by
      induction rs with
      | nil => exact Nat.dvd_zero _
      | cons a rs ih =>
        rw [List.flatten_cons,raw_join];exact Nat.dvd_add (hs a (by simp)).2 (ih (fun r hr => hs r (by simp [hr])))
    exact all rows opt.1.1
  obtain ⟨k,hk⟩ := V_div hp hf 0 j div
  change total (weight p f (0+j)) rows.flatten=_ at hk
  rw [Nat.zero_add] at hk
  have enough (i : Nat) : (rows.length+1)*(p^f-1)≤total (weight p f i) rows.flatten := by
    apply Nat.le_trans _ (minimal i)
    rw [hk] at strict ⊢
    rw [Nat.mul_comm (p^f-1) k] at strict ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right strict)
  obtain ⟨rs,rl,rg,rp⟩ := partition_height hp hf (rows.length+1) (by omega) rows.flatten div enough
  exact no_refinement hp hf rows opt rs rg rp rl

end MZV.SheatsExchange
