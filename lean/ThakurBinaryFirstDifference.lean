import ThakurBinaryMissingDigits

namespace MZV.ThakurVisibility.BinaryShape
open Packets

private theorem budget_below (es : List Nat) (i : Nat) (sort : es.Pairwise (·<·))
    (low : ∀a∈es,a<i) : raw 2 es<2^i := by
  induction es using snocInduction generalizing i with
  | nil=>exact Nat.pow_pos (by decide)
  | snoc es j ih=>
    obtain ⟨ls,_,between⟩:=List.pairwise_append.mp sort
    have b:=ih j ls (fun a ha=>between a ha j (List.mem_singleton_self _))
    have ji:=low j (List.mem_append_right _ (List.mem_singleton_self _))
    have n:=Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤i by omega)
    rw [Nat.pow_succ] at n;rw [raw_join];change raw 2 es+(2^j+0)<2^i;omega

theorem missing_unit_budget (es : List Nat) (i j : Nat) (sort : es.Pairwise (·<·))
    (low : ∀a∈es,a<i) (ji : j<i) (absent : j∉es) : raw 2 es+2^j<2^i := by
  induction es using snocInduction generalizing i with
  | nil=>change 0+2^j<2^i;rw [Nat.zero_add];exact Nat.pow_lt_pow_of_lt (by decide) ji
  | snoc es k ih=>
    obtain ⟨ls,_,between⟩:=List.pairwise_append.mp sort
    have lb:=fun a ha=>between a ha k (List.mem_singleton_self _)
    have ki:=low k (List.mem_append_right _ (List.mem_singleton_self _))
    have ne:j≠k:=by intro eq;subst j;exact absent (List.mem_append_right _ (List.mem_singleton_self _))
    by_cases less:j<k
    · have q:=ih k ls lb less (fun h=>absent (List.mem_append_left _ h))
      have n:=Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤i by omega)
      rw [Nat.pow_succ] at n;rw [raw_join];change raw 2 es+(2^k+0)+2^j<2^i;omega
    · have q:=budget_below (es++[k]) j sort (fun a ha=>(List.mem_append.mp ha).elim
        (fun h=>by have:=lb a h;omega) (fun h=>by have:=List.mem_singleton.mp h;omega))
      have n:=Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤i by omega)
      rw [Nat.pow_succ] at n;omega

theorem prefix_difference (xs ds : List Nat) (xsrt : xs.Pairwise (·<·)) (dsrt : ds.Pairwise (·<·))
    (ne : xs≠ds) :
    ∃pre j left right,xs=pre++left ∧ ds=pre++right ∧ (∀a∈pre,a<j) ∧
      ((left.head?=some j ∧ ∀a∈right,j<a) ∨ (right.head?=some j ∧ ∀a∈left,j<a)) := by
  induction xs generalizing ds with
  | nil=>cases ds with
    | nil=>exact False.elim (ne rfl)
    | cons b ds=>exact ⟨[],b,[],b::ds,rfl,rfl,by simp,Or.inr ⟨rfl,by simp⟩⟩
  | cons a xs ih=>cases ds with
    | nil=>exact ⟨[],a,a::xs,[],rfl,rfl,by simp,Or.inl ⟨rfl,by simp⟩⟩
    | cons b ds=>
      obtain ⟨al,ss⟩:=List.pairwise_cons.mp xsrt
      obtain ⟨bl,tt⟩:=List.pairwise_cons.mp dsrt
      by_cases eq:a=b
      · subst b
        obtain ⟨pre,j,u,v,x,d,lo,mark⟩:=ih ds ss tt (fun e=>ne (congrArg (a::·) e))
        have mem {ys : List Nat} (he:ys.head?=some j) : j∈ys:=by cases ys <;> simp_all
        have aj:a<j:=mark.elim (fun h=>al _ (x ▸ List.mem_append_right _ (mem h.1)))
          (fun h=>bl _ (d ▸ List.mem_append_right _ (mem h.1)))
        exact ⟨a::pre,j,u,v,congrArg (a::·) x,congrArg (a::·) d,
          fun z hz=>(List.mem_cons.mp hz).elim (fun e=>e ▸ aj) (lo _),mark⟩
      · by_cases lt:a<b
        · exact ⟨[],a,a::xs,b::ds,rfl,rfl,by simp,Or.inl ⟨rfl,fun z hz=>(List.mem_cons.mp hz).elim
            (fun e=>e ▸ lt) (fun h=>Nat.lt_trans lt (bl _ h))⟩⟩
        · have ba:b<a:=by omega
          exact ⟨[],b,a::xs,b::ds,rfl,rfl,by simp,Or.inr ⟨rfl,fun z hz=>(List.mem_cons.mp hz).elim
            (fun e=>e ▸ ba) (fun h=>Nat.lt_trans ba (al _ h))⟩⟩

theorem subset_length {xs ds : List Nat} (nd : ds.Nodup) (sub : ∀a∈ds,a∈xs) : ds.length≤xs.length := by
  induction ds generalizing xs with
  | nil=>simp
  | cons a ds ih=>
    obtain ⟨na,ns⟩:=List.nodup_cons.mp nd
    have am:=sub a (List.mem_cons_self ..)
    have q:=ih (xs:=xs.erase a) ns (fun j h=>(List.mem_erase_of_ne (show j≠a by intro e;subst j;exact na h)).mpr
      (sub j (List.mem_cons_of_mem a h)))
    rw [List.length_erase_of_mem am] at q
    have pos:=List.length_pos_iff.mpr (show xs≠[] by intro e;rw [e] at am;exact List.not_mem_nil am)
    simp;omega

/-- The first differing binary exponent has unit at most p. The proof counts the
terminal digits after observing that every unit larger than p must occur in 2^i−p. -/
theorem first_unit_bound {p i j : Nat} {xs ds pre left right : List Nat}
    (xsrt : xs.Pairwise (·<·)) (dsrt : ds.Pairwise (·<·))
    (xlo : ∀a∈xs,a<i) (dlo : ∀a∈ds,a<i) (budget : raw 2 xs+p=2^i)
    (count : xs.length<ds.length) (x : xs=pre++left) (d : ds=pre++right)
    (mark : (left.head?=some j ∧ ∀a∈right,j<a) ∨ (right.head?=some j ∧ ∀a∈left,j<a)) : 2^j≤p := by
  apply Classical.byContradiction;intro big
  have filled (a : Nat) (ja : j≤a) (ai : a<i) : a∈xs := by
    apply Classical.byContradiction;intro missing
    have m:=missing_unit_budget xs i a xsrt xlo ai missing
    have q:=Nat.pow_le_pow_right (by decide : 0<2) ja
    omega
  have incl (a : Nat) (ha:a∈ds) : a∈xs:=by
    have da:=dlo _ ha
    rw [d] at ha
    rcases List.mem_append.mp ha with m|m
    · rw [x];exact List.mem_append_left _ m
    · apply filled _ _ da
      rcases mark with h|h
      · exact Nat.le_of_lt (h.2 _ m)
      · cases right with
        | nil=>simp at m
        | cons b bs=>
          have eq:b=j:=Option.some.inj h.1
          have br:=(List.pairwise_cons.mp (List.pairwise_append.mp (d ▸ dsrt)).2.1).1
          exact (List.mem_cons.mp m).elim (fun e=>by omega) (fun ah=>by have:=br _ ah;omega)
  exact Nat.not_le_of_lt count (subset_length (dsrt.imp (fun h=>Nat.ne_of_lt h)) incl)

end MZV.ThakurVisibility.BinaryShape
