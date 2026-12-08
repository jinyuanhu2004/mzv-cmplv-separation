import CoactionConcrete
import FiniteFieldAverage

namespace MZV.CoactionSupport

open CutoffRing WordCuts
variable {X : Type u} {hidden : Word → Prop}

private theorem append_sum (a b : Word) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons k a ih => simp [ih,Nat.add_assoc]

/-- Projecting at the weight of a specified left word gives its *actual*
tensor with its suffix, including at either endpoint. -/
theorem projected_cut [Zero X] [Add X] (G : Grading X hidden) (a l t : Word)
    (pl : Positive l) (pt : Positive t) :
    G.proj (a++l).sum (deconcat G.tensor a (l++t)) = G.tensor (a++l) t := by
  induction l generalizing a with
  | nil =>
    simp only [List.append_nil,List.nil_append]
    cases t with
    | nil => exact G.own _ _
    | cons b t =>
      have hb := pt b (List.mem_cons_self ..)
      rw [deconcat,G.proj_add,G.own,below G (a++[b]) t a.sum (by rw [append_sum];simp;omega),G.add_zero]
  | cons b l ih =>
    have hb := pl b (List.mem_cons_self ..)
    have hl : Positive l := fun s hs => pl s (List.mem_cons_of_mem b hs)
    have join : (a++[b])++l=a++(b::l) := by simp [List.append_assoc]
    simp only [List.cons_append]
    rw [deconcat,G.proj_add,G.other _ a _ (by rw [append_sum,List.sum_cons];omega),G.zero_add,←join]
    exact ih _ hl

/-- All interior cuts of a word with hidden proper tails vanish after
a chosen preceding index. This retains both boundary terms. -/
theorem two_boundaries [Zero X] [Add X] (G : Grading X hidden) (v : Word) {i : Word}
    (ni : i≠[]) (tails : ∀ l t, i=l++t → l≠[] → t≠[] → hidden t) :
    deconcat G.tensor v i = G.tensor v i+G.tensor (v++i) [] := by
  have finalOnly (w t : Word) (z : ∀ l r, t=l++r → r≠[] → hidden r) :
      deconcat G.tensor w t=G.tensor (w++t) [] := by
    induction t generalizing w with
    | nil => simp [deconcat]
    | cons a t ih =>
      rw [deconcat,(G.tensor_zero _ _).mpr (z [] (a::t) rfl (by simp)),G.zero_add,ih]
      · simp [List.append_assoc]
      · intro l r e h; exact z (a::l) r (congrArg (List.cons a) e) h
  cases i with
  | nil => exact False.elim (ni rfl)
  | cons a i =>
    rw [deconcat,finalOnly]
    · simp [List.append_assoc]
    · intro l r e ne; exact tails (a::l) r (congrArg (List.cons a) e) (by simp) ne

private theorem subtract_sum [CutoffRing X] (a b c d : X) (h : a=c) : (a+b)-(c+d)=b-d := by
  subst c
  simpa only [sub_eq_add_neg,FiniteFieldAverage.negneg,add_comm a b,add_comm a d] using FiniteFieldAverage.sub_sub b d (-a)

/-- Common-prefix coinvariance. Equality after the original prefix U is
projected at every earlier cut, so the same scalar controls every residual
difference. The transport premise says equality of two right factors after
tensoring with a nonzero left factor can be tested with every other left factor. -/
theorem residual_coinvariance_of_cancel [Zero X] [Add X] [Sub X]
    (cancel : ∀ a b d : X, (a+b)-(a+d)=b-d) (G : Grading X hidden)
    (act : X → X) (additive : ∀ x y, act (x+y)=act x+act y)
    (graded : ∀ k x, G.proj k (act x)=act (G.proj k x))
    (transport : ∀ l v s t, G.tensor l s=act (G.tensor l t) → G.tensor v s=act (G.tensor v t))
    (U I J : Word) (pu : Positive U) (pi : Positive I) (pj : Positive J)
    (ni : I≠[]) (nj : J≠[])
    (ti : ∀ l t, I=l++t → l≠[] → t≠[] → hidden t)
    (tj : ∀ l t, J=l++t → l≠[] → t≠[] → hidden t)
    (rel : deconcat G.tensor [] (U++I)=act (deconcat G.tensor [] (U++J)))
    (L V : Word) (uv : U=L++V) :
    deconcat G.tensor [] (V++I)-act (deconcat G.tensor [] (V++J)) =
      G.tensor (V++I) []-act (G.tensor (V++J) []) := by
  have posAppend (x y : Word) (px : Positive x) (py : Positive y) : Positive (x++y) := by
    intro a ha; exact (List.mem_append.mp ha).elim (px a) (py a)
  have shared (l v w : Word) (split : U=l++v) :
      G.tensor w (v++I)=act (G.tensor w (v++J)) := by
    have pl : Positive l := fun s h => pu s (split ▸ List.mem_append_left v h)
    have pv : Positive v := fun s h => pu s (split ▸ List.mem_append_right l h)
    have h := congrArg (G.proj l.sum) rel
    rw [split,List.append_assoc,List.append_assoc,graded] at h
    have left := projected_cut G [] l (v++I) pl (posAppend v I pv pi)
    have right := projected_cut G [] l (v++J) pl (posAppend v J pv pj)
    simp only [List.nil_append] at left right
    exact transport l w _ _ (left.symm.trans (h.trans (congrArg act right)))
  have go (v w l : Word) (split : U=l++v) :
      deconcat G.tensor w (v++I)-act (deconcat G.tensor w (v++J)) =
      G.tensor (w++(v++I)) []-act (G.tensor (w++(v++J)) []) := by
    induction v generalizing w l with
    | nil =>
      simp only [List.nil_append]
      rw [two_boundaries G w ni ti,two_boundaries G w nj tj,additive]
      have eqs := shared l [] w split
      simp only [List.nil_append] at eqs
      rw [eqs,cancel]
    | cons a v ih =>
      have sp : U=(l++[a])++v := by simpa [List.append_assoc] using split
      simp only [List.cons_append,deconcat,additive]
      have step := shared l (a::v) w split
      simp only [List.cons_append] at step
      rw [step,cancel]
      simpa [List.append_assoc] using ih (w++[a]) (l++[a]) sp
  simpa only [List.nil_append] using go V [] L uv

theorem residual_coinvariance [CutoffRing X] (G : Grading X hidden)
    (act : X → X) (additive : ∀ x y, act (x+y)=act x+act y)
    (graded : ∀ k x, G.proj k (act x)=act (G.proj k x))
    (transport : ∀ l v s t, G.tensor l s=act (G.tensor l t) → G.tensor v s=act (G.tensor v t))
    (U I J : Word) (pu : Positive U) (pi : Positive I) (pj : Positive J)
    (ni : I≠[]) (nj : J≠[])
    (ti : ∀ l t, I=l++t → l≠[] → t≠[] → hidden t)
    (tj : ∀ l t, J=l++t → l≠[] → t≠[] → hidden t)
    (rel : deconcat G.tensor [] (U++I)=act (deconcat G.tensor [] (U++J)))
    (L V : Word) (uv : U=L++V) :
    deconcat G.tensor [] (V++I)-act (deconcat G.tensor [] (V++J)) =
      G.tensor (V++I) []-act (G.tensor (V++J) []) :=
  residual_coinvariance_of_cancel (fun a b d => subtract_sum a b a d rfl) G act additive graded
    transport U I J pu pi pj ni nj ti tj rel L V uv

end MZV.CoactionSupport
