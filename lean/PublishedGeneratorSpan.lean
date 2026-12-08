import PublishedSmallSpan
import PublishedWordProducts

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts Carlitz Carlitz.Stuffle FiniteFieldAverage GradedPieces
variable {K:Type u} [CutoffRing K] (C:Context K)

private def combination (n:Nat) (x:C.Z) :=
  ∃s:Indexed.Letters C,(∀t∈s,t.2.val.sum=n ∧ C.Small t.2.val) ∧ C.carlitz.value s=x

/-- Spanning assertion for individual positive-weight words. This is the
consequence of Corollary 3.7 of Chang, Chen and Mishiba used below. -/
def WordsInSmallSpan (E:Evaluation K) :=
  ∀w:Word,Positive w → w≠[] →
    ∃s:Indexed.Letters C,(∀t∈s,t.2.val.sum=w.sum ∧ C.Small t.2.val) ∧
      (C.carlitz.value s).val=embed C.one C.domain (E w)

private theorem combination_zero (n:Nat) : combination C n 0:=⟨[],by simp,rfl⟩

private theorem combination_rat (x:C.Z) (hr:C.rat x) : combination C 0 x:=by
  refine ⟨[(⟨x,hr⟩,⟨[],by simp [Positive]⟩)],?_,?_⟩
  · intro t ht;obtain rfl:=List.mem_singleton.mp ht;exact ⟨rfl,by simp [Small]⟩
  · change x*C.carlitz.val []+0=x
    rw [show C.carlitz.val []=1 from C.carlitz.empty,mul_one,add_zero]

private theorem combination_add {n:Nat} {x y:C.Z} (hx:combination C n x) (hy:combination C n y) :
    combination C n (x+y):=by
  obtain ⟨s,ss,rfl⟩:=hx;obtain ⟨t,st,rfl⟩:=hy
  refine ⟨s++t,fun a ha=>(List.mem_append.mp ha).elim (ss a) (st a),?_⟩
  clear ss st
  induction s with
  | nil=>exact (zero_add _).symm
  | cons a s ih=>obtain ⟨r,w⟩:=a;simp only [List.cons_append,Indexed.value,ih,add_assoc]

private theorem combination_scale {n:Nat} {x:C.Z} (r:C.Z) (hr:C.rat r) (hx:combination C n x) :
    combination C n (r*x):=by
  obtain ⟨s,h,rfl⟩:=hx
  let sc (z: {r:C.Z // C.rat r} × {w:Word // Positive w}) : {r:C.Z // C.rat r} × {w:Word // Positive w} :=
    (⟨r*z.1.val,C.scalar_field.mul hr z.1.property⟩,z.2)
  refine ⟨s.map sc,?_,?_⟩
  · intro t ht;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht;exact h z hz
  · clear h
    induction s with
    | nil=>exact (mul_zero _).symm
    | cons a s ih=>
      obtain ⟨u,w⟩:=a
      change (r*u.val)*C.carlitz.val w.val+C.carlitz.value (s.map sc)=r*(u.val*C.carlitz.val w.val+C.carlitz.value s)
      rw [ih,mul_add,mul_assoc]

private theorem extend_linear {n m:Nat} (F:C.Z→C.Z) (fz:F 0=0)
    (fa:∀x y,F (x+y)=F x+F y) (fr:∀r x,F (r*x)=r*F x)
    (fw:∀w:Word,Positive w→w.sum=n→combination C m (F (C.carlitz.val w)))
    {z:C.Z} (hz:combination C n z) : combination C m (F z):=by
  obtain ⟨s,hs,rfl⟩:=hz
  induction s with
  | nil=>change combination C m (F 0);rw [fz];exact combination_zero C _
  | cons a s ih=>
    obtain ⟨r,w⟩:=a
    rw [Indexed.value,fa,fr]
    exact combination_add C (combination_scale C r.val r.property (fw w.val w.property (hs _ (List.mem_cons_self ..)).1))
      (ih (fun t ht=>hs t (List.mem_cons_of_mem _ ht)))

private theorem li_word (liSpan:C.WordsInSmallSpan (li C.A.elems.length)) (w:Word) (pw:Positive w) :
    combination C w.sum (C.carlitz.val w):=by
  by_cases empty:w=[]
  · subst w;rw [show C.carlitz.val []=1 from C.carlitz.empty];exact combination_rat C 1 C.scalar_field.one
  obtain ⟨s,ss,ev⟩:=liSpan w pw empty
  exact ⟨s,ss,Subtype.ext (ev.trans (C.carlitz.word_embedding pw).symm)⟩

private theorem two_words (liSpan:C.WordsInSmallSpan (li C.A.elems.length))
    (u v:Word) (pu:Positive u) (pv:Positive v) :
    combination C (u.sum+v.sum) (C.carlitz.val u*C.carlitz.val v):=by
  obtain ⟨l,hl,prod⟩:=full_li_product (Nat.lt_trans (by decide) C.large) C.one C.domain u v pu pv
  have collect (s:List Word) (typed:∀w∈s,Positive w ∧ w.sum=u.sum+v.sum):
      combination C (u.sum+v.sum) (summap C.carlitz.val s) ∧
      (summap C.carlitz.val s).val=embed C.one C.domain (summap (li C.A.elems.length) s):=by
    induction s with
    | nil=>exact ⟨combination_zero C _,rfl⟩
    | cons w s ih=>
      obtain ⟨hw,wt⟩:=typed w (List.mem_cons_self ..)
      obtain ⟨span,eq⟩:=ih (fun z hz=>typed z (List.mem_cons_of_mem _ hz))
      refine ⟨combination_add C (wt ▸ li_word C liSpan w hw) span,?_⟩
      change plus C.domain (C.carlitz.val w).val (summap C.carlitz.val s).val=embed _ _ (_+_)
      rw [eq,C.carlitz.word_embedding hw,add_embed]
  obtain ⟨span,eq⟩:=collect l hl
  have value:C.carlitz.val u*C.carlitz.val v=summap C.carlitz.val l:=by
    apply Subtype.ext
    change times C.domain (C.carlitz.val u).val (C.carlitz.val v).val=_
    rw [C.carlitz.word_embedding pu,C.carlitz.word_embedding pv,mul_embed,prod,eq]
  exact value ▸ span

private theorem combination_mul (liSpan:C.WordsInSmallSpan (li C.A.elems.length))
    {n m:Nat} {x y:C.Z} (hx:combination C n x) (hy:combination C m y) : combination C (n+m) (x*y):=by
  apply extend_linear C (·*y) (zero_mul _) (fun _ _=>add_mul ..) (fun _ _=>mul_assoc ..) _ hx
  intro u pu su
  let a:=C.carlitz.val u
  apply extend_linear C (a*·) (mul_zero _) (fun _ _=>mul_add ..) (fun r z=>by change a*(r*z)=r*(a*z);rw [←mul_assoc,mul_comm a r,mul_assoc]) _ hy
  intro v pv sv
  rw [←su,←sv];exact two_words C liSpan u v pu pv

/-- The individual-word versions of the published spanning statement already
imply spanning on every homogeneous expression in both evaluations. -/
theorem weightwiseSmallSpan_of_words (zSpan:C.WordsInSmallSpan (zeta C.A))
    (liSpan:C.WordsInSmallSpan (li C.A.elems.length)) : C.WeightwiseSmallSpan := by
  have all {n:Nat} {v:Ambient K C.domain} (hv:Weight C.A C.one C.domain n v) :
      ∃x:C.Z,x.val=v ∧ combination C n x:=by
    induction hv with
    | zero n=>exact ⟨0,rfl,combination_zero C _⟩
    | rational nv hu hv=>
      let z:C.Z:=⟨_,rational_mem C.A C.domain hu hv nv⟩
      exact ⟨z,rfl,combination_rat C z ⟨_,_,nv,hu,hv,rfl⟩⟩
    | mz w pw=>
      by_cases e:w=[]
      · subst w;exact ⟨1,rfl,combination_rat C 1 C.scalar_field.one⟩
      obtain ⟨s,hs,eq⟩:=zSpan w pw e
      exact ⟨C.carlitz.value s,eq,s,hs,rfl⟩
    | cm w pw=>exact ⟨C.carlitz.val w,C.carlitz.word_embedding pw,li_word C liSpan w pw⟩
    | add _ _ hx hy=>
      obtain ⟨x,rfl,sx⟩:=hx;obtain ⟨y,rfl,sy⟩:=hy
      exact ⟨x+y,rfl,combination_add C sx sy⟩
    | neg _ hx=>
      obtain ⟨x,rfl,sx⟩:=hx
      have s:=combination_scale C (-1) (C.scalar_field.neg C.scalar_field.one) sx
      rw [neg_mul,one_mul] at s
      exact ⟨-x,rfl,s⟩
    | mul _ _ hx hy=>
      obtain ⟨x,rfl,sx⟩:=hx;obtain ⟨y,rfl,sy⟩:=hy
      exact ⟨x*y,rfl,combination_mul C liSpan sx sy⟩
  intro n _ x hx
  obtain ⟨z,eq,s⟩:=all hx
  exact (Subtype.ext eq : z=x) ▸ s

theorem smallSpan_of_words (zSpan:C.WordsInSmallSpan (zeta C.A))
    (liSpan:C.WordsInSmallSpan (li C.A.elems.length)) : C.SmallSpan :=
  C.smallSpan_of_weightwise (C.weightwiseSmallSpan_of_words zSpan liSpan)

end MZV.ValueAlgebra.Context
