import ThakurLargerFamilies

namespace MZV.Thakur.FrobeniusDescent
open Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
variable {K : Type u} [CutoffRing K]

theorem strict_family (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (rigid : NodeRigidity A p) {W : Word} (pos : Positive W) (ne : W≠[])
    (all : ∀U T : Word,W=U++T → T≠[] → Weak.Eulerian A T) :
    LargerFamily p A.elems.length W := by
  cases W with
  | nil=>contradiction
  | cons a E=>
    have full:=all [] _ rfl ne
    by_cases empty : E=[]
    · subst E
      have dv:=full.1
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at dv
      obtain ⟨n,eq⟩:=dv;rw [eq];exact .singleton n
    obtain ⟨I,c,split⟩:=snoc_of_nonempty empty
    subst E
    have ec:=all (a::I) [c] rfl (by simp)
    have div:=ec.1
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at div
    obtain ⟨t,ct⟩:=div
    subst c
    have hi : 1<A.elems.length:=by omega
    have ends:=ThakurGauss.strict_endpoints A one hd hp size hi
      (ThakurGauss.origin_endpoint one hd A hp size hi) (a::I) t pos all
    rw [size] at ends
    have sh:=ThakurVisibility.terminal_shape A one hd hp size (size ▸ hq) (a::I) (by simp) 0 ends
    have proper (b : Nat) (T : Word) (cut : (a::I)++[(p^(f+1)-1)*t]=b::T)
        (U J : Word) (eq : T=U++J) (nz : J≠[]) : Weak.Eulerian A J:=by
      rw [←size] at cut
      apply all (b::U) J _ nz
      rw [eq] at cut;exact cut
    have red:=reduce_shape A one hd hp size hq sh proper
    rw [←size] at red
    exact family_from_shape A one hd hp size hq rigid red pos ec full

theorem no_positive_prefix_double (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (rigid : NodeRigidity A p) : ¬PositivePrefixDouble A p := by
  rintro ⟨P,b,k,delta,pv,pd,small,even,data⟩
  have zero:=(perturbed_double_parameters A one hd hp size hq rigid P b k delta pd small even data).1
  omega

end MZV.Thakur.FrobeniusDescent

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^(f+1)) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

theorem mzv_larger_visibility_of_nodes (hq : 2<C.A.elems.length) (rigid : NodeRigidity C.A p)
    {W : Word} (pos : Positive W) (ne : W≠[]) :
    (C.mzv hp size).hidden W ↔ Weak.Eulerian C.A W := by
  constructor
  · intro hid;apply Classical.byContradiction;intro bad
    exact no_positive_prefix_double C.A C.one C.domain hp size hq rigid
      (C.mzv_hidden_double hp size h sp zr lr hq pos ne hid bad)
  · exact C.mzv_hidden_suffix_of_euler hp size h sp zr lr pos (u:=[]) rfl ne

theorem mzv_larger_family_of_nodes (hq : 2<C.A.elems.length) (rigid : NodeRigidity C.A p)
    {W : Word} (pos : Positive W) (ne : W≠[]) (eu : Weak.Eulerian C.A W) :
    LargerFamily p C.A.elems.length W := by
  apply strict_family C.A C.one C.domain hp size hq rigid pos ne
  intro U T split _
  exact C.mzv_eulerian_suffix hp size h sp zr lr pos split eu

end MZV.ValueAlgebra.Context

