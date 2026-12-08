import ThakurBinaryClassification
import ThakurWeakConverse

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Thakur.FrobeniusDescent CutoffRing WordCuts Joint

structure Obstruction {K : Type u} [CutoffRing K] (A : Alphabet K) (P : Word) (a c : Nat) : Prop where
  data : MixedDouble A P a c
  fails : ¬Weak.Eulerian A [a,c]
  prefix_weight : 0<P.sum

/-- Equal-weight replacements must preserve at least the minimum prefix length. -/
structure Minimal {K : Type u} [CutoffRing K] (A : Alphabet K) (P : Word) (a c : Nat) : Prop where
  obstruction : Obstruction A P a c
  least : ∀Q i j,Obstruction A Q i j →
    P.sum+a+c≤Q.sum+i+j ∧ (P.sum+a+c=Q.sum+i+j → P.length≤Q.length)

private theorem minimum_nat {F : Nat→Prop} (existsF : ∃i,F i) : ∃i,F i ∧ ∀j,F j → i≤j := by
  obtain ⟨n,hn⟩:=existsF
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases smaller : ∃j,j<n ∧ F j
    · obtain ⟨j,jlt,fj⟩:=smaller;exact ih j jlt fj
    · exact ⟨n,hn,fun j fj=>by apply Nat.le_of_not_gt;intro h;exact smaller ⟨j,h,fj⟩⟩

theorem least_hidden_word {F : Word→Prop} (existsF : ∃W,F W) :
    ∃W,F W ∧ ∀U,F U → W.sum≤U.sum ∧ (W.sum=U.sum → W.length≤U.length) := by
  obtain ⟨w,fw⟩:=existsF
  obtain ⟨v,⟨w,fw,ew⟩,minw⟩:=minimum_nat (F:=fun v=>∃w,F w ∧ w.sum=v) ⟨w.sum,w,fw,rfl⟩
  obtain ⟨d,⟨T,ft,et,dt⟩,mind⟩:=minimum_nat (F:=fun d=>∃w,F w ∧ w.sum=v ∧ w.length=d)
    ⟨w.length,w,fw,ew,rfl⟩
  refine ⟨T,ft,fun U fu=>⟨et ▸ minw U.sum ⟨U,fu,rfl⟩,?_⟩⟩
  intro eq;rw [dt];exact mind _ ⟨U,fu,eq.symm.trans et,rfl⟩

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CutoffRing WordCuts WordConvolution Joint
open Thakur.FrobeniusDescent ThakurVisibility ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (C : Context K) (size : C.A.elems.length=2^1)
    (h : C.Direct) (sp : C.SmallSpan)
variable (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

/-- If binary visibility fails, a minimum-weight, then minimum-length
obstruction has an Eulerian prefix at every positive cut. Its minimality
applies to arbitrary mixed-period replacements, even if they are not shortest. -/
theorem mzv_binary_minimal {W : Word} (pos : Positive W) (ne : W≠[]) (hid : (C.mzv prime_two size).hidden W)
    (bad : ¬Weak.Eulerian C.A W) :
    ∃P a c,Minimal C.A P a c ∧
      (∀U V,P=U++V → U≠[] → Weak.Eulerian C.A U ∧ DyadicFamily U) := by
  let F (w : Word):=Positive w ∧ w≠[] ∧ (C.mzv prime_two size).hidden w ∧ ¬Weak.Eulerian C.A w
  obtain ⟨X,fx,best⟩:=least_hidden_word (F:=F) ⟨W,pos,ne,hid,bad⟩
  obtain ⟨L,P,a,c,inside,short,pv,fail,data⟩:=C.mzv_binary_hidden_double_inside size h sp zr lr
    fx.1 fx.2.1 fx.2.2.1 fx.2.2.2
  have weight : X.sum=L.sum+(P.sum+(a+c)):=by rw [inside];simp only [sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  have length : X.length=L.length+(P.length+2):=by simp [inside]
  have termPos : Positive [a,c]:=by
    intro i hi;rcases List.mem_cons.mp hi with h|h
    · exact h ▸ data.head
    · exact (List.mem_singleton.mp h) ▸ data.terminal
  have prefixes {U V : Word} (su : P=U++V) (nz : U≠[]) : Weak.Eulerian C.A U ∧ DyadicFamily U:=by
    have pu : Positive U:=fun i hi=>data.positive i (su ▸ List.mem_append_left _ hi)
    have hidden:=(C.mzv prime_two size).shortest_prefix_initial_segments h (C.mzv_spans prime_two size sp) zr
      (C.mzv_generator_law prime_two size h sp zr lr) data.positive termPos short su nz
    have eu : Weak.Eulerian C.A U:=by
      apply Classical.byContradiction;intro nope
      have bound:=(best U ⟨pu,nz,hidden,nope⟩).1
      have sumP : P.sum=U.sum+V.sum:=by rw [su,sum_append]
      have :=data.head;omega
    exact ⟨eu,C.mzv_binary_family size h sp zr lr pu nz eu⟩
  refine ⟨P,a,c,⟨⟨data,fail,pv⟩,?_⟩,fun _ _ su nz=>prefixes su nz⟩
  intro Q i j d
  have tj : Positive [i,j]:=by
    intro x hx;rcases List.mem_cons.mp hx with e|e
    · exact e ▸ d.data.head
    · exact (List.mem_singleton.mp e) ▸ d.data.terminal
  have full : Positive (Q++[i,j]):=fun s hs=>(List.mem_append.mp hs).elim (d.data.positive s) (tj s)
  have cls:=C.mzv_hidden_of_weak_periods prime_two size d.data.positive tj d.data.prefixPeriods d.data.mixed
  have fe : F (Q++[i,j]):=⟨full,by simp,cls,fun eu=>d.fails (C.mzv_eulerian_suffix prime_two size h sp zr lr full rfl eu)⟩
  obtain ⟨v,l⟩:=best _ fe
  simp only [sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_append,List.length_cons,List.length_nil] at v l
  exact ⟨by omega,fun eq=>by have :=l (by omega);omega⟩

end MZV.ValueAlgebra.Context

