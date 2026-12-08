import WeakSeries
import WeakCoinvariant

namespace MZV.Carlitz.Analytic.Weak
open Thakur WordCuts Joint CutoffRing FiniteFieldAverage
variable {K : Type u} [CutoffRing K]

theorem sign_period {q w : Nat} {F : Series K} (h : Jets.PeriodLine q w F) (n : Nat) :
    Jets.PeriodLine q w (sign n*F) := by
  induction n with
  | zero => simpa only [sign,one_mul] using h
  | succ n ih =>
    rw [sign,neg_mul]
    rcases ih with e|⟨dw,D,P,d,b,bd,bp,d0,eq⟩
    · exact Or.inl (by rw [e,neg_zero])
    · exact Or.inr ⟨dw,D,-P,d,b,bd,(fun i hi => (congrArg Neg.neg (bp i hi)).trans neg_zero),d0,
        (mul_neg ..).trans ((congrArg Neg.neg eq).trans (neg_mul ..).symm)⟩

/-- The mixed sum has the same staircase order as its strict tail because
each inclusive weak prefix factor has constant coefficient one. -/
theorem mixed_order {q a : Nat} (hq : 0<q) (one : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    {P E : Word} (pp : Positive P) (pt : Positive (a::E)) {Y : Series K}
    (lim : Limit (fun N => degreeSum (fun n => inclusive q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) N) Y) :
    HasXOrder Y (minChainOrder (fun a d => ellDegree q d*a) (a::E)) := by
  let v := fun a d => ellDegree q d*a
  let k := minChainOrder v (a::E)
  have pe : Positive E := fun b hb => pt b (List.mem_cons_of_mem _ hb)
  have ht := cutoff_sequence_profile_with (degreeFactor q) v one hd E (fun _ _ d => degreeFactor_order one hd q d _)
    (fun a ha _ _ h => Nat.mul_lt_mul_of_pos_right (ellDegree_lt hq h) (pe a ha))
  let g := fun n => inclusive (K:=K) q n P*degreeFactor q n a
  let S := fun N => degreeSum (fun n => inclusive (K:=K) q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) N
  have ord (n : Nat) : HasXOrder (g n) (v a n) := by
    have oz : HasXOrder (inclusive (K:=K) q n P) 0 := ⟨by omega,fun h => one ((inclusive_constant hq one hd P pp n).symm.trans h)⟩
    simpa only [Nat.zero_add] using hasXOrder_mul hd oz (degreeFactor_order one hd q n a)
  have profile := ht.stepWith g (v a) hd ord (fun d hn => Nat.mul_lt_mul_of_pos_right (ellDegree_lt hq hn)
    (pt a (List.mem_cons_self ..))) (F:=S) rfl (fun d => by
      change _+(_*(_*_))=_+((_*_)*_); rw [mul_assoc])
  obtain ⟨L,hl⟩ := lim k
  let N := max L (E.length+1)
  have stable := hl N (Nat.le_max_left ..)
  have exactN := profile.after N (Nat.le_max_right ..)
  change HasXOrder Y k
  constructor
  · intro i hi; exact (stable i (Nat.le_of_lt hi)).symm.trans (exactN.1 i hi)
  · intro z; exact exactN.2 ((stable k (by omega)).trans z)

end MZV.Carlitz.Analytic.Weak

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage Carlitz Carlitz.Stuffle
open Carlitz.Analytic Carlitz.Analytic.Weak WordConvolution
variable {K : Type u} [CutoffRing K] {C : Context K} {e : Evaluation K}

namespace Indexed
variable (V : C.Indexed e)

private theorem embed_relation :
    RingRelation (fun z : C.Z => fun F : Series K => z.val=embed C.one C.domain F) where
  zero := rfl
  one := rfl
  neg := by
    intro x y ex; change opp C.domain x.val=embed C.one C.domain (-y)
    rw [ex];rfl
  add := by
    intro x a y b ex ey; change plus C.domain x.val y.val=_
    rw [ex,ey,add_embed]
  mul := by
    intro x a y b ex ey; change times C.domain x.val y.val=_
    rw [ex,ey,mul_embed]

theorem alpha_embed {P : Word} (pp : Positive P) :
    (V.alpha P).val=embed C.one C.domain (inverse e P) :=
  inv_related _ (embed_relation (C:=C)) V.val e (fun _ pos => V.word_embedding pos) P pp

theorem mixed_embed {P T : Word} (pp : Positive P) (pt : Positive T) :
    (V.mixed P T).val=embed C.one C.domain (cutSum (fun l r => inverse e l*e (r++T)) P) := by
  let b := embed_relation (C:=C)
  apply cut_related (fun z : C.Z => fun F : Series K => z.val=embed C.one C.domain F) b.add P (fun l r => V.alpha l*V.val (r++T)) (fun l r => inverse e l*e (r++T))
  intro l r sp
  have pl : Positive l := fun i hi => pp i (sp ▸ List.mem_append_left _ hi)
  have pr : Positive (r++T) := fun i hi => (List.mem_append.mp hi).elim
    (fun hr => pp i (sp ▸ List.mem_append_right _ hr)) (pt i)
  exact b.mul (V.alpha_embed pl) (V.word_embedding pr)

end Indexed

section
variable (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (spans : C.carlitz.spans) (rel : C.carlitz.preserves h)
include hp size h spans rel

theorem weak_prefix_periods {P T : Word} (pp : Positive P) (pt : Positive T)
    (short : ShortestPrefix C.carlitz.hidden P T) : PrefixPeriods K C.A.elems.length P := by
  intro U V eq _
  let gen := C.carlitz_generator_law hp size h spans rel
  have pu : Positive U := fun i hi => pp i (eq ▸ List.mem_append_left _ hi)
  have inv := C.carlitz.prefix_inverse_period h spans rel gen U pu (fun l ⟨r,er⟩ ne =>
    C.carlitz.shortest_prefix_initial_segments h spans rel gen pp pt short (R:=r++V)
      (by rw [eq,er,List.append_assoc]) ne)
  have line := C.analytic_period hp size U.sum (C.carlitz.alpha U) _ (C.carlitz.alpha_embed pu) inv
  exact ⟨_,inclusive_limit (Nat.lt_trans (by decide) C.large) C.one C.domain U pu,sign_period line U.length⟩

theorem weak_mixed_period {P E : Word} {a : Nat} (pp : Positive P) (pt : Positive (a::E))
    (short : ShortestPrefix C.carlitz.hidden P (a::E))
    (es : E≠[] → Geometric.Eulerian K C.A.elems.length E) : MixedPeriod K C.A.elems.length P a E := by
  let gen := C.carlitz_generator_law hp size h spans rel
  have pe : Positive E := fun i hi => pt i (List.mem_cons_of_mem _ hi)
  have proper (u v : Word) (cut : a::E=u++v) (nu : u≠[]) (nv : v≠[]) : C.carlitz.hidden v := by
    cases u with
    | nil => exact False.elim (nu rfl)
    | cons b u =>
      have eq := (List.cons.inj cut).2
      have ne : E≠[] := fun z => nv (List.append_eq_nil_iff.mp (eq.symm.trans z)).2
      exact C.carlitz_hidden_suffix_of_euler hp size h spans rel gen pe eq nv (es ne)
  have x := C.carlitz.shortest_mixed_period h spans rel gen pp pt short proper
  have line := C.analytic_period hp size _ _ _ (C.carlitz.mixed_embed pp pt) x
  have wt : P.sum+(a::E).sum=P.sum+a+E.sum := by simp [Nat.add_assoc]
  refine ⟨_,mixed_limit (Nat.lt_trans (by decide) C.large) C.one C.domain _ _ pp pt,?_⟩
  rw [←wt]; exact sign_period line P.length

theorem weak_divisibilities {P E : Word} {a : Nat} (pp : Positive P) (pt : Positive (a::E))
    (short : ShortestPrefix C.carlitz.hidden P (a::E))
    (es : E≠[] → Geometric.Eulerian K C.A.elems.length E) :
    (C.A.elems.length-1)∣P.sum ∧ (C.A.elems.length-1)∣a := by
  let q := C.A.elems.length
  have hq : 0<q := Nat.lt_trans (by decide) C.large
  have divP : (q-1)∣P.sum := by
    by_cases nil : P=[]
    · subst P; exact Nat.dvd_zero _
    obtain ⟨y,lim,line⟩ := C.weak_prefix_periods hp size h spans rel pp pt short P [] (List.append_nil _).symm nil
    rcases line with yy|good
    · obtain ⟨L,stable⟩ := lim 0
      have z := stable L (Nat.le_refl _) 0 (Nat.le_refl _)
      rw [yy,inclusive_constant hq C.one C.domain P pp L] at z
      exact False.elim (C.one z)
    · exact good.1
  have divE : (q-1)∣E.sum := by
    by_cases nil : E=[]
    · subst E; exact Nat.dvd_zero _
    · exact (es nil).1
  obtain ⟨y,lim,line⟩ := C.weak_mixed_period hp size h spans rel pp pt short es
  have total : (q-1)∣P.sum+a+E.sum := by
    rcases line with zero|good
    · have ord := mixed_order hq C.one C.domain pp pt lim
      exact False.elim (ord.2 (congrArg (fun s : Series K => s.coeff _) zero))
    · exact good.1
  exact ⟨divP,(Nat.dvd_add_iff_right divP).mpr ((Nat.dvd_add_iff_left divE).mpr total)⟩

end
end MZV.ValueAlgebra.Context
