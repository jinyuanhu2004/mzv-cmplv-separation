import CommonBasis
/-! Weak Thakur power sums and the period identities of a shortest hidden prefix. -/
namespace MZV.Thakur.Weak
open CutoffRing WordCuts Carlitz Carlitz.Stuffle WordConvolution FiniteFieldAverage
open Carlitz.Analytic Carlitz.Analytic.Weak Joint
variable {K : Type u} [CutoffRing K]

def descending (A : Alphabet K) (N : Nat) : Word → Series K
  | [] => 1
  | a::w => degreeSum (fun n => powerSum A n a*descending A n w) (N+1)

def inclusive (A : Alphabet K) (N : Nat) (P : Word) := descending A N P.reverse

private theorem initial (A : Alphabet K) (w : Word) : descending A 0 w=1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change 0+powerSum A 0 a*descending A 0 w=1
    rw [zero_add,powerSum_zero,ih,one_mul]

theorem inclusive_initial (A : Alphabet K) (w : Word) : inclusive A 0 w=1 := initial A _

theorem inclusive_constant (A : Alphabet K) (w : Word) (pw : Positive w) (N : Nat) :
    (inclusive A N w).coeff 0=1 := by
  have atWord (u : Word) (pu : Positive u) : (descending A N u).coeff 0=1 := by
    cases u with
    | nil => rfl
    | cons a t =>
      induction N with
      | zero => rw [initial]; rfl
      | succ N ih =>
        change (descending A N (a::t)).coeff 0+(powerSum A (N+1) a*descending A (N+1) t).coeff 0=1
        rw [ih,mul_constant,powerSum_low A _ _ 0 (Nat.mul_pos (by omega) (pu a (List.mem_cons_self ..))),zero_mul,add_zero]
  exact atWord w.reverse (fun a ha => pw a (List.mem_reverse.mp ha))

private theorem sum_factor {R : Type v} [CutoffRing R] (c : R) (f : Nat→R) (N : Nat) :
    degreeSum (fun n => c*f n) N=c*degreeSum f N := by
  induction N with
  | zero => exact (mul_zero _).symm
  | succ N ih => rw [degreeSum,ih,degreeSum,mul_add]

theorem finite_weak (A : Alphabet K) (N : Nat) (P : Word) :
    WeakFinite.weak (powerSum A) (N+1) P=sign P.length*inclusive A N P := by
  have eq (w : Word) (d : Nat) : WeakFinite.revWeak (powerSum A) (d+1) w=
      sign w.length*descending A d w := by
    induction w generalizing d with
    | nil => exact (mul_one (1:Series K)).symm
    | cons a t ih =>
      simp only [WeakFinite.revWeak,List.length_cons,sign,descending]
      rw [←sum_factor]
      congr 1;funext n; rw [ih,neg_mul,neg_mul,←mul_assoc,←mul_assoc,mul_comm (powerSum A n a)]
  simpa only [WeakFinite.weak,inclusive,List.length_reverse] using eq P.reverse N

private theorem stable (A : Alphabet K)
    {j N : Nat} (hn : j<N) (w : Word) (pw : Positive w) :
    agrees j (cutoff (powerSum A) N w) (zeta A w) := by
  intro i hi;cases w with
  | nil => rfl
  | cons a t => exact zeta_coefficient_stable A t (pw a (List.mem_cons_self ..)) (by omega)

theorem weak_agrees (A : Alphabet K)
    {j N : Nat} (hn : j<N) (P : Word) (pp : Positive P) :
    agrees j (WeakFinite.weak (powerSum A) N P) (inverse (zeta A) P) := by
  rw [inverse_unique (cutoff (powerSum A) N) (WeakFinite.weak (powerSum A) N) rfl
    (WeakFinite.inverse_identity (powerSum A) N) P]
  exact inv_related _ (agrees_ring j) _ _ (stable A hn) _ pp

theorem inclusive_limit (A : Alphabet K)
    (P : Word) (pp : Positive P) :
    Limit (fun N => inclusive A N P) (sign P.length*inverse (zeta A) P) := by
  intro j
  refine ⟨j,fun N hN => ?_⟩
  have e := weak_agrees A (j:=j) (N:=N+1) (by omega) P pp
  rw [finite_weak] at e
  have out := (agrees_ring j).mul (a:=sign P.length) (b:=sign P.length) (fun _ _ => rfl) e
  rwa [←mul_assoc,sign_square,one_mul] at out

def mixedValue (A : Alphabet K) (P T : Word) : Series K :=
  cutSum (fun l r => inverse (zeta A) l*zeta A (r++T)) P

theorem mixed_agrees (A : Alphabet K)
    {j N : Nat} (hn : j<N) (P T : Word) (pp : Positive P) (pt : Positive T) :
    agrees j (WeakFinite.mixed (powerSum A) N P T) (mixedValue A P T) := by
  apply cut_related _ (agrees_ring j).add
  intro l r e
  have pl : Positive l := fun a ha => pp a (e ▸ List.mem_append_left _ ha)
  have pr : Positive (r++T) := fun a ha => (List.mem_append.mp ha).elim
    (fun hr => pp a (e ▸ List.mem_append_right _ hr)) (pt a)
  exact (agrees_ring j).mul (weak_agrees A hn _ pl) (stable A hn _ pr)

theorem mixed_limit (A : Alphabet K) {a : Nat}
    (P E : Word) (pp : Positive P) (pt : Positive (a::E)) :
    Limit (fun N => degreeSum (fun n => inclusive A n P*(powerSum A n a*cutoff (powerSum A) n E)) N)
      (sign P.length*mixedValue A P (a::E)) := by
  intro j
  refine ⟨j+1,fun N hN => ?_⟩
  have e := mixed_agrees A (j:=j) (N:=N) (by omega) P (a::E) pp pt
  rw [WeakFinite.mixed_sum] at e
  simp only [finite_weak,mul_assoc] at e
  rw [sum_factor] at e
  have out := (agrees_ring j).mul (a:=sign P.length) (b:=sign P.length) (fun _ _ => rfl) e
  rwa [←mul_assoc,sign_square,one_mul] at out

def Eulerian (A : Alphabet K) (w : Word) :=
  (A.elems.length-1)∣w.sum ∧ Geometric.RationalMultiple (zeta A w)
    (seriesPow (li A.elems.length [A.elems.length-1]) (w.sum/(A.elems.length-1)))

def PrefixPeriods (A : Alphabet K) (P : Word) := ∀ U V : Word, P=U++V → U≠[] →
  ∃ x, Limit (fun n=>inclusive A n U) x ∧ Jets.PeriodLine A.elems.length U.sum x

def MixedPeriod (A : Alphabet K) (P : Word) (a : Nat) (E : Word) := ∃ x,
  Limit (fun N=>degreeSum (fun n=>inclusive A n P*(powerSum A n a*cutoff (powerSum A) n E)) N) x ∧
    Jets.PeriodLine A.elems.length (P.sum+a+E.sum) x

theorem mixed_order (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (growth : DegreeGrowth A one hd) {a : Nat}
    {P E : Word} (pp : Positive P) (pt : Positive (a::E)) {Y : Series K}
    (lim : Limit (fun N => degreeSum (fun n => inclusive A n P*(powerSum A n a*cutoff (powerSum A) n E)) N) Y) :
    HasXOrder Y (minChainOrder (degreeOrder A one hd) (a::E)) := by
  let v := degreeOrder A one hd
  let k := minChainOrder v (a::E)
  have pe : Positive E := fun b hb => pt b (List.mem_cons_of_mem _ hb)
  have ht := cutoff_sequence_profile_with (powerSum A) v one hd E (fun s hs d => degreeOrder_spec A one hd (pe s hs) d)
    (fun s hs => growth s (pe s hs))
  let g := fun n => inclusive A n P*powerSum A n a
  let S := fun N => degreeSum (fun n => inclusive A n P*(powerSum A n a*cutoff (powerSum A) n E)) N
  have ord (n : Nat) : HasXOrder (g n) (v a n) := by
    have oz : HasXOrder (inclusive A n P) 0 := ⟨by omega,fun h => one ((inclusive_constant A P pp n).symm.trans h)⟩
    simpa only [Nat.zero_add] using hasXOrder_mul hd oz (degreeOrder_spec A one hd (pt a (List.mem_cons_self ..)) n)
  have profile := ht.stepWith g (v a) hd ord (fun d hn => growth a (pt a (List.mem_cons_self ..)) E.length d hn) (F:=S) rfl (fun d => by
      change _+(_*(_*_))=_+((_*_)*_); rw [mul_assoc])
  obtain ⟨L,hl⟩ := lim k
  let N := max L (E.length+1)
  have stable := hl N (Nat.le_max_left ..)
  have exactN := profile.after N (Nat.le_max_right ..)
  change HasXOrder Y k
  constructor
  · intro i hi; exact (stable i (Nat.le_of_lt hi)).symm.trans (exactN.1 i hi)
  · intro z; exact exactN.2 ((stable k (by omega)).trans z)

end MZV.Thakur.Weak
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage Carlitz Carlitz.Stuffle
open Carlitz.Analytic WordConvolution
variable {K : Type u} [CutoffRing K]
section
variable (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
theorem mzv_eulerian_iff {w : Word} (pw : Positive w) : Thakur.Weak.Eulerian C.A w ↔
  C.Primitive ((C.mzv hp size).descended h (C.mzv_spans hp size sp)) ((C.mzv hp size).val w) := by
  constructor
  · intro he
    exact (C.mzv hp size).period_primitive h (C.mzv_spans hp size sp) zr (C.mzv_generator_law hp size h sp zr lr)
      (C.period_of_analytic hp size _ _ _ ((C.mzv hp size).word_embedding pw) (Or.inr he))
  · intro prim
    have line := C.analytic_period hp size _ _ _ ((C.mzv hp size).word_embedding pw)
      ((C.mzv hp size).primitive_period h (C.mzv_spans hp size sp) zr (C.mzv_generator_law hp size h sp zr lr) _ ((C.mzv hp size).val_weight w) prim)
    rcases line with zero|he
    · exact False.elim ((C.mzv hp size).val_nz w (Subtype.ext (((C.mzv hp size).word_embedding pw).trans
        (congrArg (embed C.one C.domain) zero))))
    · exact he

theorem mzv_hidden_suffix_of_euler {w u t : Word} (pw : Positive w) (eq : w=u++t) (ne : t≠[])
    (ew : Thakur.Weak.Eulerian C.A w) : (C.mzv hp size).hidden t :=
  hidden_suffix_of_primitive ((C.mzv hp size).grading h) pw eq ne (((C.mzv hp size).word_primitive_iff h (C.mzv_spans hp size sp) zr _ pw).1
    ((C.mzv_eulerian_iff hp size h sp zr lr pw).1 ew))

theorem mzv_weak_prefix_periods {P T : Word} (pp : Positive P) (pt : Positive T)
    (short : ShortestPrefix (C.mzv hp size).hidden P T) : Thakur.Weak.PrefixPeriods C.A P := by
  intro U V eq _
  let gen := C.mzv_generator_law hp size h sp zr lr
  have pu : Positive U := fun i hi => pp i (eq ▸ List.mem_append_left _ hi)
  have inv := (C.mzv hp size).prefix_inverse_period h (C.mzv_spans hp size sp) zr gen U pu (fun l ⟨r,er⟩ ne =>
    (C.mzv hp size).shortest_prefix_initial_segments h (C.mzv_spans hp size sp) zr gen pp pt short (R:=r++V)
      (by rw [eq,er,List.append_assoc]) ne)
  have line := C.analytic_period hp size U.sum ((C.mzv hp size).alpha U) _ ((C.mzv hp size).alpha_embed pu) inv
  exact ⟨_,Thakur.Weak.inclusive_limit C.A U pu,Carlitz.Analytic.Weak.sign_period line U.length⟩

theorem mzv_weak_mixed_period {P E : Word} {a : Nat} (pp : Positive P) (pt : Positive (a::E))
    (short : ShortestPrefix (C.mzv hp size).hidden P (a::E))
    (es : E≠[] → Thakur.Weak.Eulerian C.A E) : Thakur.Weak.MixedPeriod C.A P a E := by
  let gen := C.mzv_generator_law hp size h sp zr lr
  have pe : Positive E := fun i hi => pt i (List.mem_cons_of_mem _ hi)
  have proper (u v : Word) (cut : a::E=u++v) (nu : u≠[]) (nv : v≠[]) : (C.mzv hp size).hidden v := by
    cases u with
    | nil => exact False.elim (nu rfl)
    | cons b u =>
      have eq := (List.cons.inj cut).2
      have ne : E≠[] := fun z => nv (List.append_eq_nil_iff.mp (eq.symm.trans z)).2
      exact C.mzv_hidden_suffix_of_euler hp size h sp zr lr pe eq nv (es ne)
  have x := (C.mzv hp size).shortest_mixed_period h (C.mzv_spans hp size sp) zr gen pp pt short proper
  have line := C.analytic_period hp size _ _ _ ((C.mzv hp size).mixed_embed pp pt) x
  have wt : P.sum+(a::E).sum=P.sum+a+E.sum := by simp [Nat.add_assoc]
  refine ⟨_,Thakur.Weak.mixed_limit C.A _ _ pp pt,?_⟩
  rw [←wt]; exact Carlitz.Analytic.Weak.sign_period line P.length

theorem mzv_weak_divisibilities {P E : Word} {a : Nat} (pp : Positive P) (pt : Positive (a::E))
    (short : ShortestPrefix (C.mzv hp size).hidden P (a::E))
    (es : E≠[] → Thakur.Weak.Eulerian C.A E) :
    (C.A.elems.length-1)∣P.sum ∧ (C.A.elems.length-1)∣a := by
  let q := C.A.elems.length
  have hq : 0<q := Nat.lt_trans (by decide) C.large
  have divP : (q-1)∣P.sum := by
    by_cases nil : P=[]
    · subst P; exact Nat.dvd_zero _
    obtain ⟨y,lim,line⟩ := C.mzv_weak_prefix_periods hp size h sp zr lr pp pt short P [] (List.append_nil _).symm nil
    rcases line with yy|good
    · obtain ⟨L,stable⟩ := lim 0
      have z := stable L (Nat.le_refl _) 0 (Nat.le_refl _)
      rw [yy,Thakur.Weak.inclusive_constant C.A P pp L] at z
      exact False.elim (C.one z)
    · exact good.1
  have divE : (q-1)∣E.sum := by
    by_cases nil : E=[]
    · subst E; exact Nat.dvd_zero _
    · exact (es nil).1
  obtain ⟨y,lim,line⟩ := C.mzv_weak_mixed_period hp size h sp zr lr pp pt short es
  have total : (q-1)∣P.sum+a+E.sum := by
    rcases line with zero|good
    · have ord := Thakur.Weak.mixed_order C.A C.one C.domain (SheatsExchange.degree_growth C.A hp size C.large C.one C.domain) pp pt lim
      exact False.elim (ord.2 (congrArg (fun s : Series K => s.coeff _) zero))
    · exact good.1
  exact ⟨divP,(Nat.dvd_add_iff_right divP).mpr ((Nat.dvd_add_iff_left divE).mpr total)⟩

end
end MZV.ValueAlgebra.Context
