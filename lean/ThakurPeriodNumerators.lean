import ThakurOrdinaryNumerators
/-! Ordinary strict, inclusive, and mixed numerator data attached to
the concrete coaction. All values and finite cutoffs are the actual ones. -/
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Joint WordCuts BalancedTensor FiniteFieldAverage Carlitz
open Carlitz.Analytic OrdinaryGauge
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
local notation "V" => (C.mzv hp size)

theorem mzv_local_coinvariant {a : Nat} {E : Word} (pos : Positive (a::E))
    (es : E≠[] → Thakur.Weak.Eulerian C.A E) (hid : (C.mzv hp size).hidden (a::E)) : Thakur.Weak.Eulerian C.A (a::E) := by
  let act := fun w=>CoactionSupport.deconcat ((C.mzv hp size).grading h).tensor [] w
  apply local_coinvariant_of_coaction ((C.mzv hp size).grading h) act (fun _ _=>rfl) _ pos es hid
  intro w _ pw
  exact (C.mzv_eulerian_iff hp size h sp zr lr pw).trans ((C.mzv hp size).word_primitive_iff h (C.mzv_spans hp size sp) zr w pw)

theorem mzv_eulerian_suffix {w u t : Word} (pw : Positive w) (split : w=u++t) (ew : Thakur.Weak.Eulerian C.A w) :
    Thakur.Weak.Eulerian C.A t := by
  have pt : Positive t:=fun i hi=>pw i (split ▸ List.mem_append_right _ hi)
  exact (C.mzv_eulerian_iff hp size h sp zr lr pt).2 ((C.mzv hp size).primitive_suffix h (C.mzv_spans hp size sp) zr pw split
    ((C.mzv_eulerian_iff hp size h sp zr lr pw).1 ew))

theorem hidden_singleton_iff {a : Nat} (ha : 0<a) : (C.mzv hp size).hidden [a] ↔ C.A.elems.length-1∣a := by
  have pp : Positive [a]:=by simpa [Positive] using ha
  constructor
  · intro h0;have e:=C.mzv_local_coinvariant hp size h sp zr lr pp (fun bad=>False.elim (bad rfl)) h0
    simpa using e.1
  · intro div;exact C.mzv_hidden_suffix_of_euler hp size h sp zr lr pp (u:=[]) rfl (by simp)
      (EvenSingleton.singleton_eulerian C.one C.domain C.A hp size C.large ha div)

theorem shortest_singleton_empty {P : Word} {a : Nat} (pp : Positive P) (ha : 0<a) (short : ShortestPrefix (C.mzv hp size).hidden P [a]) :
    P=[] := by
  have pt : Positive [a]:=by simpa [Positive] using ha
  have div:=C.mzv_weak_divisibilities hp size h sp zr lr pp pt short (fun z=>False.elim (z rfl))
  exact Classical.byContradiction (fun no=>short.2 P [] (List.append_nil _).symm no
    ((C.hidden_singleton_iff hp size h sp zr lr ha).2 div.2))

/-- Rational polynomial realizations of all three cutoffs that occur in a
shortest hidden-prefix obstruction. -/
theorem mzv_mixed_numerators {P E : Word} {a : Nat} (pp : Positive P) (pt : Positive (a::E))
    (short : ShortestPrefix (C.mzv hp size).hidden P (a::E)) (es : E≠[] → Thakur.Weak.Eulerian C.A E) :
    let S:=fun d=>Thakur.Weak.inclusive C.A d P*cutoff (powerSum C.A) d E
    OrdinaryGauge.Numerator C.one C.domain C.large P.sum (fun n=>Thakur.Weak.inclusive C.A n P) ∧
    OrdinaryGauge.Numerator C.one C.domain C.large E.sum (fun n=>cutoff (powerSum C.A) n E) ∧
    OrdinaryGauge.Numerator C.one C.domain C.large (a+(P.sum+E.sum)) (degreeSum (fun d=>powerSum C.A d a*S d)) := by
  let A:=C.A
  have pe : Positive E:=fun i hi=>pt i (List.mem_cons_of_mem _ hi)
  have pN:=weak_cutoffs C.one C.domain A hp size C.large P pp (C.mzv_weak_prefix_periods hp size h sp zr lr pp pt short)
  have eN:=strict_cutoffs C.one C.domain A hp size C.large E pe (fun u t eq ne=>C.mzv_eulerian_suffix hp size h sp zr lr pe eq
    (es (fun z=>ne ((List.append_eq_nil_iff.mp (eq.symm.trans z)).2))))
  have both:=product_numerator C.one C.domain A C.large pN eN
  obtain ⟨y,lim,line⟩:=C.mzv_weak_mixed_period hp size h sp zr lr pp pt short es
  let Sn:=fun d=>Thakur.Weak.inclusive A d P*cutoff (powerSum A) d E
  have eq : (fun d=>powerSum A d a*Sn d)=(fun d=>Thakur.Weak.inclusive A d P*(powerSum A d a*cutoff (powerSum A) d E)) := by
    funext d;dsimp only [Sn];rw [←mul_assoc,mul_comm (powerSum A d a),mul_assoc]
  have l : Weak.Limit (degreeSum (fun d=>powerSum A d a*Sn d)) y:=by rw [eq];exact lim
  have per : Jets.PeriodLine A.elems.length (a+(P.sum+E.sum)) y:=by
    rw [show a+(P.sum+E.sum)=P.sum+a+E.sum by omega];exact line
  exact ⟨pN,eN,(extend C.one C.domain A hp size C.large (pt a (List.mem_cons_self ..)) both l per).1⟩

end MZV.ValueAlgebra.Context
