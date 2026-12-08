import ThakurLargerResidualPairs
import ThakurEvenHeadCriterion
namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical ThakurGauss CutoffRing Joint WordCuts FieldMoments
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
  (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
local notation "q₀" => C.A.elems.length
include hp size h sp zr lr

/-- For a field of even order larger than two, the only additional
one-letter assertion in the joint separation theorem is the upper
bound for the corrected second-chart Taylor multiplicity. -/
theorem joint_larger_even_of_second_head (even:p=2) (large:2<q₀)
    (head:SecondHeadLaw C.one C.domain C.A C.large 2):
    Separation (zeta C.A) ∧ Separation (li (K:=K) q₀) := by
  subst p
  apply C.joint_larger_of_singleton_comparison hp size h sp zr lr large
  intro P W a b n pn _ fam len d
  have dir : Ordered (zeta C.A) (P++[a+1,(q₀-1)*n]) (P++(b+1)::W):=by
    rcases d.link.2.2.2.2 with fw|⟨val,nz,eq⟩
    · exact fw
    · exact scaled_reverse C.one C.domain C.A C.large nz eq
  obtain ⟨lam,nz,rel⟩:=dir
  cases fam with
  | singleton i=>simp at len
  | canonical i k r=>
    let B:=q₀^(k+1)*2^i
    have big:1<q₀^(k+1):=Nat.lt_of_lt_of_le C.large (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega:0<q₀) (show 1≤k+1 by omega))
    have gap:2^i<B:=by change 2^i<q₀^(k+1)*2^i;simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (by decide:0<2) (n:=i))
    cases r with
    | zero=>
      have reg:=canonical_regular C.one C.domain C.A hp size C.large ⟨i,rfl⟩ k 0 rfl gap
      have rt:=canonical_terminal_factor C.one C.domain C.A hp size C.large ⟨i,rfl⟩ k 1 rfl gap
      exact C.even_regular_of_head_law hp size h sp zr lr head reg rt n a b pn large P d.pref lam nz d.weight rel
    | succ r=>
      obtain ⟨c,nc,per⟩:=d.forward
      have wt:=d.weight;simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at wt per
      exact singleton_canonical_gap C.one C.domain C.A hp size C.large ⟨i,rfl⟩ k r a b rfl gap pn large c nc wt per P d.link
  | diagonal i=>
    exact C.even_diagonal_of_head_law hp size h sp zr lr head i n a b pn large P d.pref lam nz d.weight rel
  | exceptional i j=>
    have reg:=exceptional_regular C.one C.domain C.A hp size C.large i j
    have rt:=exceptional_terminal_factor C.one C.domain C.A hp size C.large i j
    dsimp only at rt
    rw [show q₀*(q₀^(j+2)*2^i)=(q₀^(j+2)*2^i)*q₀^1 by rw [Nat.pow_one,Nat.mul_comm]] at rt
    exact C.even_regular_of_head_law hp size h sp zr lr head reg rt n a b pn large P d.pref lam nz d.weight rel

/-- Joint separation in every field of order above two, with the
one-letter analytic estimate needed only in characteristic two. -/
theorem joint_larger_of_second_head (large:2<q₀)
    (even_head:p=2→SecondHeadLaw C.one C.domain C.A C.large 2):
    Separation (zeta C.A) ∧ Separation (li (K:=K) q₀):=by
  by_cases even:p=2
  · exact C.joint_larger_even_of_second_head hp size h sp zr lr even large (even_head even)
  · exact C.joint_odd_characteristic hp size h sp zr lr (by have:=hp.1;omega)
end MZV.ValueAlgebra.Context
