import ConcreteCoaction
import CarlitzAnalyticJets
import CarlitzMomentSeries

namespace MZV.ValueAlgebra
open Thakur CutoffRing Joint WordCuts Carlitz Carlitz.Analytic
variable {K : Type u} [CutoffRing K]

private def dropSeries (v : Nat) (F : Series K) : Series K := ⟨fun n => F.coeff (v+n)⟩

private theorem recover_shift {v : Nat} {F : Series K} (low : ∀ n<v, F.coeff n=0) :
    X v*dropSeries v F=F := by
  apply Series.ext; funext n; rw [Xcoeff]
  by_cases le : v≤n
  · rw [if_pos le]; change F.coeff (v+(n-v))=F.coeff n; congr 1; omega
  · rw [if_neg le,low n (by omega)]

private theorem drop_bounded {v m : Nat} {F : Series K} (h : Bounded F m) :
    Bounded (dropSeries v F) m := fun n hn => h (v+n) (by omega)

private theorem normalized_relation (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) {U V F G : Series K} (nu : V≠0) (g : G.coeff 0≠0)
    (hu : Polynomial U) (hv : Polynomial V) (eq : V*F=U*G) :
    Geometric.RationalMultiple F G := by
  obtain ⟨n,v0⟩ := exists_hasXOrder nu
  have uLow (i : Nat) (hi : i<n) : U.coeff i=0 := by
    by_cases zu : U=0
    · rw [zu]; rfl
    obtain ⟨m,mu⟩ := exists_hasXOrder zu
    have og : HasXOrder G 0 := ⟨by omega,g⟩
    have order := hasXOrder_mul hd mu og
    simp only [Nat.add_zero] at order
    have mn : n≤m := by
      apply Nat.le_of_not_gt
      intro hm
      apply order.2
      rw [←eq,Carlitz.mul_coeff_zero_of_left (fun j hj => v0.1 j (by omega))]
    exact mu.1 i (by omega)
  have reduced : dropSeries n V*F=dropSeries n U*G := by
    have e : X n*(dropSeries n V*F)=X n*(dropSeries n U*G) := by
      rw [←mul_assoc,recover_shift v0.1,←mul_assoc,recover_shift uLow,eq]
    apply Series.ext; funext i
    have h := congrArg (fun s : Series K => s.coeff (n+i)) e
    change (X n*(dropSeries n V*F)).coeff _=(X n*(dropSeries n U*G)).coeff _ at h
    simpa [Xcoeff,Nat.add_sub_cancel_left] using h
  let c := FieldMoments.powK (V.coeff n) (A.elems.length-2)
  have inv : c*V.coeff n=1 := by
    rw [mul_comm]; change FieldMoments.powK (V.coeff n) ((A.elems.length-2)+1)=1
    rw [show A.elems.length-2+1=A.elems.length-1 by omega]
    exact FieldMoments.fermat A hOne hd v0.2
  have mono : Bounded (monomial 0 c) 0 := fun _ h => if_neg (by omega)
  obtain ⟨d,bd⟩ := hv
  obtain ⟨p,bp⟩ := hu
  refine ⟨monomial 0 c*dropSeries n V,monomial 0 c*dropSeries n U,0+d,0+p,
    bounded_mul mono (drop_bounded bd),bounded_mul mono (drop_bounded bp),?_,?_⟩
  · rw [mul_constant]; exact inv
  · rw [mul_assoc,mul_assoc,reduced]

/-- A rational multiple in the actual value algebra gives exactly the
normalized denominator used in the analytic first chart. -/
theorem rational_multiple_from_ambient (A : Alphabet K) (hOne : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (F G : Series K) (g : G.coeff 0≠0) (r : Ambient K hd)
    (rat : IsRational hd r) (eq : embed hOne hd F=times hd r (embed hOne hd G)) :
    Geometric.RationalMultiple F G := by
  obtain ⟨u,v,nv,hu,hv,rfl⟩ := rat
  have e := Quotient.exact eq
  change F*(v*1)=(u*G)*1 at e
  simp only [mul_one] at e
  exact normalized_relation A hOne hd hq nv g hu hv ((mul_comm ..).trans e)

theorem rational_multiple_to_ambient (hOne : (1:K)≠0) (hd : DomainLaw K)
    (F G : Series K) (rel : Geometric.RationalMultiple F G) :
    ∃ r : Ambient K hd, IsRational hd r ∧ embed hOne hd F=times hd r (embed hOne hd G) := by
  obtain ⟨D,P,d,p,hD,hP,c,eq⟩ := rel
  have nz : D≠0 := by
    intro z
    exact hOne (c.symm.trans (congrArg (fun s : Series K => s.coeff 0) z))
  refine ⟨frac hd P D nz,⟨P,D,nz,⟨p,hP⟩,⟨d,hD⟩,rfl⟩,?_⟩
  apply Quotient.sound
  change F*(D*1)=(P*G)*1
  simp only [mul_one]
  exact (mul_comm ..).trans eq

theorem embedded_pow (hOne : (1:K)≠0) (hd : DomainLaw K) (U : Series K) (k : Nat) :
    embed hOne hd (seriesPow U k)=@FieldMoments.powK _ (ambientRing hOne hd) (embed hOne hd U) k := by
  letI := ambientRing hOne hd
  induction k with
  | zero => rfl
  | succ k ih => rw [seriesPow,←mul_embed,FieldMoments.powK,ih]; rfl

theorem generator_li (C : Context K) {p f : Nat} (hp : FieldMoments.PrimeBase p)
    (size : C.A.elems.length=p^f) :
    (zetaGenerator C.A C.one C.domain C.large).val=
      embed C.one C.domain (li C.A.elems.length [C.A.elems.length-1]) := by
  change embed C.one C.domain (zeta C.A [C.A.elems.length-1])=_
  apply congrArg
  apply zeta_eq_li_of_degreeFactors
  intro a ha d
  obtain rfl := List.mem_singleton.mp ha
  exact CarlitzSubspace.actual_small_power C.A C.one C.domain hp size C.large d _ (by have := C.large;omega) (by omega)

end MZV.ValueAlgebra
