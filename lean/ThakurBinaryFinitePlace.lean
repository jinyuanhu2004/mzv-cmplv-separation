import ThakurBinaryResidueField

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K]

structure Place (K : Type u) [CutoffRing K] (k : Nat) where
  R : Type u
  [ring : CutoffRing R]
  constants : ScalarMap K R
  α : R
  nontrivial : (1:R)≠0
  characteristic : (1:R)+1=0
  fixed : powK α (2^k)=α
  lower : ∀i,0<i→i<k→HasUnitInverse (factor α i)

attribute [instance] Place.ring

def map_comp {R S T : Type u} [CutoffRing R] [CutoffRing S] [CutoffRing T]
    (g : ScalarMap S T) (f : ScalarMap R S) : ScalarMap R T where
  cast x:=g.cast (f.cast x)
  zero:=by rw [f.zero,g.zero]
  one:=by rw [f.one,g.one]
  add _ _:=by rw [f.add,g.add]
  mul _ _:=by rw [f.mul,g.mul]

theorem twice {R : Type u} [CutoffRing R] (ch : (1:R)+1=0) (a : R) : a+a=0 := by
  simpa only [add_mul,one_mul,zero_mul] using congrArg (·*a) ch

theorem binary_frobenius {R : Type u} [CutoffRing R] (ch : (1:R)+1=0) : Frobenius R 2 := by
  refine ⟨by decide,fun x y=>?_⟩
  simp only [powK,mul_one]
  rw [add_mul,mul_add,mul_add,mul_comm y x,add_assoc,←add_assoc (x*y),twice ch,zero_add]

theorem iter_frobenius {R : Type u} [CutoffRing R] (fr : Frobenius R 2) {j : Nat} (p : 0<j) :
    Frobenius R (2^j) := by
  refine ⟨by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide : 1<2) p,?_⟩
  intro x y
  induction j with
  | zero=>simp only [Nat.pow_zero,powK,mul_one]
  | succ j ih=>
    cases j with
    | zero=>exact fr.add x y
    | succ j=>
      rw [Nat.pow_succ,←pow_iters,←pow_iters,←pow_iters,ih (by omega),fr.add]

/-- A nonzero coefficient ring supporting specialization at degree k.
The construction uses two principal quotients, so it needs no existence
theorem for finite fields or irreducible polynomials. -/
noncomputable def finite_place (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    (size : A.elems.length=2) (k : Nat) (pk : 2≤k) : Place K k := by
  let Z:Poly K:=Polynomial.Z
  let H:=factor Z k
  let F:=quotientMap H
  let t:=F.cast Z
  let D:=initialProduct t (k-1)
  let C:=2^k
  let G:=quotientMap (corner D C)
  let K₀:=map_comp F Polynomial.consts
  let K₁:=map_comp G K₀
  have ch:=characteristic_of_prime_power A one hd BinaryShape.prime_two (f:=1) (by simpa using size)
  have ck : (1:K)+1=0:=by
    simpa only [PacketCoefficients.natScalar,zero_add] using ch.vanishes
  have cq : (1:PrincipalQuotient.Mod H)+1=0:=by
    rw [←K₀.one,←K₀.add,ck,K₀.zero]
  have cs : (1:PrincipalQuotient.Mod (corner D C))+1=0:=by
    rw [←K₁.one,←K₁.add,ck,K₁.zero]
  have fc:=binary_frobenius cq
  have fp : powK t C=t:=by
    have root:=PrincipalQuotient.proj_generator H
    change F.cast (factor Z k)=0 at root
    rw [map_factor] at root
    change powK t C+t=0 at root
    exact (neg_unique root).trans (neg_unique (twice cq t)).symm
  have dl:=low_product_survives one hd k pk
  have dn : D≠0:=all_product_survives (fun j pj=>iter_frobenius fc pj) pk fp dl
  have ord : 1<C:=by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide : 1<2) (by omega : 0<k)
  refine ⟨PrincipalQuotient.Mod (corner D C),K₁,G.cast t,corner_nontrivial ord
    (fixed_product t (iter_frobenius fc (by omega : 0<k)) fp (k-1)) dn,cs,?_,?_⟩
  · exact (G.pow t C).symm.trans (congrArg G.cast fp)
  · exact all_lower_units t pk

end MZV.ThakurVisibility.BinaryPrime
