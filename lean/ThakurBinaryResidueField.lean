import ThakurBinarySpecialization

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace
open CarlitzCanonical.Polynomial (Poly)
variable {R : Type u} [CutoffRing R]
private local instance : Std.Associative (fun a b : R=>a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : R=>a*b) := ⟨mul_comm⟩

def FactorOf (a b : R) := ∃z,b=a*z
def HasUnitInverse (a : R) := ∃z,a*z=1

theorem take_factor {a b c : R} (h : FactorOf a b) (g : FactorOf b c) : FactorOf a c := by
  obtain ⟨s,rfl⟩:=h;obtain ⟨t,rfl⟩:=g;exact ⟨s*t,mul_assoc ..⟩

theorem product_factor (a : R) {i n : Nat} (lo : 0<i) (hi : i≤n) :
    FactorOf (factor a i) (initialProduct a n) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases eq : i=n+1
    · subst i;exact ⟨_,mul_comm ..⟩
    · exact take_factor (ih (by omega)) ⟨_,rfl⟩

theorem fixed_product (a : R) {k : Nat} (fr : Frobenius R (2^k)) (fixed : powK a (2^k)=a) (n : Nat) :
    powK (initialProduct a n) (2^k)=initialProduct a n := by
  induction n with
  | zero=>exact pow_one_base _
  | succ n ih=>
    rw [initialProduct,pow_mul,ih,factor,fr.add,pow_swap a (2^(n+1)) (2^k),fixed]

private theorem power_nonzero {t : R} {C : Nat} (order : 1<C) (fixed : powK t C=t) (nz : t≠0)
    (n : Nat) (pos : 0<n) : powK t n≠0 := by
  cases n with
  | zero=>omega
  | succ n=>
    induction n with
    | zero=>simpa only [powK,mul_one] using nz
    | succ n ih=>
      intro z
      have le : n+2≤C*(n+1):=Nat.le_trans (by omega : n+2≤2*(n+1)) (Nat.mul_le_mul_right (n+1) order)
      have hi : powK t (C*(n+1))=0:=by
        rw [←Nat.add_sub_of_le le,FieldMoments.pow_add,z,zero_mul]
      rw [←pow_iters,fixed] at hi
      exact ih (by omega) hi

/-- Multiplication by every lower bracket remains nonzero simultaneously.
The identity [k−i]=[i]^(2^(k−i)) at a fixed point gives the half-degree bound. -/
theorem all_product_survives {a : R} {k : Nat} (fk : ∀j,0<j→Frobenius R (2^j)) (pk : 2≤k)
    (fixed : powK a (2^k)=a) (nz : initialProduct a (k/2)≠0) : initialProduct a (k-1)≠0 := by
  let D:=initialProduct a (k/2)
  have div {i : Nat} (lo : 0<i) (hi : i<k) : FactorOf (factor a i) D:=by
    by_cases half : i≤k/2
    · exact product_factor a lo half
    let j:=k-i
    have jpos : 0<j:=by dsimp[j];omega
    have jle : j≤k/2:=by dsimp[j];omega
    have sum : i+j=k:=by dsimp[j];omega
    have swap : powK (factor a i) (2^j)=factor a j:=by
      rw [factor,(fk j jpos).add,pow_iters,←Nat.pow_add,sum,fixed,factor,add_comm]
    apply take_factor _ (product_factor a jpos jle)
    have ep : 0<2^j:=Nat.pow_pos (by decide)
    refine ⟨powK (factor a i) (2^j-1),?_⟩
    rw [←swap,←show 2^j-1+1=2^j by omega];rfl
  have joint (n : Nat) (le : n<k) : FactorOf (initialProduct a n) (powK D n):=by
    induction n with
    | zero=>exact ⟨1,(mul_one _).symm⟩
    | succ n ih=>
      obtain ⟨u,ue⟩:=ih (by omega)
      obtain ⟨v,ve⟩:=div (i:=n+1) (by omega) le
      refine ⟨v*u,?_⟩
      change D*powK D n=(initialProduct a n*factor a (n+1))*(v*u)
      rw [ue];conv => lhs;lhs;rw [ve]
      ac_rfl
  have ord : 1<2^k:=by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide : 1<2) (by omega : 0<k)
  have nzpow:=power_nonzero ord (fixed_product a (fk k (by omega)) fixed (k/2)) nz (k-1) (by omega)
  obtain ⟨u,eq⟩:=joint (k-1) (by omega)
  intro z;rw [z,zero_mul] at eq;exact nzpow eq

def corner {R : Type u} [CutoffRing R] (D : R) (C : Nat) := 1-powK D (C-1)

theorem corner_nontrivial {D : R} {C : Nat} (p : 1<C) (fixed : powK D C=D) (nz : D≠0) :
    (1:PrincipalQuotient.Mod (corner D C))≠0 := by
  intro zero
  obtain ⟨v,eq⟩:=(PrincipalQuotient.kernel (corner D C) 1).mp zero
  have kill : D*corner D C=0:=by
    change D*(1-powK D (C-1))=0
    rw [sub_eq_add_neg,mul_add,mul_one,mul_neg,←show powK D (C-1+1)=D*powK D (C-1) from rfl,
      show C-1+1=C by omega,fixed,add_neg]
  apply nz
  calc D=D*1:=(mul_one _).symm
       _=D*(corner D C*v):=congrArg (D*·) eq
       _=0:=by rw [←mul_assoc,kill,zero_mul]

theorem corner_unit {D : R} {C : Nat} (p : 1<C) :
    HasUnitInverse ((quotientMap (corner D C)).cast D) := by
  let F:=quotientMap (corner D C)
  have z:=PrincipalQuotient.proj_generator (corner D C)
  change F.cast (1-powK D (C-1))=0 at z
  rw [sub_eq_add_neg,F.add,F.neg,F.one,F.pow] at z
  refine ⟨powK (F.cast D) (C-2),?_⟩
  change powK (F.cast D) (C-2+1)=1
  rw [show C-2+1=C-1 by omega]
  exact (neg_unique z).trans (negneg _) |>.symm

theorem unit_factor {s t : R} (div : FactorOf s t) (unit : HasUnitInverse t) : HasUnitInverse s := by
  obtain ⟨a,rfl⟩:=div;obtain ⟨b,eq⟩:=unit
  exact ⟨a*b,(mul_assoc ..).symm.trans eq⟩

theorem all_lower_units (a : R) {k : Nat} (pk : 2≤k)
    (i : Nat) (lo : 0<i) (hi : i<k) :
    let D:=initialProduct a (k-1);let F:=quotientMap (corner D (2^k))
    HasUnitInverse (factor (F.cast a) i) := by
  dsimp only
  let D:=initialProduct a (k-1)
  let F:=quotientMap (corner D (2^k))
  have ord : 1<2^k:=by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide : 1<2) (by omega : 0<k)
  obtain ⟨g,eq⟩:=product_factor a lo (show i≤k-1 by omega)
  apply unit_factor _ (corner_unit (D:=D) ord)
  refine ⟨F.cast g,?_⟩
  change F.cast (initialProduct a (k-1))=_
  exact (congrArg F.cast eq).trans (by rw [F.mul,map_factor])

end MZV.ThakurVisibility.BinaryPrime
