import ThakurBinaryEndpoints
import ValueQuotient

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K]

def quotientMap {S : Type v} [CutoffRing S] (H : S) : ScalarMap S (PrincipalQuotient.Mod H) where
  cast:=PrincipalQuotient.proj H
  zero:=rfl
  one:=rfl
  add _ _:=rfl
  mul _ _:=rfl

def factor {S : Type v} [CutoffRing S] (t : S) (j : Nat) := powK t (2^j)+t

def initialProduct {S : Type v} [CutoffRing S] (t : S) : Nat→S
  | 0=>1
  | i+1=>initialProduct t i*factor t (i+1)

theorem map_factor {R S : Type v} [CutoffRing R] [CutoffRing S] (F : ScalarMap R S) (a : R) (n : Nat) :
    F.cast (factor a n)=factor (F.cast a) n := by rw [factor,F.add,F.pow];rfl

theorem map_product {R S : Type v} [CutoffRing R] [CutoffRing S] (F : ScalarMap R S) (a : R) (n : Nat) :
    F.cast (initialProduct a n)=initialProduct (F.cast a) n := by
  induction n with
  | zero=>exact F.one
  | succ n ih=>rw [initialProduct,F.mul,ih,map_factor];rfl

private theorem polyFactor (j : Nat) : (factor (Polynomial.Z:Poly K) j).val=CarlitzSubspace.X (2^j)+CarlitzSubspace.X 1 := by
  change Polynomial.incl.cast (powK Polynomial.Z (2^j)+Polynomial.Z)=_
  rw [Polynomial.incl.add,Polynomial.incl.pow]
  change powK (CarlitzSubspace.X 1) _+CarlitzSubspace.X 1=_;rw [Xpow,Nat.one_mul]

theorem top_factor (one : (1:K)≠0) (i : Nat) (pi : 0<i) :
    let Z:=factor (Polynomial.Z:Poly K) i
    Bounded Z.val (2^i) ∧ Z.val.coeff (2^i)≠0 := by
  dsimp only
  rw [polyFactor]
  have lo : 1<2^i:=by
    have :=Nat.pow_lt_pow_of_lt (by decide : 1<2) pi;simpa only [Nat.pow_zero] using this
  refine ⟨bounded_add (bounded_X _) (fun j hj=>bounded_X (K:=K) 1 j (by omega)),?_⟩
  change (if 2^i=2^i then (1:K) else 0)+(if 2^i=1 then 1 else 0)≠0
  rw [if_pos rfl,if_neg (by omega),add_zero];exact one

theorem top_product (one : (1:K)≠0) (hd : DomainLaw K) (n : Nat) :
    let F:=initialProduct (Polynomial.Z:Poly K) n;let t:=2^(n+1)-2
    Bounded F.val t ∧ F.val.coeff t≠0 := by
  induction n with
  | zero=>exact ⟨bounded_X 0,one⟩
  | succ n ih=>
    have s:=top_factor one (n+1) (by omega)
    have pos : 1<2^(n+1):=by rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=n);omega
    have eq : 2^(n+1+1)-2=(2^(n+1)-2)+2^(n+1):=by rw [Nat.pow_succ 2 (n+1)];omega
    dsimp only;rw [eq]
    exact ⟨bounded_mul ih.1 s.1,PowerSumDegree.product_top_nonzero hd ih.1 ih.2 s.1 s.2⟩

theorem top_index (F : Poly K) (nz : F≠0) : ∃i,Bounded F.val i ∧ F.val.coeff i≠0 := by
  obtain ⟨b,hb⟩:=F.property
  induction b with
  | zero=>
    refine ⟨0,hb,fun z=>nz (Subtype.ext ?_)⟩
    apply Series.ext;funext j;cases j with
    | zero=>exact z
    | succ j=>exact hb _ (by omega)
  | succ n ih=>
    by_cases eq : F.val.coeff (n+1)=0
    · apply ih
      intro j hj;by_cases e:j=n+1
      · exact e ▸ eq
      · exact hb j (by omega)
    · exact ⟨n+1,hb,eq⟩

/-- Even without choosing an irreducible polynomial, the product of the
lower brackets up to half the degree survives reduction modulo [k]. -/
theorem low_product_survives (one : (1:K)≠0) (hd : DomainLaw K) (k : Nat) (pk : 2≤k) :
    let Z:Poly K:=Polynomial.Z;let H:=factor Z k;let R:=quotientMap H
    initialProduct (R.cast Z) (k/2)≠0 := by
  dsimp only
  let Z:Poly K:=Polynomial.Z
  let H:=factor Z k
  let D:=initialProduct Z (k/2)
  let F:=quotientMap H
  intro z
  have zero : F.cast D=0:=(map_product F Z _).trans z
  obtain ⟨T,eq⟩:=(PrincipalQuotient.kernel H D).mp zero
  have dp:=top_product one hd (k/2)
  have ht:=top_factor one k (by omega)
  have Dn : D≠0:=fun v=>dp.2 (congrArg (fun s:Poly K=>s.val.coeff (2^(k/2+1)-2)) v)
  have tn : T≠0:=by intro v;rw [v,mul_zero] at eq;exact Dn eq
  obtain ⟨i,bi,ti⟩:=top_index T tn
  have live:=(PowerSumDegree.product_top_nonzero hd ht.1 ht.2 bi ti)
  have cap:=Nat.pow_le_pow_right (by decide : 0<2) (show k/2+1≤k by omega)
  have big : 0<2^k:=Nat.pow_pos (by decide)
  exact live ((congrArg (fun s : Poly K=>s.val.coeff (2^k+i)) eq).symm.trans (dp.1 _ (by omega)))

end MZV.ThakurVisibility.BinaryPrime
