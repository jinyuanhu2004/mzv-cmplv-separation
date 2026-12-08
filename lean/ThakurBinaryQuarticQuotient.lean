import ThakurBinaryQuarticEuler
import ThakurBinaryWitnessPlace
namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime BinaryShape
open Carlitz.Analytic (Bounded bounded_mul)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] {R : Type v} [CutoffRing R]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

theorem map_quartic_coefficient (E:ScalarMap K R) (a b c:K) (i:Nat) :
    E.cast (quarticCoefficient a b c i)=quarticCoefficient (E.cast a) (E.cast b) (E.cast c) i:=by
  induction i using Nat.strongRecOn with
  | ind i ih=>
    cases i with
    | zero=>rw [quarticCoefficient,quarticCoefficient,E.one]
    | succ n=>
      have sa (t:Nat) (le:t/2<n+1) :
          E.cast (if t%2=0 then quarticCoefficient a b c (t/2) else 0)=
          (if t%2=0 then quarticCoefficient (E.cast a) (E.cast b) (E.cast c) (t/2) else 0):=by
        split <;> first | exact ih _ le | exact E.zero
      rw [quarticCoefficient,quarticCoefficient];simp only [E.add,E.mul,ih n (by omega),
        sa (n+1) (by omega),sa n (by omega)]
      by_cases p:0<n
      · simp only [p,if_true,E.mul,sa (n-1) (by omega)]
      · simp only [p,if_false,E.zero]

theorem map_quartic_test (E:ScalarMap K R) (a:K) (m:Nat) : E.cast (quarticTest a m)=quarticTest (E.cast a) m:=by
  unfold quarticTest
  generalize h:m-1=j
  induction m with
  | zero=>exact E.zero
  | succ n ih=>
    change E.cast (_+_)=_+_
    rw [E.add,E.mul,map_quartic_coefficient,E.pow,E.pow,E.pow,E.pow,E.pow]
    congr 1
    clear ih h
    induction n with
    | zero=>exact E.zero
    | succ n ih=>change E.cast (_+_)=_+_;rw [E.add,E.mul,map_quartic_coefficient,E.pow,E.pow,E.pow,E.pow,E.pow,ih]

/-- A low-degree product of lower brackets clears every exact-degree
component. Vanishing at all exact-degree places then gives divisibility by
the complete bracket X^(2^n)+X. -/
theorem quartic_quotient (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {n:Nat} (large:2≤n) (m:Nat) (van:∀P:Place K n,quarticTest P.α m=0) :
    let Z:Poly K:=Polynomial.Z
    ∃T:Poly K,initialProduct Z (n/2)*quarticTest Z m=factor Z n*T:=by
  let Z:Poly K:=Polynomial.Z;let H:=factor Z n;let F:=quotientMap H;let a:=F.cast Z;let C:=2^n
  let D:=initialProduct a (n/2);let G:=quotientMap (corner D C);let J:=map_comp G F
  let K₀:=map_comp F Polynomial.consts;let K₁:=map_comp G K₀
  have ck:(1:K)+1=0:=by
    have v:=characteristic_of_prime_power A one hd prime_two (f:=1) (by simpa using size)
    simpa only [PacketCoefficients.natScalar,zero_add] using v.vanishes
  have cq:(1:PrincipalQuotient.Mod H)+1=0:=by rw [←K₀.one,←K₀.add,ck,K₀.zero]
  have cs:(1:PrincipalQuotient.Mod (corner D C))+1=0:=by rw [←K₁.one,←K₁.add,ck,K₁.zero]
  have fc:=binary_frobenius cq
  have fixed:powK a C=a:=by
    have root:=PrincipalQuotient.proj_generator H
    change F.cast (factor Z n)=0 at root;rw [map_factor] at root
    change powK a C+a=0 at root;exact (neg_unique root).trans (neg_unique (twice cq a)).symm
  have fr:=iter_frobenius fc (show 0<n by omega)
  have df:powK D C=D:=fixed_product a fr fixed (n/2)
  have live:D≠0:=low_product_survives one hd n large
  have cp:1<C:=by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide:1<2) (show 0<n by omega)
  have lower (j:Nat) (pj:0<j) (jl:j<n):HasUnitInverse (factor (G.cast a) j):=by
    obtain ⟨v,ev⟩:=all_from_half a fixed (fun d pd=>iter_frobenius fc pd)
      (D:=D) (fun s sp sh=>product_factor a sp sh) j pj jl
    apply unit_factor _ (corner_unit (D:=D) cp)
    refine ⟨G.cast v,?_⟩;exact (congrArg G.cast ev).trans (by rw [G.mul,map_factor])
  let P:Place K n:=⟨_,K₁,G.cast a,corner_nontrivial cp df live,cs,(G.pow a C).symm.trans (congrArg G.cast fixed),lower⟩
  have v:=van P
  have u:G.cast (F.cast (quarticTest Z m))=0:=by rw [map_quartic_test,map_quartic_test];exact v
  obtain ⟨Y,eq⟩:=(PrincipalQuotient.kernel (corner D C) (F.cast (quarticTest Z m))).mp u
  have kill:D*corner D C=0:=by
    change D*(1-powK D (C-1))=0;rw [mul_sub,mul_one,←show powK D (C-1+1)=D*powK D (C-1) from rfl,
      show C-1+1=C by omega,df,sub_eq_add_neg,add_neg]
  apply (PrincipalQuotient.kernel H _).mp
  change F.cast (initialProduct Z (n/2)*quarticTest Z m)=0
  rw [F.mul,BinaryPrime.map_product];change D*F.cast (quarticTest Z m)=0
  rw [eq,←mul_assoc,kill,zero_mul]

end MZV.ThakurVisibility.BinaryPole
