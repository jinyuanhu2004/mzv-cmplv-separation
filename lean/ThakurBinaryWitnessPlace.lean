import ThakurBinaryReversalWitness

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] {R : Type v} [CutoffRing R]
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩

private theorem represented (V : Poly K) (n:Nat) :
    let Z:Poly K:=Polynomial.Z
    let T:=degreeSum (fun i=>Polynomial.consts.cast (V.val.coeff i)*powK Z i) n
    ∀j,T.val.coeff j=if j<n then V.val.coeff j else 0:=by
  intro Z T j
  induction n with
  | zero=>simp [T,degreeSum];rfl
  | succ n ih=>
    change (degreeSum (fun i=>Polynomial.consts.cast (V.val.coeff i)*powK Z i) n).val.coeff j+
      (Polynomial.incl.cast (Polynomial.consts.cast (V.val.coeff n)*powK Z n)).coeff j=_
    rw [ih,Polynomial.incl.mul,Polynomial.incl.pow]
    change _+(monomial 0 (V.val.coeff n)*powK (CarlitzSubspace.X 1) n).coeff j=_
    rw [Xpow,Nat.one_mul];change _+(monomial 0 (V.val.coeff n)*monomial n 1).coeff j=_
    rw [mono_mul,Nat.zero_add,mul_one]
    change _+(if j=n then V.val.coeff n else 0)=_
    by_cases e:j=n
    · subst j;simp [zero_add]
    · by_cases lo:j<n <;> simp [e,lo,show (j<n+1)↔j<n by omega,add_zero]

theorem poly_expansion (V : Poly K) {n:Nat} (bound:Bounded V.val n) :
    V=degreeSum (fun i=>Polynomial.consts.cast (V.val.coeff i)*powK Polynomial.Z i) (n+1):=by
  apply Subtype.ext;apply Series.ext;funext j
  rw [represented];by_cases h:j<n+1
  · rw [if_pos h]
  · rw [if_neg h];exact bound j (by omega)

private theorem fixed_poly (A : Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    (V:Poly K) (F:ScalarMap (Poly K) R) {k:Nat} (fr:Frobenius R (2^k))
    (fixed : powK (F.cast Polynomial.Z) (2^k)=F.cast Polynomial.Z) :
    powK (F.cast V) (2^k)=F.cast V:=by
  have const (c:K) : powK (F.cast (Polynomial.consts.cast c)) (2^k)=F.cast (Polynomial.consts.cast c):=by
    by_cases z:c=0
    · rw [z,Polynomial.consts.zero,F.zero,pow_zero_base (Nat.pow_pos (by decide : 0<2))]
    · have h:=FieldMoments.fermat A one hd z
      rw [size] at h
      have u:c=1:=by simpa only [powK,mul_one] using h
      rw [u,Polynomial.consts.one,F.one,pow_one_base]
  obtain ⟨n,b⟩:=V.property
  rw [poly_expansion V b]
  generalize n+1=r
  induction r with
  | zero=>change powK (F.cast 0) _=F.cast 0;rw [F.zero];exact pow_zero_base (Nat.pow_pos (by decide : 0<2))
  | succ r ih=>
    rw [degreeSum,F.add,fr.add,ih,F.mul,pow_mul,const,F.pow,pow_swap _ r (2^k),fixed]

theorem all_from_half (a:R) {k:Nat} (fixed:powK a (2^k)=a)
    (frob:∀j,0<j→Frobenius R (2^j)) {D:R}
    (half:∀j,0<j→j≤k/2→FactorOf (factor a j) D)
    (i:Nat) (lo:0<i) (hi:i<k) : FactorOf (factor a i) D:=by
  by_cases sm:i≤k/2
  · exact half i lo sm
  let j:=k-i
  have jl:0<j:=by dsimp [j];omega
  have jr:j≤k/2:=by dsimp [j];omega
  have orbit : powK (factor a i) (2^j)=factor a j:=by
    rw [factor,(frob j jl).add,pow_iters,←Nat.pow_add,show i+j=k by dsimp[j];omega,fixed,factor,add_comm]
  apply take_factor _ (half j jl jr)
  refine ⟨powK (factor a i) (2^j-1),?_⟩
  have pos:0<2^j:=Nat.pow_pos (by decide)
  rw [←orbit,←show 2^j-1+1=2^j by omega];rfl

private theorem product_half_cap {k:Nat} (large:3≤k) (ne:k≠4) :
    4*(2^(k/2+1)-2)≤2^k:=by
  by_cases e:k=3
  · subst k;decide
  have hh:k/2+1+2≤k:=by omega
  have p:=Nat.pow_le_pow_right (by decide :0<2) hh
  rw [Nat.pow_add,Nat.mul_comm] at p
  change 4*2^(k/2+1)≤2^k at p;omega

private theorem small_survives (one:(1:K)≠0) (hd:DomainLaw K) {k m:Nat} (pk:0<k)
    {W:Poly K} (nz:W≠0) (bound:Bounded W.val m) (small:m<2^k) :
    (quotientMap (factor Polynomial.Z k)).cast W≠0:=by
  intro z
  obtain ⟨T,eq⟩:=(PrincipalQuotient.kernel _ W).mp z
  have ht:=top_factor one k pk
  have tn : T≠0:=by intro e;rw [e,mul_zero] at eq;exact nz eq
  obtain ⟨i,bi,ti⟩:=top_index T tn
  have live:=PowerSumDegree.product_top_nonzero hd ht.1 ht.2 bi ti
  exact live ((congrArg (fun s:Poly K=>s.val.coeff (2^k+i)) eq).symm.trans (bound _ (by omega)))

private theorem lower_guard {R : Type u} [CutoffRing R] (one:(1:K)≠0) (hd:DomainLaw K) {k:Nat} (large:3≤k)
    (F:ScalarMap (Poly K) R) (ch:(1:R)+1=0) :
    ∃D:Poly K, ∃m, Bounded D.val m ∧ D≠0 ∧ 4*m≤2^k ∧
      ∀j,0<j→j≤k/2→FactorOf (factor (F.cast Polynomial.Z) j) (F.cast D):=by
  let Z:Poly K:=Polynomial.Z
  let t:=F.cast Z
  by_cases e:k=4
  · subst k
    have top:=top_factor one 2 (by decide)
    refine ⟨factor Z 2,4,top.1,fun eq=>top.2 (congrArg (fun V:Poly K=>V.val.coeff 4) eq),by decide,?_⟩
    intro j jp hi;rw [map_factor]
    have cases : j=1 ∨ j=2:=by omega
    rcases cases with rfl|rfl
    · let u:=factor t 1
      refine ⟨u+1,?_⟩
      have frob:=binary_frobenius ch
      have double : powK u 2=factor t 2+u:=by
        dsimp only [u,factor]
        rw [frob.add,pow_iters]
        change powK t 4+powK t 2=powK t 4+t+(powK t 2+t)
        rw [show powK t 4+t+(powK t 2+t)=(powK t 4+powK t 2)+(t+t) by
          rw [add_assoc,add_assoc,add_comm t (powK t 2+t),←add_assoc (powK t 2) t t],twice ch,add_zero]
      change factor t 2=u*(u+1)
      rw [mul_add,mul_one,←show powK u 2=u*u by simp only [powK,mul_one],double,add_assoc,twice ch,add_zero]
    · exact ⟨1,(mul_one _).symm⟩
  · let m:=2^(k/2+1)-2
    have hi:=top_product one hd (k/2)
    refine ⟨initialProduct Z (k/2),m,hi.1,fun eq=>hi.2 (congrArg (fun V:Poly K=>V.val.coeff m) eq),
      product_half_cap large e,?_⟩
    intro j jp le;rw [map_product];exact product_factor _ jp le

/-- An exact-degree finite place at which any chosen nonzero polynomial
of degree strictly below three quarters of 2^k is invertible. -/
theorem detecting_place (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {k m:Nat} (large:3≤k) (V:Poly K) (live:V≠0) (bd:Bounded V.val m) (small:4*m<3*2^k) :
    ∃P:Place K k, ∃J:ScalarMap (Poly K) P.R, J.cast Polynomial.Z=P.α ∧
      (∀c:K,J.cast (Polynomial.consts.cast c)=P.constants.cast c) ∧ HasUnitInverse (J.cast V):=by
  let Z:Poly K:=Polynomial.Z
  let H:=factor Z k
  let F:=quotientMap H
  let t:=F.cast Z
  let C:=2^k
  let K₀:=map_comp F Polynomial.consts
  have ck:(1:K)+1=0:=by
    have char:=characteristic_of_prime_power A one hd BinaryShape.prime_two (f:=1) (by simpa using size)
    simpa only [PacketCoefficients.natScalar,zero_add] using char.vanishes
  have cq:(1:PrincipalQuotient.Mod H)+1=0:=by rw [←K₀.one,←K₀.add,ck,K₀.zero]
  have fc:=binary_frobenius cq
  have fp:powK t C=t:=by
    have root:=PrincipalQuotient.proj_generator H
    change F.cast (factor Z k)=0 at root
    rw [map_factor] at root
    change powK t C+t=0 at root
    exact (neg_unique root).trans (neg_unique (twice cq t)).symm
  obtain ⟨D,mD,bdD,liveD,cap,half⟩:=lower_guard (k:=k) one hd large F cq
  let U:=F.cast (D*V)
  let G:=quotientMap (corner U C)
  let J:=map_comp G F
  let K₁:=map_comp G K₀
  have cs:(1:PrincipalQuotient.Mod (corner U C))+1=0:=by rw [←K₁.one,←K₁.add,ck,K₁.zero]
  have up:U≠0:=by
    apply small_survives one hd (by omega : 0<k) _ (bounded_mul bdD bd) (by omega)
    intro z
    have nD:D.val≠0:=fun e=>liveD (Subtype.ext e)
    have nV:V.val≠0:=fun e=>live (Subtype.ext e)
    exact FieldFrobenius.series_domain hd _ _ nD nV (congrArg Subtype.val z)
  have ufix:powK U C=U:=fixed_poly A one hd size _ F (iter_frobenius fc (by omega)) fp
  have cp:1<C:=by simpa only [Nat.pow_zero] using Nat.pow_lt_pow_of_lt (by decide:1<2) (show 0<k by omega)
  have inv:HasUnitInverse (G.cast U):=corner_unit cp
  have lower (i:Nat) (ip:0<i) (il:i<k):HasUnitInverse (factor (G.cast t) i):=by
    obtain ⟨h,he⟩:=all_from_half t fp (fun j pos=>iter_frobenius fc pos) half i ip il
    apply unit_factor _ inv
    refine ⟨G.cast (h*F.cast V),?_⟩
    change G.cast (F.cast (D*V))=_
    rw [F.mul,he,mul_assoc,G.mul,map_factor]
  let P:Place K k:=⟨_,K₁,G.cast t,corner_nontrivial cp ufix up,cs,
    (G.pow t C).symm.trans (congrArg G.cast fp),lower⟩
  refine ⟨P,J,rfl,fun _=>rfl,unit_factor ?_ inv⟩
  refine ⟨J.cast D,?_⟩
  change G.cast (F.cast (D*V))=G.cast (F.cast V)*G.cast (F.cast D)
  rw [F.mul,G.mul,mul_comm]

end MZV.ThakurVisibility.BinaryPrime
