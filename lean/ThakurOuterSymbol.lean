import ThakurLatticeSymbol
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients Packets GeneralGrowth CarlitzPellarin
variable {K:Type u} {E:Type v} [CutoffRing K] [CutoffRing E]

def outerModel (q d N t:Nat) (b W:Nat→Series E) (z:Series (Series E)):=
  geometric (linear q (fun i=>constants.cast (W i)) (kernel q (fun i=>constants.cast (b i)) d z) N) t

def outerOrigin (q N t:Nat) (W:Nat→Series E) (z:Series E):=
  geometric (linear q (fun i=>constants.cast ((W i).coeff 0)) z N) t

private theorem outer_invariant (A:Alphabet K) (C:ScalarMap K E) (one:(1:K)≠0) (hd:DomainLaw K)
    (fr:Frobenius (Series (Series E)) A.elems.length) (b W:Nat→Series E) (d N t i:Nat)
    (id:i<d) (a:K) (z:Series (Series E)):
    outerModel A.elems.length d N t b W (z-(comp constants (comp constants C)).cast a*constants.cast (b i))=
      outerModel A.elems.length d N t b W z:=by
  unfold outerModel
  rw [kernel_sub fr,kernel_scale A _ fr.size one hd,kernel_vanish fr.size _ _ _ id,mul_zero,sub_eq_add_neg,neg_zero,add_zero]

private theorem model_symbol {q:Nat} (hq:1<q) (d N t k:Nat) (b W:Nat→Series E) (bo:∀i,(b i).coeff 0=0) :
    (((outerModel q d N t b W (X 1)*latticeTest q (fun i=>constants.cast (b i)) d (X 1)).coeff k).coeff 0)=
    if q^d∣k+1 then (outerOrigin q N t W (X 1)).coeff ((k+1)/q^d-1) else 0:=by
  have h:=origin_subsample hq d t N k bo W
  dsimp only at h
  exact h.trans (sample_index (Nat.pow_pos (n:=d) (by omega:0<q)) (outerOrigin q N t W)
    (geometric_poly _ (linear_poly _ _ id polyfun_identity N) t) k)

/-- The entire initial polynomial of a finite model factors through one
index of the rank-zero reciprocal. The same scalar applies to both
choices of outer additive polynomial, allowing a constant normalization. -/
theorem model_symbols (A:Alphabet K) (C:ScalarMap K E) {p:Nat} (hp:1<p) (ch:HasCharacteristic p K)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) (eo:(1:E)≠0) (ed:DomainLaw E)
    (fr:Frobenius (Series (Series E)) A.elems.length) (b:Nat→Series E) (ord:∀i,HasXOrder (b i) (i+1))
    (d k:Nat) {packets:List Nat} (best:Least p A.elems.length (k+1) d packets)
    (N t:Nat) (W V:Nat→Series E) :
    let q:=A.elems.length;let Q:=q^d;let index:=k+packets.sum+1
    let get:=fun (w:Nat→Series E)=>(normTrace q b d*(outerModel q d N t b w (X 1)).coeff k).coeff (offsetCost 0 packets)
    let initial:=fun (w:Nat→Series E)=>if Q∣index then (outerOrigin q N t w (X 1)).coeff (index/Q-1) else 0
    ∃c:E,get W=initial W*c ∧ get V=initial V*c := by
  let q:=A.elems.length
  let P:=fun w:Nat→Series E=>outerModel q d N t b w
  have pol (w:Nat→Series E):PolyFun (Series E) (P w):=
    geometric_poly _ (linear_poly _ _ _ (kernel_poly q b d) N) t
  obtain ⟨c,h,j⟩:=invariant_samples A C hp ch one hd hq eo ed fr b ord d k best
    (P W) (P V) (pol W) (pol V) (fun i hi a _=>outer_invariant A C one hd fr b W d N t i hi a)
    (fun i hi a _=>outer_invariant A C one hd fr b V d N t i hi a)
  have bo (i:Nat):(b i).coeff 0=0:=(ord i).1 0 (by omega)
  dsimp only at h j ⊢
  change (normTrace q b d*(outerModel q d N t b W (X 1)).coeff k).coeff _= _ at h
  change (normTrace q b d*(outerModel q d N t b V (X 1)).coeff k).coeff _= _ at j
  refine ⟨c,h.trans (congrArg (·*c) (model_symbol hq d N t _ b W bo)),j.trans (congrArg (·*c) (model_symbol hq d N t _ b V bo))⟩

end MZV.ThakurGauss
