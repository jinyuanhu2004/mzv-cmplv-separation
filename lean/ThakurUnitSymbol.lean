import ThakurUnitLead
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {K:Type u} {E:Type v} [CutoffRing K] [CutoffRing E]
private local instance {S:Type w} [CutoffRing S]:Std.Associative (fun a b:S=>a*b) := ⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S]:Std.Commutative (fun a b:S=>a*b) := ⟨mul_comm⟩

private theorem product_layer {n m:Nat} {a b:Series E} (ha:HasXOrder a n) (hb:∀i,i<m→b.coeff i=0):
    (a*b).coeff (n+m)=a.coeff n*b.coeff m := by
  by_cases z:b=0
  · rw [z,mul_zero,show (0:Series E).coeff m=0 from rfl,mul_zero];rfl
  obtain ⟨k,ok⟩:=exists_hasXOrder z
  have lb:m≤k:=by apply Nat.le_of_not_lt;intro lt;exact ok.2 (hb k lt)
  by_cases eq:m=k
  · subst k;exact (mul_coeff_at_orders ha ok).2
  · rw [(mul_coeff_at_orders ha ok).1 (n+m) (by omega),ok.1 m (by omega),mul_zero]

theorem unit_symbol (A:Alphabet K) (C:ScalarMap K E) {f:Nat} (hp:PrimeBase 2) (size:A.elems.length=2^f)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) (eo:(1:E)≠0) (ed:DomainLaw E)
    (chE:(1:E)+1=0) (frE:Frobenius E A.elems.length) (fr:Frobenius (Series (Series E)) A.elems.length)
    {d:Nat} (pd:0<d) (k:Nat) {pk:List Nat} (best:Least 2 A.elems.length (k+1) d pk)
    (u x:E) (un:u*x=1) (good:∀i,unitWeights A.elems.length u x i≠0) :
    let q:=A.elems.length;let Q:=q^d;let I:=k+pk.sum+1;let M:=I/Q
    let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
    let P:=chartLayerPoly K q d k v
    ∃n c:K, n≠0 ∧ C.cast n*(substitute C (powK u (q-1))).cast P=
      if Q∣I then C.cast c*(powK (powK u q) k*powK (powK x q) (M-1))*residueHeadAt (1-powK u (q-1)) q (M-1) else 0 := by
  let q:=A.elems.length;let Q:=q^d
  let I:=k+pk.sum+1;let M:=I/Q
  let N:=I;let t:=I
  let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
  let z:=powK u (q-1);let T:=unitWeights q u x
  let b:=fun i=>X (K:=E) (i+1)
  let BK:=fun i=>X (K:=K) (i+1)
  let W:=fun i=>constants.cast (T i)
  let P:=outerModel q d (N+1) t b W (X 1)
  let nm:=(normTrace q BK d).coeff (gamma q d)
  have ch:=characteristic_of_prime_power A one hd hp size
  have pord:0<k+1:=by omega
  have eq:=unique_order (degreeOrder_spec A one hd pord d) (order_from_least A hp.1 hq ch one hd pord best)
  have norm:=layer_normalization one hd A hp size hq pd k
  have cost:degreeOrder A one hd (k+1) d=d*(k+1)+v+gamma q d:=norm.1
  have vp:offsetCost 0 pk=gamma q d+v:=by omega
  have nk:HasXOrder (normTrace q BK d) (gamma q d):=normalizer_order hq one hd BK (fun i=>(mono_initial one (i+1)).ord) d
  have nE:HasXOrder (normTrace q b d) (gamma q d):=normalizer_order hq eo ed b (fun i=>(mono_initial eo (i+1)).ord) d
  have bas:(normTrace q b d).coeff (gamma q d)=C.cast nm:=by
    have m:=normalizer_cast (q:=q) (BaseChange.seriesMap C) BK d
    rw [show (fun i=>(BaseChange.seriesMap C).cast (BK i))=b from funext (fun i=>map_X C (i+1))] at m
    exact (congrArg (fun F:Series E=>F.coeff (gamma q d)) m).symm
  have upper:k≤N:=by dsimp only [N,I];omega
  let coef:=modelCoeff q d N b W
  have init (i:Nat) (lim:i≤d+k):Initial (coef i) (slope q d i) (T (i-d)):=by
    have h:=model_initial hq eo ed b W (fun _=>1) T (fun j=>mono_initial eo (j+1))
      (fun j=>mono_initial (good j) 0) d N i (by omega)
    simpa only [normalized_linear_lead chE,pow_one_base,mul_one] using h
  have outer:P.coeff k=trace (symWords q d k) (wordValue coef):=model_word_trace fr b W d N t k upper upper
  obtain ⟨before,atv⟩:=model_layer C hq eo ed d k v coef (fun i=>T (i-d)) init (fun _=>sym_low A hp size hq one hd d k v cost)
  rw [←outer] at before atv
  obtain ⟨c,cal⟩:=calibrated_symbol A C hp.1 ch one hd hq eo ed fr d k best (N+1) t (by omega) (by dsimp[t,I];omega) W
  change (normTrace q b d*P.coeff k).coeff (offsetCost 0 pk)=if Q∣I then (outerOrigin q (N+1) t W (X 1)).coeff (M-1)*C.cast c else 0 at cal
  rw [vp,product_layer nE before,bas,atv] at cal
  let L:=chartLayerPoly K q d k v
  have be:((substitute C z).cast L)=powK (powK u q) k*sym C q d k v (fun i=>T (i-d)):=by
    rw [eval_layer,funext (unit_lead frE chE u x un d),sym_weight C hq]
  have jle:M-1≤N:=by have h:=Nat.div_le_self I Q;dsimp only [N,M];omega
  have zero:(outerOrigin q (N+1) t W (X 1)).coeff (M-1)=
      powK (powK x q) (M-1)*residueHeadAt (1-z) q (M-1):=by
    rw [origin_word_trace hq _ _ _ _ (by omega) jle]
    change weightHead q (fun i=>powK (powK x q) (q^i)*residueGAt (1-z) q i) _=_
    rw [weight_scale hq,weights_residue]
  refine ⟨nm,c,nk.2,?_⟩
  change C.cast nm*((substitute C z).cast L)=if Q∣I then C.cast c*(powK (powK u q) k*powK (powK x q) (M-1))*residueHeadAt (1-z) q (M-1) else 0
  rw [be,show C.cast nm*(powK (powK u q) k*sym C q d k v (fun i=>T (i-d)))=powK (powK u q) k*(C.cast nm*sym C q d k v (fun i=>T (i-d))) by ac_rfl,cal]
  by_cases div:Q∣I
  · rw [if_pos div,if_pos div,zero];ac_rfl
  · rw [if_neg div,if_neg div,mul_zero]

end MZV.ThakurGauss
