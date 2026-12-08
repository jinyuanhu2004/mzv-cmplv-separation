import ThakurChartLayerOne
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {K:Type u} {E:Type v} {T:Type w} [CutoffRing K] [CutoffRing E] [CutoffRing T]

def unitWeight (E:Type u) [CutoffRing E] (i:Nat):Series E:=if i=0 then 1 else 0

theorem map_X (C:ScalarMap K E) (i:Nat):(BaseChange.seriesMap C).cast (X i)=X i:=by
  change (BaseChange.seriesMap C).cast (monomial _ _)=_;rw [BaseChange.mono,C.one]

theorem unit_origin (q N t:Nat) (pos:0<N) (z:Series E) : outerOrigin q N t (unitWeight E) z=ThakurGauss.geometric z t:=by
  unfold outerOrigin;congr 1
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [linear,ds_first]
  have a0:(unitWeight E 0).coeff 0=(1:E):=rfl
  have aj (i:Nat):(unitWeight E (i+1)).coeff 0=(0:E):=rfl
  simp only [a0,constants.one,iterate,one_mul,aj,constants.zero,zero_mul,ds_zero,add_zero]

theorem geometric_X_coeff (j t:Nat) (le:j≤t) :
    (ThakurGauss.geometric (X (K:=E) 1) t).coeff j=1:=by
  induction t generalizing j with
  | zero=>rw [show j=0 by omega];rfl
  | succ t ih=>
    cases j with
    | zero=>
      change 1+(X 1*ThakurGauss.geometric (X (K:=E) 1) t).coeff 0=1
      rw [mul_constant,show (X (K:=E) 1).coeff 0=0 from rfl,zero_mul,add_zero]
    | succ j=>
      change 0+(monomial 1 1*ThakurGauss.geometric (X (K:=E) 1) t).coeff (j+1)=1
      rw [zero_add,monomial_mul_coeff,if_pos (by omega),Nat.add_sub_cancel,one_mul,ih j (by omega)]

private theorem kernel_natural (F:ScalarMap E T) (q:Nat) (b:Nat→E) (d:Nat) (z:E) :
    F.cast (kernel q b d z)=kernel q (fun i=>F.cast (b i)) d (F.cast z):=by
  induction d generalizing z with
  | zero=>rfl
  | succ d ih=>rw [kernel,map_sub,F.pow,F.mul,F.pow,ih,ih];rfl

private theorem lin_natural (F:ScalarMap E T) (q:Nat) (b:Nat→E) (n:Nat) (z:E) :
    F.cast (linear q b z n)=linear q (fun i=>F.cast (b i)) (F.cast z) n:=by
  induction n with
  | zero=>exact F.zero
  | succ n ih=>change F.cast (linear q b z n+b n*iterate q z n)=_;rw [F.add,F.mul,map_iter,ih];rfl

private theorem geo_natural (F:ScalarMap E T) (n:Nat) (z:E) :
    F.cast (ThakurGauss.geometric z n)=ThakurGauss.geometric (F.cast z) n:=by
  induction n with
  | zero=>exact F.one
  | succ n ih=>change F.cast (1+_*_)=_;rw [F.add,F.one,F.mul,ih];rfl

theorem ground_model (C:ScalarMap K E) (q d N t:Nat) :
    (BaseChange.seriesMap (BaseChange.seriesMap C)).cast
      (outerModel q d N t (fun i=>X (i+1)) (unitWeight K) (X 1))=
      outerModel q d N t (fun i=>X (i+1)) (unitWeight E) (X 1):=by
  let V:=BaseChange.seriesMap C
  let M:=BaseChange.seriesMap V
  have un (i:Nat):V.cast (unitWeight K i)=unitWeight E i:=by
    dsimp only [unitWeight];split <;> first | exact V.one | exact V.zero
  have sc (a:Series K):M.cast (constants.cast a)=constants.cast (V.cast a):=BaseChange.mono V 0 a
  change M.cast (ThakurGauss.geometric _ t)=_
  rw [geo_natural,lin_natural,kernel_natural]
  simp only [sc,un,show ∀i,V.cast (X i)=X i from map_X C,show M.cast (X 1)=X 1 from map_X V 1]
  rfl

/-- An arbitrary exterior additive polynomial is normalized by a genuine
ground-field scalar. The reference exterior polynomial reduces to z. -/
theorem calibrated_symbol (A:Alphabet K) (C:ScalarMap K E) {p:Nat} (hp:1<p) (ch:HasCharacteristic p K)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) (eo:(1:E)≠0) (ed:DomainLaw E)
    (fr:Frobenius (Series (Series E)) A.elems.length)
    (d k:Nat) {packets:List Nat} (best:Least p A.elems.length (k+1) d packets)
    (N t:Nat) (pos:0<N) (long:k+packets.sum<t+1) (W:Nat→Series E) :
    let q:=A.elems.length;let Q:=q^d;let B:=fun i=>X (K:=E) (i+1);let index:=k+packets.sum+1
    let g:=(normTrace q B d*(outerModel q d N t B W (X 1)).coeff k).coeff (offsetCost 0 packets)
    ∃c:K, g=if Q∣index then (outerOrigin q N t W (X 1)).coeff (index/Q-1)*C.cast c else 0:=by
  let B:=fun i=>X (K:=E) (i+1)
  let q:=A.elems.length
  let index:=k+packets.sum+1
  let U:=unitWeight E
  let v:=offsetCost 0 packets
  let V:=BaseChange.seriesMap C
  let BK:=fun i=>X (K:=K) (i+1)
  let P:=outerModel q d N t BK (unitWeight K) (X 1)
  let c:=(normTrace q BK d*P.coeff k).coeff v
  obtain ⟨z,first,second⟩:=model_symbols A C hp ch one hd hq eo ed fr B
    (fun i=>(mono_initial eo (i+1)).ord) d k best N t W U
  have ground:normTrace q B d*(outerModel q d N t B U (X 1)).coeff k=V.cast (normTrace q BK d*P.coeff k):=by
    rw [V.mul,normalizer_cast,show (fun i=>V.cast (BK i))=B from funext (fun i=>map_X C (i+1))]
    congr 1
    exact (congrArg (fun G:Series (Series E)=>G.coeff k) (ground_model C q d N t)).symm
  dsimp only at first second ⊢
  refine ⟨c,?_⟩
  by_cases dv:q^d∣index
  · rw [if_pos dv] at first second ⊢
    rw [unit_origin q N t pos,geometric_X_coeff _ _ (by
      change index/(q^d)-1≤t;have h:=Nat.div_le_self index (q^d);dsimp only [index] at *;omega),one_mul,ground] at second
    exact first.trans (congrArg (_*·) second.symm)
  · rw [if_neg dv,zero_mul] at first;rw [if_neg dv];exact first

end MZV.ThakurGauss
