import ThakurGaussTheorem
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open PacketCoefficients Packets GeneralGrowth
variable {K : Type u} {T : Type v} [CutoffRing K] [CutoffRing T]

private theorem avg_additive (A:Alphabet K) (C:ScalarMap K T) (x:T) (g h:Nat→T) (B k:Nat) :
    avg A C x (fun i=>g i+h i) B k=avg A C x g B k+avg A C x h B k := by
  unfold avg;rw [←ds_add];apply degree_eq;intro t _;by_cases e:k≤t
  · simp only [if_pos e,mul_add]
  · simp only [if_neg e,zero_add]

private theorem iter_additive (A:Alphabet K) (C:ScalarMap K T) (xs:List T) (g h:Nat→T) (B k:Nat) :
    iterAvg A C B (fun i=>g i+h i) xs k=iterAvg A C B g xs k+iterAvg A C B h xs k := by
  induction xs generalizing k with
  | nil=>rfl
  | cons x xs ih=>change avg A C x _ B k=_;rw [funext ih,avg_additive];rfl

private theorem iter_linear (A:Alphabet K) (C:ScalarMap K T) (xs:List T) (g:Nat→T) (b:T) (B k:Nat) :
    iterAvg A C B (fun i=>b*g i) xs k=b*iterAvg A C B g xs k := by
  induction xs generalizing k with
  | nil=>rfl
  | cons x xs ih=>
    change avg A C x _ B k=b*avg A C x _ B k
    rw [funext ih];unfold avg
    have eq (f:Nat→T) (n:Nat) : b*degreeSum f n=degreeSum (fun i=>b*f i) n:=by
      induction n with
      | zero=>exact mul_zero _
      | succ n ih=>rw [degreeSum,mul_add,ih];rfl
    rw [eq];apply degree_eq;intro t _;by_cases e:k≤t
    · simp only [if_pos e,←mul_assoc];rw [mul_comm _ b];simp only [mul_assoc]
    · rw [if_neg e,if_neg e,mul_zero]

/-- At the exact Sheats minimum the rank trace uses only the constant
coefficient at the single terminal index k+sum packets. -/
theorem rank_sample (A:Alphabet K) (C:ScalarMap K T) {p:Nat} (hp:1<p) (ch:HasCharacteristic p K)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) (eo:(1:T)≠0) (ed:DomainLaw T)
    (xs:List (Series T)) (ord:∀i:Fin xs.length,HasXOrder xs[i] (i.val+1))
    (B k:Nat) {packets:List Nat} (best:Least p A.elems.length (k+1) xs.length packets) (g h:Nat→Series T)
    (eq:(g (k+packets.sum)).coeff 0=(h (k+packets.sum)).coeff 0) :
    (iterAvg A (comp constants C) B g xs k).coeff (offsetCost 0 packets)=
    (iterAvg A (comp constants C) B h xs k).coeff (offsetCost 0 packets) := by
  let v:=offsetCost 0 packets
  let diff:=fun i=>g i-h i
  have vanish:(iterAvg A (comp constants C) B diff xs k).coeff v=0:=by
    apply Classical.byContradiction;intro nz
    obtain ⟨ks,u,len,adm,le,nz'⟩:=rank_packets A C hp ch one hd hq eo ed xs 0
      (by simpa only [Nat.zero_add] using ord) diff B k v nz
    have lb:=best.least ks len adm
    change offsetCost 0 ks+u≤offsetCost 0 packets at le
    have same:=best.unique ks len adm (by omega)
    subst ks;have z:u=0:=by omega
    subst u;apply nz';change (g (k+packets.sum)).coeff 0-(h (k+packets.sum)).coeff 0=0
    rw [eq,sub_eq_add_neg,add_neg]
  have rep : g=fun i=>diff i+h i:=funext (fun i=>(sub_plus (g i) (h i)).symm)
  rw [rep,iter_additive]
  change (iterAvg _ _ _ diff _ _).coeff v+_=_
  rw [vanish,zero_add]

/-- The leading coefficient is a scalar multiple independent of the input
polynomial of its single constant-term sample, for an arbitrary finite alphabet. -/
theorem rank_functional (A:Alphabet K) (C:ScalarMap K T) {p:Nat} (hp:1<p) (ch:HasCharacteristic p K)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) (eo:(1:T)≠0) (ed:DomainLaw T)
    (xs:List (Series T)) (ord:∀i:Fin xs.length,HasXOrder xs[i] (i.val+1))
    (B k:Nat) {packets:List Nat} (best:Least p A.elems.length (k+1) xs.length packets) :
    ∃ c:T,∀g:Nat→Series T,(iterAvg A (comp constants C) B g xs k).coeff (offsetCost 0 packets)=
      (g (k+packets.sum)).coeff 0*c := by
  let U:=fun i:Nat=>if i=k+packets.sum then (1:Series T) else 0
  refine ⟨(iterAvg A (comp constants C) B U xs k).coeff (offsetCost 0 packets),?_⟩
  intro g
  let a:=(g (k+packets.sum)).coeff 0
  rw [rank_sample A C hp ch one hd hq eo ed xs ord B k best g (fun i=>constants.cast a*U i) (by
    change a=(constants.cast a*(if k+packets.sum=k+packets.sum then (1:Series T) else 0)).coeff 0
    rw [if_pos rfl,mul_one];rfl),iter_linear]
  change (monomial 0 a*_).coeff _=_
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]

end MZV.ThakurGauss
