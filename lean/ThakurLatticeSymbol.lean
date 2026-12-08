import ThakurRankSampleIndex
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients Packets GeneralGrowth CarlitzPellarin
variable {K:Type u} {E:Type v} [CutoffRing K] [CutoffRing E]

private theorem pad_poly (g:Nat→E) (n m:Nat) (le:n≤m) (v:Series E) :
    poly (fun i=>if i<n then g i else 0) m v=poly g n v := by
  induction m with
  | zero=>rw [show n=0 by omega];rfl
  | succ m ih=>
    by_cases eq:n=m+1
    · rw [eq];apply degree_eq;intro i hi;dsimp only;rw [if_pos hi]
    · change poly _ m v+constants.cast (if m<n then g m else 0)*_=_
      rw [if_neg (by omega),constants.zero,zero_mul,add_zero,ih (by omega)]

/-- One common truncation suffices to evaluate the leading symbols of
two invariant polynomials. Their normalizing factor is identical. -/
theorem invariant_samples (A:Alphabet K) (C:ScalarMap K E) {p:Nat} (hp:1<p) (ch:HasCharacteristic p K)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) (eo:(1:E)≠0) (ed:DomainLaw E)
    (fr:Frobenius (Series (Series E)) A.elems.length) (b:Nat→Series E) (ord:∀i,HasXOrder (b i) (i+1))
    (d k:Nat) {packets:List Nat} (best:Least p A.elems.length (k+1) d packets)
    (P S:Series (Series E)→Series (Series E))
    (pP:PolyFun (Series E) P) (pS:PolyFun (Series E) S)
    (invP:∀i,i<d→∀a∈A.elems,∀z,P (z-(comp constants (comp constants C)).cast a*constants.cast (b i))=P z)
    (invS:∀i,i<d→∀a∈A.elems,∀z,S (z-(comp constants (comp constants C)).cast a*constants.cast (b i))=S z) :
    let prod:=fun (F:Series (Series E)→Series (Series E))=>F (X 1)*latticeTest A.elems.length (fun i=>constants.cast (b i)) d (X 1)
    ∃c:E, (normTrace A.elems.length b d*(P (X 1)).coeff k).coeff (offsetCost 0 packets)=
      (((prod P).coeff (k+packets.sum)).coeff 0)*c ∧
      (normTrace A.elems.length b d*(S (X 1)).coeff k).coeff (offsetCost 0 packets)=
      (((prod S).coeff (k+packets.sum)).coeff 0)*c := by
  let q:=A.elems.length
  let ts:=latticeTest q (fun i=>constants.cast (b i)) d
  let xs:=(List.range d).map b
  obtain ⟨u,n,pu⟩:=polyfun_mul pP (test_poly q b d)
  obtain ⟨v,m,pv⟩:=polyfun_mul pS (test_poly q b d)
  let B:=max (max n m) (k+packets.sum+1)
  have room:k+packets.sum<B:=Nat.lt_of_lt_of_le (by omega:k+packets.sum<k+packets.sum+1) (Nat.le_max_right ..)
  have ol (i:Fin xs.length):HasXOrder xs[i] (i.val+1):=by
    have lt:i.val<d:=by simpa [xs] using i.isLt
    simpa [xs,List.getElem_range,lt] using ord i.val
  obtain ⟨c,funct⟩:=rank_functional A C hp ch one hd hq eo ed xs ol B k (by simpa [xs] using best)
  refine ⟨c,?_⟩
  have common (F:Series (Series E)→Series (Series E)) (g:Nat→Series E) (N:Nat) (lim:N≤B)
      (rep:(fun z=>F z*ts z)=poly g N)
      (inv:∀i,i<d→∀a∈A.elems,∀z,F (z-(comp constants (comp constants C)).cast a*constants.cast (b i))=F z):
      (normTrace q b d*(F (X 1)).coeff k).coeff (offsetCost 0 packets)=
        (((F (X 1)*ts (X 1)).coeff (k+packets.sum)).coeff 0)*c:=by
    let G:=fun i=>if i<N then g i else 0
    have eg:poly G B=fun z=>F z*ts z:=by funext z;rw [show poly G B z=poly g N z from pad_poly g N B lim z];exact congrFun rep.symm z
    have tr:=trace_coefficients A (comp constants C) b d G B k (by omega)
    rw [eg,trace_test_times A _ one hd fr _ d F inv,←normalizer_cast constants,mul_comm (F (X 1))] at tr
    change (monomial 0 (normTrace q b d)*F (X 1)).coeff k=_ at tr
    rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero] at tr
    have tog:=congrArg (fun z:Series (Series E)=>z.coeff (k+packets.sum)) (congrFun eg (X 1))
    change (poly G B (X 1)).coeff (k+packets.sum)=_ at tog
    rw [coeff_poly,if_pos room] at tog
    rw [tr,funct G,tog]
  exact ⟨common P u n (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) pu invP,
    common S v m (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) pv invS⟩

end MZV.ThakurGauss
