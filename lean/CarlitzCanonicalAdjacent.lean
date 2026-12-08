import CarlitzCanonicalDepth

/-! For adjacent canonical depths, a single first packet controls all degrees. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments Joint Packets GeneralGrowth WordCuts

private theorem no_carry_to_multiple {p : Nat} (hp : 1<p) (h e C : Nat)
    (pe : 0<e) (pc : 0<C) (le : C≤p^h) (i : Nat) :
    digit p (C-1) i+digit p (e*p^h-C) i<p := by
  let T := p^h
  have pt : 0<T := Nat.pow_pos (by omega)
  have eT : e*T=(e-1)*T+T := by rw [←Nat.succ_mul];congr 1;omega
  have split : e*p^h-C=(T-1-(C-1))+T*(e-1) := by rw [Nat.mul_comm T,eT];omega
  have lo : T-1-(C-1)<T := by omega
  rw [split,ImpurePackets.digit_block hp h _ (e-1) i lo]
  by_cases hi : i<h
  · rw [if_pos hi,complement_digit hp h (by omega) i hi]
    have : digit p (C-1) i<p := Nat.mod_lt _ (by omega)
    omega
  · have pw : T≤p^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [if_neg hi,show digit p (C-1) i=0 by simp [digit,Nat.div_eq_of_lt (by omega : C-1<p^i)]]
    rw [Nat.zero_add]
    exact Nat.mod_lt _ (by omega : 0<p)

/-- Grow any small first packet into a full rank-d allocation. -/
theorem extend_packet {p f H a k : Nat} (hp : 1<p) (hq : 1<p^f) (powH : ∃ j,H=p^j)
    (pa : 0<a) (ea : p^f-1∣a) (first : admissible p (p^f) a [k]) (small : a+k≤(p^f-1)*H) (d : Nat) :
    ∃ ks,ks.length=d+1 ∧ admissible p (p^f) a ks ∧ (p^f-1)∣a+ks.sum ∧
      a+ks.sum≤(p^f-1)*H*(p^f)^d ∧ (d+1)*a+offsetCost 0 ks ≤ H*((p^f)^(d+1)-1) := by
  let q := p^f
  let e := q-1
  obtain ⟨j,rfl⟩ := powH
  let H := p^j
  have qpos : 0<q := by dsimp [q];omega
  have Hpos : 0<H := Nat.pow_pos (by omega)
  induction d with
  | zero =>
    refine ⟨[k],rfl,first,?_,?_,?_⟩
    · simpa using Nat.dvd_add ea first.1.2
    · simpa using small
    · simpa [offsetCost,Nat.mul_comm] using small
  | succ d ih =>
    obtain ⟨ks,len,adm,dv,bnd,order⟩ := ih
    let C := a+ks.sum
    let t := j+f*(d+1)
    let T := p^t
    have exp : T=H*q^(d+1) := by dsimp [T,t,H,q];rw [Nat.pow_add,Nat.pow_mul]
    have Tpos : 0<T := Nat.pow_pos (by omega)
    have Q : q^(d+1)=q^d*q := Nat.pow_succ ..
    have Csmall : C<T := by
      have lt := Nat.mul_lt_mul_of_pos_right (show e<q by dsimp [e];omega)
        (Nat.mul_pos Hpos (Nat.pow_pos qpos) : 0<H*q^d)
      rw [exp,Q]
      change C≤e*H*q^d at bnd
      calc
        C ≤ e*H*q^d := bnd
        _ = e*(H*q^d) := Nat.mul_assoc ..
        _ < q*(H*q^d) := lt
        _ = H*(q^d*q) := by ac_rfl
    let u := e*T-C
    have Tle : T≤e*T := Nat.le_mul_of_pos_left _ (by dsimp [e,q];omega)
    have upos : 0<u := by dsimp [u];omega
    have udvd : e∣u := Nat.dvd_sub (Nat.dvd_mul_right _ _) dv
    have fill : a+(u::ks).sum=e*T := by change a+(u+ks.sum)=e*T;dsimp [u,C];omega
    have whole : admissible p q a (u::ks) := by
      apply ImpurePackets.insert hp pa ks adm u upos udvd
      intro i
      change digit p (a-1+ks.sum) i+digit p (e*p^t-C) i<p
      rw [show a-1+ks.sum=C-1 by dsimp [C];omega]
      exact no_carry_to_multiple hp t e C (by dsimp [e,q];omega) (by dsimp [C];omega) (by omega) i
    refine ⟨u::ks,by simp [len],whole,fill ▸ Nat.dvd_mul_right _ _,?_,?_⟩
    · rw [fill,exp,Nat.mul_assoc];exact Nat.le_refl _
    · rw [ImpurePackets.cost_cons,Nat.succ_mul]
      have dsum : H*(q^(d+1)-1)+e*T = H*(q^(d+1+1)-1) := by
        rw [exp,show e*(H*q^(d+1))=H*(e*q^(d+1)) by ac_rfl,←Nat.mul_add]
        congr 1
        have pq : 0<q^(d+1) := Nat.pow_pos qpos
        have add : e*q^(d+1)+q^(d+1)=q^(d+1+1) := by rw [←Nat.succ_mul,show e.succ=q by dsimp [e,q];omega,←Nat.pow_succ']
        omega
      change (d+1)*a+a+((u::ks).sum+offsetCost 0 ks)≤H*(q^(d+1+1)-1)
      change (d+1)*a+offsetCost 0 ks ≤ H*(q^(d+1)-1) at order
      omega

private theorem initial_bits {p f : Nat} (hp : 1<p) (hq : 1<p^f) {a H : Nat}
    (pa : 0<a) (powH : ∃ j,H=p^j) (range : a≤H ∨ (3≤p ∧ a≤2*H)) (i : Nat) :
    digit p (a-1) i+digit p ((p^f-1)*H-a) i<p := by
  obtain ⟨j,rfl⟩ := powH
  let H := p^j
  let q := p^f
  let e := q-1
  by_cases low : a≤H
  · exact no_carry_to_multiple hp j e a (by dsimp [e,q];omega) pa low i
  have odd : 3≤p := range.resolve_left low |>.1
  have aH : a≤2*H := range.resolve_left low |>.2
  have Hpos : 0<H := Nat.pow_pos (by omega)
  have pf : 0<f := by by_cases ef : f=0 <;> simp_all <;> omega
  have pq : p≤q := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<p) (by omega : 1≤f)
  have qe : 2≤e := by dsimp [e];omega
  let L := a-1-H
  have lp : L<H := by dsimp [L];omega
  have al : a-1=L+H*1 := by rw [Nat.mul_one];dsimp [L];omega
  have eH : e*H=2*H+(e-2)*H := by rw [←Nat.add_mul];congr 1;omega
  have kl : e*H-a=H-1-L+H*(e-2) := by rw [eH,Nat.mul_comm H];dsimp [L];omega
  change digit p (a-1) i+digit p (e*H-a) i<p
  rw [al,kl,ImpurePackets.digit_block hp j L 1 i lp,
    ImpurePackets.digit_block hp j (H-1-L) (e-2) i (by omega)]
  by_cases ij : i<j
  · simp only [if_pos ij]
    change digit p L i+digit p (p^j-1-L) i<p
    rw [complement_digit hp j lp i ij]
    have bd : digit p L i<p := Nat.mod_lt _ (by omega)
    omega
  · simp only [if_neg ij]
    by_cases eq : i-j=0
    · have dv : p∣q := by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
        change p∣p^(n+1)
        rw [Nat.pow_succ'];exact Nat.dvd_mul_right _ _
      obtain ⟨c,hc⟩ := dv
      have pc : 0<c := by by_cases z : c=0 <;> simp_all <;> omega
      have exp : p*(c-1)+p=q := by rw [←Nat.mul_succ];calc
                                      _ = p*c := by congr 1;omega
                                      _ = q := hc.symm
      have dec : e-2=(p-3)+p*(c-1) := by dsimp [e];omega
      rw [eq];simp only [digit,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt hp,dec,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : p-3<p)]
      omega
    · have pw : 1<p^(i-j) := Nat.lt_of_lt_of_le hp
          (by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤i-j by omega))
      rw [show digit p 1 (i-j)=0 by simp [digit,Nat.div_eq_of_lt pw],Nat.zero_add]
      exact Nat.mod_lt _ (by omega : 0<p)

variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (dom : DomainLaw K)

/-- The degree-one bound propagates to all degrees, at the same geometric
scale. -/
theorem adjacent_head_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length)
    {a H : Nat} (powH : ∃ j,H=p^j) (pa : 0<a) (ea : A.elems.length-1∣a)
    (first : degreeOrder A one dom a 1≤(A.elems.length-1)*H) (d : Nat) :
    degreeOrder A one dom a (d+1)≤H*(A.elems.length^(d+1)-1) := by
  let q := A.elems.length
  have ch := characteristic_of_prime_power A one dom hp size
  obtain ⟨xs,least⟩ := least_from_finite hp.1 pa minimum (has_admissible A hp.1 hq ch one dom a 1 pa)
  have eq1 := unique_order (degreeOrder_spec A one dom pa 1) (order_from_least A hp.1 hq ch one dom pa least)
  obtain ⟨k,hk⟩ : ∃ k,xs=[k] := by
    have len := least.len
    cases xs with
    | nil => simp at len
    | cons k ts => cases ts with
                   | nil => exact ⟨k,rfl⟩
                   | cons x ws => simp at len
  subst xs
  have bound : a+k≤(q-1)*H := by
    change a+k≤(A.elems.length-1)*H
    simpa [eq1,offsetCost] using first
  obtain ⟨ys,len,adm,_,_,small⟩ := extend_packet hp.1 (size ▸ hq) powH pa (size ▸ ea)
    (size ▸ least.good) (size ▸ bound) d
  rw [←size] at adm small
  obtain ⟨zs,leastD⟩ := least_from_finite hp.1 pa minimum ⟨ys,len,adm⟩
  have eqD := unique_order (degreeOrder_spec A one dom pa (d+1)) (order_from_least A hp.1 hq ch one dom pa leastD)
  rw [eqD]
  exact Nat.le_trans (Nat.add_le_add_left (leastD.least ys len adm) _) small

/-- Explicit first-order test. For odd characteristic this permits a≤2H,
with the strict endpoint a<(q−1)H. In all characteristics a≤H suffices. -/
theorem small_first (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length)
    {a H : Nat} (powH : ∃ j,H=p^j) (pa : 0<a) (ea : A.elems.length-1∣a)
    (range : a≤H ∨ (3≤p ∧ a≤2*H)) (strict : a<(A.elems.length-1)*H) :
    degreeOrder A one dom a 1≤(A.elems.length-1)*H := by
  let q := A.elems.length
  let k := (q-1)*H-a
  have adm : admissible p q a [k] := ⟨⟨by dsimp [k,q];omega,Nat.dvd_sub (Nat.dvd_mul_right _ _) ea⟩,
    fun i => by simpa only [k,q,size] using initial_bits hp.1 (size ▸ hq) pa powH range i,trivial⟩
  have ch := characteristic_of_prime_power A one dom hp size
  obtain ⟨xs,least⟩ := least_from_finite hp.1 pa minimum ⟨[k],rfl,adm⟩
  have ord := unique_order (degreeOrder_spec A one dom pa 1) (order_from_least A hp.1 hq ch one dom pa least)
  have bd := least.least [k] rfl adm
  simp [offsetCost] at bd
  dsimp [k,q] at bd
  rw [ord,Nat.one_mul];omega

/-- Separation of adjacent canonical residuals with their arbitrary common
prefix follows from a numerical test on the degree-one sum of the shallower head. -/
theorem adjacent_of_first (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length)
    {H g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sh : ∃ k,A.elems.length*H=A.elems.length^k*g) (lh : ∃ k,H=A.elems.length^k*h)
    (sg : g<A.elems.length*H) (long : h<H) (ea : A.elems.length-1∣a)
    (first : degreeOrder A one dom a 1≤(A.elems.length-1)*H) (r : Nat) (u : Word) :
    ¬Linked (zeta A) (u++a::word A.elems.length (A.elems.length*H) g r)
      (u++b::word A.elems.length H h (r+1)) := by
  intro rel
  let q := A.elems.length
  let v := degreeOrder A one dom
  let S := a::word q (q*H) g r
  let T := b::word q H h (r+1)
  have pa : 0<a := rel.2.2.1 a (List.mem_append_right u (List.mem_cons_self ..))
  have pb : 0<b := rel.2.2.2.1 b (List.mem_append_right u (List.mem_cons_self ..))
  have pu : Positive u := fun x hx => rel.2.2.1 x (List.mem_append_left _ hx)
  have grow := degree_growth_of_carlitz_sheats A hp size hq one dom minimum
  have powH : ∃ j,H=p^j := by
    obtain ⟨k,hk⟩ := lh;obtain ⟨j,hj⟩ := hh;exact ⟨f*k+j,by rw [hk,hj,size,Nat.pow_add,Nat.pow_mul]⟩
  have st := canonical_stair one dom A hp size hq hg sh sg r
  have tt := canonical_stair one dom A hp size hq hh lh long (r+1)
  have bd := adjacent_head_bound one dom A hp size hq minimum powH pa ea first r
  have step := grow b pb 0 (r+1+1) (by omega)
  rw [degreeOrder_zero A one dom pb] at step
  have bare : minChainOrder v S<minChainOrder v T := by
    change v a (word q (q*H) g r).length+minChainOrder v (word q (q*H) g r)<
      v b (word q H h (r+1)).length+minChainOrder v (word q H h (r+1))
    rw [word_length,word_length,st,tt]
    change v a (r+1)+stair q ((q*H)*q^r) (q*H) r<
      v b (r+1+1)+(H*q^(r+1)-H+stair q (H*q^(r+1)) (q*H) r)
    rw [show (q*H)*q^r=H*q^(r+1) by rw [Nat.pow_succ];ac_rfl]
    change v a (r+1)≤H*(q^(r+1)-1) at bd
    rw [Nat.mul_sub,Nat.mul_one] at bd
    change 0<v b (r+1+1) at step
    omega
  have lt := prepend_order v grow u S T pu (by simp [S,T]) bare
  have os := zeta_order A one dom grow _ rel.1 rel.2.2.1
  have ot := zeta_order A one dom grow _ rel.2.1 rel.2.2.2.1
  apply Nat.ne_of_lt lt
  rcases rel.2.2.2.2 with ⟨_,nz,e⟩|⟨_,nz,e⟩
  · exact order_eq_of_scaled dom nz os ot e
  · exact (order_eq_of_scaled dom nz ot os e).symm

end MZV.CarlitzCanonical
