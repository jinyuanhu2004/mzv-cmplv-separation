import ThakurPerturbedDepth
import ThakurFrobeniusPeriods

namespace MZV.Thakur.FrobeniusDescent
open CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical CarlitzSubspace FieldMoments FiniteFieldAverage Joint WordCuts
variable {K : Type u} [CutoffRing K]

theorem scale_block {p q f : Nat} (size : q=p^(f+1)) (u : Nat) : p^(f*u)*p^u=q^u := by
  rw [size,←Nat.pow_mul,←Nat.pow_add,Nat.succ_mul]

theorem scale_positive {r : Nat} (hr : 0<r) {w : Word} (pos : Positive w) : Positive (w.map (r*·)) := by
  intro a ha;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp ha;exact Nat.mul_pos hr (pos _ hs)

structure MixedDouble (A : Alphabet K) (P : Word) (a c : Nat) : Prop where
  positive : Positive P
  head : 0<a
  terminal : 0<c
  prefixPeriods : Weak.PrefixPeriods A P
  tail : Weak.Eulerian A [c]
  mixed : Weak.MixedPeriod A P a [c]

theorem MixedDouble.raise {A : Alphabet K} (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length) (j : Nat)
    {P : Word} {a c : Nat} (data : MixedDouble A P a c) :
    MixedDouble A (P.map (p^j*·)) (p^j*a) (p^j*c) := by
  have sp : 0<p^j:=Nat.pow_pos (by have :=hp.1;omega)
  have tpos : Positive [c]:=fun z hz=>(List.mem_singleton.mp hz) ▸ data.terminal
  have apos : Positive [a,c]:=fun z hz=>by
    rcases List.mem_cons.mp hz with e|m
    · exact e ▸ data.head
    · exact tpos z m
  exact ⟨scale_positive sp data.positive,Nat.mul_pos sp data.head,Nat.mul_pos sp data.terminal,
    (prefixes_frobenius A one hd hp size hq _ data.positive j).mpr data.prefixPeriods,
    (eulerian_frobenius A one hd hp size hq [c] tpos j).mpr data.tail,
    (mixed_period_frobenius A one hd hp size hq P [c] a j data.positive apos).mpr data.mixed⟩

/-- All hypotheses of the normalized two-node obstruction are obtained by
raising the actual periods to one common p-power. -/
theorem normalized_mixed {A : Alphabet K} (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    {P : Word} {a c j u Q L : Nat} (data : MixedDouble A P a c)
    (scale : A.elems.length^(j+1)*p^u=Q) (head : a+p^u=Q) (gap : 0<L)
    (order : (A.elems.length-1)*Q≤c)
    (weight : L+(a+(P.sum+c))=A.elems.length*Q) (div : A.elems.length-1∣a+(P.sum+c)) :
    let q:=A.elems.length; let S:=p^(f*u); let N:=j+u
    let W:=P.map (S*·); let k:=S*a-1; let h:=S*p^u
    MixedDouble A W (k+1) (S*c) ∧ (∃t,h=p^t) ∧
    q^(j+1)*h=q^(N+1) ∧ k+1+h=q^(N+1) ∧ 0<S*L ∧
    (q-1)*q^(N+1)≤S*c+1 ∧ S*L+(k+1+(W.sum+S*c))=q^(N+2) ∧
    (q-1∣k+1+(W.sum+S*c)) := by
  let q:=A.elems.length
  let S:=p^(f*u)
  have pos : 0<S:=Nat.pow_pos (by have :=hp.1;omega)
  have a0 : 0<S*a:=Nat.mul_pos pos data.head
  have a1 : S*a-1+1=S*a:=by omega
  have hq1 : 1<A.elems.length:=by omega
  have ds:=data.raise one hd hp size hq1 (f*u)
  have hh : S*p^u=q^u:=scale_block size u
  have qpow : S*Q=q^(j+u+1):=by
    rw [←scale,Nat.mul_left_comm,hh,←Nat.pow_add,show j+1+u=j+u+1 by omega]
  have composition : q^(j+1)*(S*p^u)=q^(j+u+1):=by rw [hh,←Nat.pow_add,show j+1+u=j+u+1 by omega]
  dsimp only
  change MixedDouble A _ (S*a-1+1) _ ∧ _
  rw [a1]
  refine ⟨ds,⟨f*u+u,(Nat.pow_add ..).symm⟩,composition,?_,Nat.mul_pos pos gap,?_,?_,?_⟩
  · rw [←Nat.mul_add,head,qpow]
  · have b:=Nat.mul_le_mul_left S order
    rw [Nat.mul_left_comm,qpow] at b
    exact Nat.le_trans b (Nat.le_succ _)
  · change S*L+(S*a+((P.map (S*·)).sum+S*c))=q^(j+u+2)
    rw [scaled_sum,←Nat.mul_add,←Nat.mul_add,←Nat.mul_add,weight,Nat.mul_left_comm,qpow]
    exact (Nat.pow_succ' (n:=j+u+1) (m:=q)).symm
  · change q-1∣S*a+((P.map (S*·)).sum+S*c)
    rw [scaled_sum,←Nat.mul_add,←Nat.mul_add]
    exact Nat.dvd_trans div (Nat.dvd_mul_left ..)

theorem scaled_gap (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    {P : Word} {a c j u Q L : Nat} (data : MixedDouble A P a c)
    (scale : A.elems.length^(j+1)*p^u=Q) (head : a+p^u=Q) (gap : 0<L)
    (order : (A.elems.length-1)*Q≤c)
    (weight : L+(a+(P.sum+c))=A.elems.length*Q) (div : A.elems.length-1∣a+(P.sum+c)) :
    ∃b,p^(f*u)*L=A.elems.length^b := by
  let S:=p^(f*u)
  obtain ⟨d,hpwr,s,h,l,r,w,e⟩:=normalized_mixed one hd hp size hq data scale head gap order weight div
  exact ThakurGauss.mixed_gap_is_power one hd A hp size hq _ d.positive (S*a-1) _ (j+u) j _ _ d.terminal
    d.prefixPeriods d.tail d.mixed hpwr s h l r w e

/-- Removal of the q-power normalization in the bound for a perturbed
Eulerian double. Here the scale D=p^u is completely arbitrary. -/
theorem double_perturbation (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length) (u d : Nat) :
    let q:=A.elems.length;let D:=p^u;let e:=q-1;let c:=e*(q*D)+d
    0<d→d<D→Weak.Eulerian A [c]→Weak.Eulerian A [e*D,c]→e*D≤q*d := by
  dsimp only
  let q:=A.elems.length
  let S:=p^(f*u)
  let D:=p^u
  let e:=q-1
  let a:=e*D
  let c:=e*(q*D)+d
  intro pd small eu full
  have pq : 0<q:=by dsimp[q];omega
  have ep : 0<e:=by dsimp[e,q];omega
  have p0 : 0<p:=Nat.lt_trans (by decide) hp.1
  have sp : 0<S:=Nat.pow_pos p0
  have dp : 0<D:=Nat.pow_pos p0
  have pa : 0<a:=Nat.mul_pos ep dp
  have pc : 0<c:=Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_add_of_pos_right pd)
  have eud := (eulerian_frobenius A one hd hp size (by omega) [c] (fun x h=>(List.mem_singleton.mp h) ▸ pc) (f*u)).mpr eu
  have fd := (eulerian_frobenius A one hd hp size (by omega) [a,c] (by
    intro x h;rcases List.mem_cons.mp h with he|hc
    · exact he ▸ pa
    · exact (List.mem_singleton.mp hc) ▸ pc) (f*u)).mpr full
  change Weak.Eulerian A [S*c] at eud
  change Weak.Eulerian A [S*a,S*c] at fd
  have scale : S*D=q^u:=scale_block size u
  have az : S*a=e*q^u := by dsimp[a];rw [Nat.mul_left_comm,scale]
  have cz : S*c=e*(q*q^u)+S*d := by dsimp[c];rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm S q,scale]
  rw [az,cz] at fd
  rw [cz] at eud
  have le:=ThakurGauss.normalized_double_perturbation A one hd hp size hq u (S*d) (Nat.mul_pos sp pd)
    (scale ▸ Nat.mul_lt_mul_of_pos_left small sp) eud fd
  change e*q^u≤q*(S*d) at le
  rw [←scale,Nat.mul_left_comm e S,Nat.mul_left_comm q S] at le
  exact Nat.le_of_mul_le_mul_left le sp

end MZV.Thakur.FrobeniusDescent
