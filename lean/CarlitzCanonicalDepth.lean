import CarlitzCanonicalOrders

/-! Exact minimum-chain orders for canonical tails and separation for a depth gap
of at least two in the bounded-head range. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments Joint GeneralGrowth WordCuts

def stair (q V : Nat) (B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (V-B)+stair q V (q*B) n

@[simp] theorem suffix_length (q B r : Nat) : (suffix q B r).length=r := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih => simp [suffix,ih]

@[simp] theorem word_length (q B g r : Nat) : (word q B g r).length=r+1 := by simp [word]

variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (dom : DomainLaw K)

theorem canonical_stair (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ j,g=p^j) (ratio : ∃ k,B=A.elems.length^k*g)
    (strict : g<B) (r : Nat) :
    minChainOrder (degreeOrder A one dom) (word A.elems.length B g r)=
    stair A.elems.length (B*A.elems.length^r) B r := by
  let q := A.elems.length
  let v := degreeOrder A one dom
  induction r generalizing B g with
  | zero =>
    change degreeOrder A one dom (B-g) 0+0=0
    rw [degreeOrder_zero A one dom (by omega)]
  | succ r ih =>
    have power : ∃ j,B=p^j := by
      obtain ⟨k,hk⟩ := ratio;obtain ⟨j,hj⟩ := hg
      exact ⟨f*k+j,by rw [hk,hj,size,Nat.pow_add,Nat.pow_mul]⟩
    have ratio' : ∃ k,q*B=A.elems.length^k*B := ⟨1,by simp [q]⟩
    have gt : B<q*B := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1<q from hq) (by omega : 0<B)
    have rec := ih power ratio' gt
    change minChainOrder v (word q (q*B) B r)=stair q ((q*B)*q^r) (q*B) r at rec
    change v (B-g) (word q (q*B) B r).length + minChainOrder v (word q (q*B) B r)=
      (B*q^(r+1)-B)+stair q (B*q^(r+1)) (q*B) r
    rw [word_length,rec,show q*B*q^r=B*q^(r+1) by rw [Nat.pow_succ];ac_rfl]
    rw [show v (B-g) (r+1)=B*q^(r+1) - B by
      rw [show v (B-g) (r+1)=q^(r+1)*B-B from canonical_order one dom A hp size hq hg ratio strict _,Nat.mul_comm]]

theorem stair_tail_le (q V B r m : Nat) : stair q V (q^m*B) r ≤ stair q V B (m+r) := by
  induction m generalizing B with
  | zero => simp
  | succ m ih =>
    rw [show m+1+r=(m+r)+1 by omega,stair,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih (q*B)) (Nat.le_add_left ..)

theorem depth_margin {q L : Nat} (ge : 3≤q) (pos : 0<L) (r : Nat) :
    let V := (q*(q*L))*q^r
    ellDegree q (r+1)*((q+1)*L)<(V-L)+(V-q*L) := by
  let V := q*(q*L)*q^r
  let e := q-1
  let H := (q+1)*L
  let C := ellDegree q (r+1)*H
  let D := (V-L)+(V-q*L)
  have pe : 0<e := by dsimp [e];omega
  have pH : 0<H := Nat.mul_pos (by omega) pos
  have cov : L≤q*L := Nat.le_mul_of_pos_left _ (by omega)
  have cov' : q*L≤V := by
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<q))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<q)))
  have sum : D+H=2*V := by
    change (V-L)+(V-q*L)+(q+1)*L=2*V
    rw [Nat.add_mul,Nat.one_mul];omega
  have bound : e*C+q*H=(q+1)*V := by
    change e*(ellDegree q (r+1)*H)+q*H=_
    rw [←Nat.mul_assoc,←Nat.add_mul,CarlitzInterpolation.ell_cost (by omega : 1<q),Nat.pow_succ]
    dsimp [V,H];ac_rfl
  have ce : q+1≤e*2 := by dsimp [e];omega
  have top : (q+1)*V≤e*(2*V) := by exact (Nat.mul_assoc e 2 V) ▸ Nat.mul_le_mul_right _ ce
  rw [←sum,Nat.mul_add] at top
  have hh : q*H=e*H+H := by rw [←Nat.succ_mul];congr 1;dsimp [e];omega
  rw [hh] at bound
  have : e*C<e*D := by omega
  exact (Nat.mul_lt_mul_left pe).mp this

theorem head_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length) {a d : Nat}
    (pa : 0<a) (pd : 0<d) : degreeOrder A one dom a d≤ellDegree A.elems.length d*a := by
  have ord := degreeOrder_spec A one dom pa d
  by_cases pure : PureWeight p A.elems.length a
  · rw [CarlitzSubspace.pure_degree_factor A one dom hp size hq pure d] at ord
    exact Nat.le_of_eq (unique_order ord (degreeFactor_order one dom ..))
  · exact Nat.le_of_lt (ImpurePackets.impure_order_lt A hp size hq one dom minimum pa pd pure ord)

/-- The extra two terms of the longer staircase dominate the whole power-sum
order of the shorter outer head. More than two extra terms can be discarded. -/
theorem stair_gap {q B b : Nat} (hq : 3≤q) (positive : 0<b) (r m : Nat)
    (scale : B=q*(q*(q^m*b))) :
    ellDegree q (r+1)*((q+1)*(q^m*b))+stair q (B*q^r) B r <
      stair q (b*q^(m+(r+2))) b (m+(r+2)) := by
  let L := q^m*b
  let V := B*q^r
  have v : b*q^(m+(r+2))=V := by rw [Nat.pow_add,Nat.pow_succ,Nat.pow_succ];dsimp [V];rw [scale];ac_rfl
  rw [v]
  have mgn := depth_margin (L:=L) hq (Nat.mul_pos (Nat.pow_pos (by omega : 0<q)) positive) r
  change ellDegree q (r+1)*((q+1)*L)<(q*(q*L)*q^r-L)+(q*(q*L)*q^r-q*L) at mgn
  change B=q*(q*L) at scale
  rw [←scale] at mgn
  have lower := stair_tail_le q V b (r+2) m
  change (V-L)+((V-q*L)+stair q V (q*(q*L)) r) ≤ _ at lower
  rw [←scale] at lower
  change ellDegree q (r+1)*((q+1)*L)+stair q V B r < _
  change ellDegree q (r+1)*((q+1)*L)<(V-L)+(V-q*L) at mgn
  omega

theorem prepend_order (v : Nat → Nat → Nat) (inc : ∀ a,0<a → ∀ i j,i<j → v a i<v a j)
    (u s t : Word) (pu : Positive u) (len : s.length<t.length) (lt : minChainOrder v s<minChainOrder v t) :
    minChainOrder v (u++s)<minChainOrder v (u++t) := by
  induction u with
  | nil => exact lt
  | cons a u ih =>
    exact Nat.add_lt_add (inc a (pu a (List.mem_cons_self ..)) (u++s).length (u++t).length (by simp [len]))
      (ih (fun b hb => pu b (List.mem_cons_of_mem a hb)))

include one dom

/-- Unequal-depth canonical tails in the small-head range of the residual
comparison. The prefix, both p-power deficits, and the longer head are arbitrary.
The hypotheses on scales say that both tails have the same top B q^r. -/
theorem depth_gap_two (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (ge : 3≤A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length)
    {B C g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sb : ∃ k,B=A.elems.length^k*g) (sc : ∃ k,C=A.elems.length^k*h) (gb : g<B) (hc : h<C)
    (r m : Nat) (scaleB : B=A.elems.length*(A.elems.length*(A.elems.length^m*C)))
    (cap : a≤(A.elems.length+1)*(A.elems.length^m*C)) (u : Word) :
    ¬Linked (zeta A) (u++a::word A.elems.length B g r) (u++b::word A.elems.length C h (m+(r+2))) := by
  intro rel
  let q := A.elems.length
  let v := degreeOrder A one dom
  let S := a::word q B g r
  let T := b::word q C h (m+(r+2))
  have hq : 1<A.elems.length := by omega
  have posA : 0<a := rel.2.2.1 a (List.mem_append_right u (List.mem_cons_self ..))
  have pu : Positive u := fun x hx => rel.2.2.1 x (List.mem_append_left _ hx)
  have grow := degree_growth_of_carlitz_sheats A hp size hq one dom minimum
  have st := canonical_stair one dom A hp size hq hg sb gb r
  have tt := canonical_stair one dom A hp size hq hh sc hc (m+(r+2))
  have gap := stair_gap ge (by omega : 0<C) r m scaleB
  have head := Nat.le_trans (head_bound one dom A hp size hq minimum posA (by omega : 0<r+1))
    (Nat.mul_le_mul_left (ellDegree q (r+1)) cap)
  have bare : minChainOrder v S<minChainOrder v T := by
    change v a (word q B g r).length+minChainOrder v (word q B g r)<
      v b (word q C h (m+(r+2))).length+minChainOrder v (word q C h (m+(r+2)))
    rw [word_length,st,tt]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_right head _) gap) (Nat.le_add_left ..)
  have lt := prepend_order v grow u S T pu (by simp [S,T];omega) bare
  have os := zeta_order A one dom grow _ rel.1 rel.2.2.1
  have ot := zeta_order A one dom grow _ rel.2.1 rel.2.2.2.1
  apply Nat.ne_of_lt lt
  rcases rel.2.2.2.2 with ⟨_,nz,e⟩|⟨_,nz,e⟩
  · exact order_eq_of_scaled dom nz os ot e
  · exact (order_eq_of_scaled dom nz ot os e).symm

theorem depth_gap_two_prime (A : Alphabet K) {p : Nat} (hp : PrimeBase p) (size : A.elems.length=p)
    (ge : 3≤A.elems.length) {B C g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sb : ∃ k,B=A.elems.length^k*g) (sc : ∃ k,C=A.elems.length^k*h) (gb : g<B) (hc : h<C)
    (r m : Nat) (scaleB : B=A.elems.length*(A.elems.length*(A.elems.length^m*C)))
    (cap : a≤(A.elems.length+1)*(A.elems.length^m*C)) (u : Word) :
    ¬Linked (zeta A) (u++a::word A.elems.length B g r) (u++b::word A.elems.length C h (m+(r+2))) :=
  depth_gap_two one dom A (f:=1) hp (by simpa using size) ge
    (by rw [size];exact PrimeGrowth.finite_minimum hp.1) hg hh sb sc gb hc r m scaleB cap u

end MZV.CarlitzCanonical
