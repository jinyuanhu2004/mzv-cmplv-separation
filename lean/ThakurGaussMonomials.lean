import ThakurGaussSynthetic
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients Packets ValueAlgebra
variable {K : Type u} [CutoffRing K]

private theorem least {P : Nat→Prop} (some : ∃i,P i) : ∃j,P j ∧ ∀i,P i→j≤i := by
  obtain ⟨n,hn⟩ := some
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃i,i<n ∧ P i
    · obtain ⟨i,il,ip⟩ := h;exact ih i il ip
    · refine ⟨n,hn,fun i ip=>?_⟩
      by_cases e : i<n
      · exact False.elim (h ⟨i,e,ip⟩)
      · omega

private theorem zero_sum (g : Nat→Series K) (M k : Nat) (z : ∀i,i<M →(g i).coeff k=0) :
    (degreeSum g M).coeff k=0 := by
  rw [sum_coeff,degree_eq M (g:=fun _=>0) z,ds_zero]

/-- The auxiliary order of the i-th leading coefficient is i. Hence
groups at the same primary order cannot cancel at their least tag. -/
theorem lowest_biorder (g : Nat→Series (Series K)) (M : Nat) (active : Nat→Prop) (cost : Nat→Nat)
    (vanish : ∀i,i<M →¬active i→g i=0)
    (lead : ∀i,i<M →active i→∃c,Initial (g i) (cost i) c ∧ HasXOrder c i)
    (present : ∃i,i<M ∧ active i) :
    ∃m,HasXOrder (degreeSum g M) m ∧ ∀i,i<M→active i→m≤cost i := by
  obtain ⟨i,ib,ia⟩ := present
  let P := fun m=>∃i,i<M ∧ active i ∧ cost i=m
  obtain ⟨m,hm,min⟩ := least (P:=P) ⟨cost i,i,ib,ia,rfl⟩
  obtain ⟨j,⟨jb,ja,je⟩,first⟩ := least (P:=fun j=>j<M ∧ active j ∧ cost j=m) hm
  have low (r : Nat) (rb : r<M) (ra : active r) : m≤cost r := min _ ⟨r,rb,ra,rfl⟩
  refine ⟨m,⟨?_,?_⟩,low⟩
  · intro n nm;apply zero_sum;intro r rb
    by_cases ra : active r
    · obtain ⟨c,h,_⟩ := lead r rb ra;exact h.ord.1 n (Nat.lt_of_lt_of_le nm (low r rb ra))
    · rw [vanish r rb ra];rfl
  · obtain ⟨c,v,y⟩ := lead j jb ja
    rw [je] at v
    have lc : HasXOrder ((g j).coeff m) j := v.lead.symm ▸ y
    have sep (r : Nat) (rb : r<M) (ne : r≠j) (n : Nat) (nj : n≤j) : ((g r).coeff m).coeff n=0 := by
      by_cases ra : active r
      · obtain ⟨a,b,e⟩ := lead r rb ra
        have bound := low r rb ra
        by_cases ce : cost r=m
        · have lb := first r ⟨rb,ra,ce⟩
          rw [ce] at b;rw [b.lead];exact e.1 n (by omega)
        · rw [b.ord.1 _ (by omega)];rfl
      · rw [vanish r rb ra];rfl
    have top := sum_initial (fun r=>(g r).coeff m) M j j _ jb (Initial.mk lc rfl) sep
    intro eq
    rw [sum_coeff] at eq
    exact top.ord.2 (congrArg (fun t : Series K=>t.coeff j) eq)

private theorem word_initial {L H q d N : Nat} (hq : 1<q) (hL : 1≤L) (dh : d≤H)
    (one : (1:K)≠0) (hd : DomainLaw K) (w : List Nat) (bound : ∀i∈w,i≤H ∧ i≤d+N) :
    ∃c, Initial (wordValue (taggedModel (K:=K) q L H d N) w) (total (slope q d) w) c ∧
      HasXOrder c (total (tag q L H d) w) := by
  induction w with
  | nil => exact ⟨1,Initial.one (seriesOne one),one_order one⟩
  | cons i w ih =>
    have bi := bound i (by simp)
    obtain ⟨v,lead,sv⟩ := tagged_model_initial hq hL one hd dh bi.1 bi.2
    obtain ⟨s,cur,ss⟩ := ih (fun j h=>bound j (by simp [h]))
    exact ⟨v*s,lead.mul (FieldFrobenius.series_domain hd) cur,hasXOrder_mul hd sv ss⟩

/-- For each surviving commutative monomial of weight k, its normalized
Gauss cost obeys the sharp all-rank packet inequality. -/
theorem packet_monomial_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (one : (1:K)≠0) (hd : DomainLaw K) (d k i : Nat) :
    let q := A.elems.length
    let H := d+k
    let L := k+2
    let key := total (tag q L H d)
    let ws := wordTable q (H+1) k k
    mass K key ws i≠0 →
      degreeOrder A one hd (k+1) d≤d*(k+1)+total (slope q d) (representative key ws i)+gamma q d := by
  dsimp only
  let q := A.elems.length
  let H := d+k
  let L := k+2
  let key := total (tag q L H d)
  let ws := wordTable q (H+1) k k
  let M := room key ws
  let r := representative key ws
  let m := mass K key ws
  let U : ScalarMap K (Series (Series K)) := comp constants constants
  let c := taggedModel (K:=K) q L H d k
  let values := fun i=>U.cast (m i)*wordValue c (r i)
  let cost := fun i=>total (slope q d) (r i)
  intro h
  change m i≠0 at h
  have data (w : List Nat) (hw : w∈ws) : w.length<L ∧ ∀j∈w,j≤H := by
    obtain ⟨_,l,b⟩ := mem_table hq hw
    exact ⟨by dsimp only [L];omega,fun j jm=>by have := b j jm;omega⟩
  have present (j : Nat) (hj : m j≠0) : r j∈ws ∧ key (r j)=j :=
    rep_hit key ws j (mass_has hj)
  have same (x : List Nat) (hx : x∈ws) (y : List Nat) (hy : y∈ws) (e : key x=key y) : x.Perm y :=
    tag_separates hq (by dsimp [L];omega) (data x hx).1 (data y hy).1 (data x hx).2 (data y hy).2 e
  have collect := collect_words U key ws M c (fun _ mem=>has_room key mem) same
  have van (j : Nat) (_ : j<M) (no : ¬m j≠0) : values j=0 := by
    dsimp only [values];rw [show m j=0 from Classical.not_not.mp no,U.zero,zero_mul]
  have initial (j : Nat) (_ : j<M) (nz : m j≠0) : ∃a,Initial (values j) (cost j) a ∧ HasXOrder a j := by
    obtain ⟨mem,eq⟩ := present j nz
    obtain ⟨val,v,sv⟩ := word_initial hq (by dsimp [L];omega : 1≤L) (by dsimp [H];omega : d≤H) one hd
      (r j) (fun x hx=>let b:=(data _ mem).2 x hx;⟨b,b⟩)
    have scalar := mono_initial nz 0
    have nz' : constants.cast (m j)≠(0:Series K) := fun t=>nz (congrArg (fun v : Series K=>v.coeff 0) t)
    have cv := (mono_initial nz' 0).mul (FieldFrobenius.series_domain hd) v
    have cs := hasXOrder_mul hd scalar.ord sv
    rw [Nat.zero_add] at cv cs
    change HasXOrder _ (key (r j)) at cs
    rw [eq] at cs
    exact ⟨_,cv,cs⟩
  have ib : i<M := by
    obtain ⟨hw,hi⟩ := present i h
    have bound := has_room key hw;change key (r i)<M at bound;simpa only [hi] using bound
  obtain ⟨n,ord,lower⟩ := lowest_biorder values M (fun j=>m j≠0) cost van initial ⟨i,ib,h⟩
  have act : HasXOrder (trace ws (wordValue c)) n := collect.symm ▸ ord
  have b := synthetic_bound A hp size hq one hd L H d k k k n act
  change degreeOrder A one hd (k+1) d≤d*(k+1)+n+gamma q d at b
  have l := lower _ ib h
  change degreeOrder A one hd (k+1) d≤d*(k+1)+cost i+gamma q d
  omega

end MZV.ThakurGauss
