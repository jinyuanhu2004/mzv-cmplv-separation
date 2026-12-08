import PacketCoins
import JointPaper

namespace MZV.Packets

open Thakur CutoffRing Joint
variable {K : Type u} [CutoffRing K]

def raw (p : Nat) := total (fun i => p^i)
def digit (p n i : Nat) := n / p^i % p
def fits (p a : Nat) (xs : List Nat) := ∀ i, digit p (a-1) i + xs.count i < p
def packet (p q : Nat) (xs : List Nat) := xs≠[] ∧ q-1 ∣ raw p xs

/-- The only finite-field coefficient calculations needed in the all-field
packet proof. The second clause only asks for a surviving monomial. -/
structure DegreeData (A : Alphabet K) (p q : Nat) : Prop where
  one : ∀ a, 0<a → ∀ n, (powerSum A 1 a).coeff n ≠ 0 ↔
    ∃ xs, packet p q xs ∧ fits p a xs ∧ n=a+raw p xs
  two : ∀ a, 0<a → ∀ n, (powerSum A 2 a).coeff n ≠ 0 →
    ∃ xs ys, packet p q xs ∧ packet p q ys ∧ fits p a (xs++ys) ∧
      n=2*a+raw p xs+2*raw p ys

theorem next_digit (p n i : Nat) : digit p n (i+1)=digit p (n/p) i := by
  simp [digit,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

private theorem digit_add_unit {p : Nat} (hp : 1<p) (n i j : Nat)
    (h : digit p n i+1<p) :
    digit p (n+p^i) j = digit p n j + (if i=j then 1 else 0) := by
  induction i generalizing j n with
  | zero =>
    simp only [Nat.pow_zero]
    have h0 : n%p+1<p := by simpa [digit] using h
    cases j with
    | zero =>
      simp only [digit,Nat.pow_zero,Nat.div_one,if_true]
      rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [next_digit,next_digit,if_neg (by omega),Nat.add_zero]
      have hdiv : (n+1)/p=n/p := by
        have E : n+1=(n%p+1)+p*(n/p) := by have := Nat.mod_add_div n p;omega
        rw [E,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h0,Nat.zero_add]
      simp [hdiv]
  | succ i ih =>
    rw [next_digit] at h
    cases j with
    | zero => simp [digit,Nat.pow_succ,Nat.add_mul_mod_self_right]
    | succ j =>
      rw [next_digit,next_digit,Nat.pow_succ',Nat.add_mul_div_left _ _ (by omega),ih _ _ h]
      simp

theorem raw_digits {p : Nat} (hp : 1<p) (a : Nat) (xs : List Nat) (h : fits p a xs)
    (j : Nat) : digit p (a-1+raw p xs) j=digit p (a-1) j+xs.count j := by
  induction xs generalizing j with
  | nil => simp [raw,total]
  | cons i xs ih =>
    have htail : fits p a xs := by
      intro t
      have ht := h t
      simp only [List.count_cons] at ht
      omega
    have hi := h i
    simp only [List.count_cons,beq_self_eq_true,if_true] at hi
    have ind_j := ih htail j
    have ind_i := ih htail i
    have hpow : digit p (a-1+raw p xs) i+1<p := by omega
    change digit p (a-1+(p^i+raw p xs)) j = _
    rw [show a-1+(p^i+raw p xs)=a-1+raw p xs+p^i by omega,digit_add_unit hp _ i j hpow,ind_j]
    by_cases hij : i=j <;> simp [List.count_cons,hij,BEq.comm,Nat.add_assoc]


private theorem le_of_digits {p a b : Nat} (hp : 1<p) (h : ∀ i, digit p a i≤digit p b i) : a≤b := by
  by_cases ha : a=0
  · omega
  have hlo : a%p≤b%p := by simpa [digit] using h 0
  have hhi : a/p≤b/p := le_of_digits hp (fun i => by simpa only [←next_digit] using h (i+1))
  have hmul := Nat.mul_le_mul_left p hhi
  have aSplit := Nat.mod_add_div a p
  have bSplit := Nat.mod_add_div b p
  omega
termination_by a
decreasing_by exact Nat.div_lt_self (by omega) hp


private theorem count_le_of_sublist {xs ys : List Nat} (h : xs.Sublist ys) (i : Nat) :
    xs.count i ≤ ys.count i := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.count_cons];omega
  | cons₂ _ _ ih => simp only [List.count_cons];omega

private theorem raw_le_of_sublist (p : Nat) {xs ys : List Nat} (h : xs.Sublist ys) :
    raw p xs ≤ raw p ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (Nat.le_add_left _ (p^a))
  | cons₂ a _ ih => exact Nat.add_le_add_left ih _

theorem raw_join (p : Nat) (xs ys : List Nat) :
    raw p (xs++ys)=raw p xs+raw p ys := by
  induction xs with
  | nil => simp [raw,total]
  | cons a xs ih => change p^a+raw p (xs++ys)=(p^a+raw p xs)+raw p ys;omega

private theorem distinguishing_digit {p q a b v : Nat} (hp : 1<p)
    {A : Alphabet K} (D : DegreeData A p q) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (first : HasXOrder (powerSum A 1 a) v) (other : HasXOrder (powerSum A 1 b) v) :
    ∃ i, digit p (a-1) i < digit p (b-1) i := by
  classical
  apply Classical.byContradiction
  intro h
  have le (i : Nat) : digit p (b-1) i ≤ digit p (a-1) i :=
    Nat.le_of_not_gt (fun hh => h ⟨i,hh⟩)
  have ab := le_of_digits hp le
  obtain ⟨ys,hy,fit,hv⟩ := (D.one a ha v).mp first.2
  have fitB : fits p b ys := fun i => by have := fit i; have := le i; omega
  have nz := (D.one b hb (b+raw p ys)).mpr ⟨ys,hy,fitB,rfl⟩
  have vb : v≤b+raw p ys := Nat.le_of_not_gt (fun hh => nz (other.1 _ hh))
  omega

private theorem witness_from_pair {p f a b v t : Nat} (hp : 1<p) (hf : 0<f)
    {A : Alphabet K} (D : DegreeData A p (p^f)) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (first : HasXOrder (powerSum A 1 a) v) (other : HasXOrder (powerSum A 1 b) v)
    (xs ys : List Nat) (nx : packet p (p^f) xs) (ny : packet p (p^f) ys)
    (all : fits p a (xs++ys)) (hcost : 2*a+raw p xs+2*raw p ys ≤t) :
    ∃ n<t, (powerSum A 1 a).coeff n ≠ 0 ∧ (powerSum A 1 b).coeff n = 0 := by
  obtain ⟨i,hi⟩ := distinguishing_digit hp D ha hb hne first other
  have hc : (xs++ys).count i < p := by have := all i; omega
  obtain ⟨zs,nz,sub,div⟩ := packet_after_deletion hp hf xs ys nx.1 ny.1 nx.2 ny.2 i hc
  have full := sub.trans (List.filter_sublist : ((xs++ys).filter (fun a => decide (a≠i))).Sublist _)
  have fitA : fits p a zs := fun j =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (count_le_of_sublist full j) _) (all j)
  have low := raw_le_of_sublist p full
  rw [raw_join] at low
  refine ⟨a+raw p zs,by omega,(D.one a ha _).mpr ⟨zs,⟨nz,div⟩,fitA,rfl⟩,?_⟩
  apply Classical.byContradiction
  intro nb
  obtain ⟨bs,_,fitB,eq⟩ := (D.one b hb _).mp nb
  have notMem : i∉zs := by
    intro hm
    have hfl := (List.mem_filter.mp (sub.subset hm)).2
    simp at hfl
  have zeroCount := List.count_eq_zero.mpr notMem
  have ea := raw_digits hp a zs fitA i
  have eb := raw_digits hp b bs fitB i
  rw [show a-1+raw p zs=b-1+raw p bs by omega] at ea
  omega

private theorem local_witness {p f a b v t : Nat} (hp : 1<p) (hf : 0<f)
    {A : Alphabet K} (D : DegreeData A p (p^f)) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (first : HasXOrder (powerSum A 1 a) v) (other : HasXOrder (powerSum A 1 b) v)
    (two : HasXOrder (powerSum A 2 a) t) :
    ∃ n<t, (powerSum A 1 a).coeff n ≠ 0 ∧ (powerSum A 1 b).coeff n = 0 := by
  obtain ⟨xs,ys,nx,ny,fit,eq⟩ := D.two a ha t two.2
  exact witness_from_pair hp hf D ha hb hne first other xs ys nx ny fit (Nat.le_of_eq eq.symm)

/-- The paper's tied-head double comparison follows from the one- and
two-degree coefficient expansions. No minimum-packet uniqueness in higher
degree is used. The two surviving multisets can have arbitrary size. -/
theorem packetBound_of_degreeData {A : Alphabet K} {p f : Nat} (hp : 1<p) (hf : 0<f)
    (D : DegreeData A p (p^f)) (hOne : (1:K)≠0) (hd : DomainLaw K) :
    PacketBound A (degreeOrder A hOne hd) := by
  intro a b ha hb hne tied c hc
  have oa := degreeOrder_spec A hOne hd ha 1
  have ob := degreeOrder_spec A hOne hd hb 1
  rw [←tied] at ob
  by_cases smallA : degreeOrder A hOne hd a 2 ≤ degreeOrder A hOne hd b 2
  · obtain ⟨n,hn,na,zb⟩ := local_witness hp hf D ha hb hne oa ob (degreeOrder_spec A hOne hd ha 2)
    refine ⟨n,?_,hn,by omega⟩
    change (powerSum A 1 a).coeff n - c*(powerSum A 1 b).coeff n ≠ 0
    have negZero : -(0:K)=0 := by have h := add_neg (0:K); rwa [zero_add] at h
    rwa [zb,mul_zero,sub_eq_add_neg,negZero,add_zero]
  · obtain ⟨n,hn,nb,za⟩ := local_witness hp hf D hb ha hne.symm ob oa (degreeOrder_spec A hOne hd hb 2)
    refine ⟨n,?_,by omega,hn⟩
    change (powerSum A 1 a).coeff n - c*(powerSum A 1 b).coeff n ≠ 0
    rw [za,sub_eq_add_neg,zero_add]
    intro h
    have hh := add_neg (c*(powerSum A 1 b).coeff n)
    rw [h,add_zero] at hh
    exact hd _ _ hc nb hh


/-- Every surviving monomial in at least two free coefficient variables
contains two disjoint nonempty digit packets. -/
def HigherDegreeData (A : Alphabet K) (p q : Nat) : Prop :=
  ∀ a, 0<a → ∀ d, 2≤d → ∀ n, (powerSum A d a).coeff n ≠ 0 →
    ∃ xs ys, packet p q xs ∧ packet p q ys ∧ fits p a (xs++ys) ∧
      2*a+raw p xs+2*raw p ys ≤ n

private theorem minimum_witness {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ i<n, ¬P i := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ k<n, P k
    · obtain ⟨k,lt,hk⟩ := e;exact ih k lt hk
    · exact ⟨n,hn,fun i hi h => e ⟨i,hi,h⟩⟩

theorem degree_one_first {p q a t v : Nat} {A : Alphabet K} (D : DegreeData A p q)
    (ha : 0<a) (ord : HasXOrder (powerSum A 1 a) v)
    (xs ys : List Nat) (nx : packet p q xs) (all : fits p a (xs++ys))
    (h : 2*a+raw p xs+2*raw p ys ≤t) : v<t := by
  have fit : fits p a xs := fun i => by have := all i;rw [List.count_append] at this;omega
  have nz := (D.one a ha _).mpr ⟨xs,nx,fit,rfl⟩
  have hh : v≤a+raw p xs := Nat.le_of_not_gt (fun hi => nz (ord.1 _ hi))
  omega

/-- A degree-one discrepancy before every later nonzero coefficient. This
deduction needs no growth theorem for degree orders and no Sheats uniqueness. -/
theorem uniform_packet {p f : Nat} (hp : 1<p) (hf : 0<f) {A : Alphabet K}
    (D : DegreeData A p (p^f)) (H : HigherDegreeData A p (p^f))
    (hOne : (1:K)≠0) (hd : DomainLaw K) {a b : Nat} (ha : 0<a) (hb : 0<b)
    (hne : a≠b) (c : K) (hc : c≠0) :
    ∃ k, HasXOrder (powerSum A 1 a-scale c (powerSum A 1 b)) k ∧
      ∀ d, 2≤d → ∀ i, i≤k → (powerSum A d a).coeff i=0 ∧ (powerSum A d b).coeff i=0 := by
  classical
  let P (n : Nat) := ∃ d, 2≤d ∧ ((powerSum A d a).coeff n≠0 ∨ (powerSum A d b).coeff n≠0)
  have v := degreeOrder_spec A hOne hd ha 1
  have w := degreeOrder_spec A hOne hd hb 1
  obtain ⟨t,live,earliest⟩ := minimum_witness (P:=P)
    ⟨_,2,by decide,Or.inl (degreeOrder_spec A hOne hd ha 2).2⟩
  obtain ⟨d,hd₂,hit⟩ := live
  have separate {a b v w : Nat} (ha : 0<a) (hb : 0<b) (ne : a≠b)
      (va : HasXOrder (powerSum A 1 a) v) (vb : HasXOrder (powerSum A 1 b) w)
      (live : (powerSum A d a).coeff t≠0) :
      ∃ n<t, ((powerSum A 1 a).coeff n≠0 ∧ (powerSum A 1 b).coeff n=0) ∨
        ((powerSum A 1 b).coeff n≠0 ∧ (powerSum A 1 a).coeff n=0) := by
    obtain ⟨xs,ys,nx,ny,fit,eq⟩ := H a ha d hd₂ t live
    have vt := degree_one_first D ha va xs ys nx fit eq
    by_cases e : v=w
    · subst w
      obtain ⟨n,lt,hh⟩ := witness_from_pair hp hf D ha hb ne va vb xs ys nx ny fit eq
      exact ⟨n,lt,Or.inl hh⟩
    · by_cases lt : v<w
      · exact ⟨v,vt,Or.inl ⟨va.2,vb.1 _ lt⟩⟩
      · exact ⟨w,by omega,Or.inr ⟨vb.2,va.1 _ (by omega)⟩⟩
  have pick : ∃ n<t, ((powerSum A 1 a).coeff n≠0 ∧ (powerSum A 1 b).coeff n=0) ∨
        ((powerSum A 1 b).coeff n≠0 ∧ (powerSum A 1 a).coeff n=0) := by
    rcases hit with h|h
    · exact separate ha hb hne v w h
    · obtain ⟨n,lt,hh⟩ := separate hb ha hne.symm w v h
      exact ⟨n,lt,hh.symm⟩
  obtain ⟨n,lt,hit⟩ := pick
  have nz : (powerSum A 1 a-scale c (powerSum A 1 b)).coeff n≠0 := by
    change (powerSum A 1 a).coeff n-c*(powerSum A 1 b).coeff n≠0
    have negZero : -(0:K)=0 := by have h := add_neg (0:K); rwa [zero_add] at h
    rcases hit with ⟨na,zb⟩|⟨nb,za⟩
    · rwa [zb,mul_zero,sub_eq_add_neg,negZero,add_zero]
    · rw [za,sub_eq_add_neg,zero_add]
      intro z
      have hh := add_neg (c*(powerSum A 1 b).coeff n)
      rw [z,add_zero] at hh
      exact hd _ _ hc nb hh
  obtain ⟨k,ok⟩ := PowerSumDegree.powerSum_discrepancy_order A hOne hd (by decide : 0<1) ha hb hne hc
  have kn : k≤n := Nat.le_of_not_gt (fun h => nz (ok.1 _ h))
  refine ⟨k,ok,?_⟩
  intro e e₂ i ik
  have h := earliest i (by omega)
  exact ⟨Classical.byContradiction (fun nn => h ⟨e,e₂,Or.inl nn⟩),
    Classical.byContradiction (fun nn => h ⟨e,e₂,Or.inr nn⟩)⟩

end MZV.Packets
