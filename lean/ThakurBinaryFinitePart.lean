import ThakurBinaryShape

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing GeneralGrowth PrimeGrowth CarlitzCanonical FieldMoments Joint

variable {K : Type u} [CutoffRing K]

theorem prime_two : PrimeBase 2 := by
  refine ⟨by decide,?_⟩
  intro d h
  have b:=Nat.le_of_dvd (by decide : 0<2) h
  have p:=Nat.pos_of_dvd_of_pos h (by decide : 0<2)
  omega

/-- The actual binary valuation, valid in any two-element alphabet. -/
theorem binary_cost (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K)
    (size : A.elems.length=2) {a : Nat} (ha : 0<a) (d : Nat) :
    degreeOrder A one dom a d=cost a d := by
  have hq : 1<A.elems.length := by omega
  have ch:=characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size)
  have nonempty:=has_admissible A (by decide : 1<2) hq ch one dom a d ha
  have minimum : FiniteUniqueMinimum 2 A.elems.length := by rw [size];exact finite_minimum (by decide)
  obtain ⟨ks,hm⟩:=least_from_finite (by decide : 1<2) ha minimum nonempty
  have val:=unique_order (degreeOrder_spec A one dom ha d) (order_from_least A (by decide) hq ch one dom ha hm)
  rw [size] at hm
  exact val.trans (least_cost ha hm)

theorem after_succ (a j : Nat) : after a (j+1)=next (after a j) := by
  induction j generalizing a with
  | zero=>rfl
  | succ j ih=>exact ih (next a)

theorem after_step (a j : Nat) : after a j<after a (j+1) := by
  rw [after_succ,next]
  have :=Nat.pow_pos (by decide : 0<2) (n:=lowExp (after a j))
  omega

theorem after_mono (a : Nat) {i j : Nat} (h : i≤j) : after a i≤after a j := by
  induction h with
  | refl=>exact Nat.le_refl _
  | step _ ih=>exact Nat.le_trans ih (Nat.le_of_lt (after_step ..))

theorem after_lower (a j : Nat) : a+j≤after a j := by
  induction j with
  | zero=>simp [after]
  | succ j ih=>have :=after_step a j;omega

theorem next_even {a : Nat} (h : 0<a) : 2∣next a := by
  obtain ⟨u,odd,eq⟩:=low_exp h
  have ev : 2∣u+1 := by omega
  obtain ⟨v,e⟩:=ev
  have add : next a=2^lowExp a*(u+1) := by rw [next,Nat.mul_succ,←eq]
  rw [add,e]
  exact ⟨2^lowExp a*v,by ac_rfl⟩

theorem after_even {a : Nat} (ha : 0<a) (j : Nat) : 2∣after a (j+1) := by
  rw [after_succ];exact next_even (Nat.lt_of_lt_of_le ha (by have :=after_lower a j;omega))

/-- The finite sum of deficits, with W the total weight a+t. -/
noncomputable def area (a W : Nat) : Nat→Nat
  | 0=>0
  | j+1=>area a W j+(W-after a (j+1))

theorem area_mono (a W : Nat) {i j : Nat} (le : i≤j) : area a W i≤area a W j := by
  induction le with
  | refl=>exact Nat.le_refl _
  | step _ ih=>exact Nat.le_trans ih (Nat.le_add_right ..)

theorem minimizing_cut (a W : Nat) : ∃n, n≤W ∧
    (∀j, j<n → after a (j+1)<W) ∧ (∀j, n≤j → W≤after a (j+1)) := by
  have find (r : Nat) (hr : W≤after a (r+1)) : ∃n, n≤r ∧ W≤after a (n+1) ∧
      ∀j, j<n → after a (j+1)<W := by
    induction r with
    | zero=>exact ⟨0, Nat.le_refl _,hr,fun _ l=>by omega⟩
    | succ r ih=>
      by_cases e:W≤after a (r+1)
      · obtain ⟨n,l,en,m⟩:=ih e;exact ⟨n,by omega,en,m⟩
      · exact ⟨r+1,Nat.le_refl _,hr,fun j jl=>by
          have :=after_mono a (show j+1≤r+1 by omega);omega⟩
  obtain ⟨n,b,v,low⟩:=find W (by have :=after_lower a (W+1);omega)
  exact ⟨n,b,low,fun j l=>Nat.le_trans v (after_mono a (by omega))⟩

theorem flat_area (a W n : Nat) (high : ∀j,n≤j→W≤after a (j+1)) {j : Nat} (g : n≤j) :
    area a W j=area a W n := by
  induction g with
  | refl=>rfl
  | @step i hi ih=>rw [area,Nat.sub_eq_zero_of_le (high i hi),Nat.add_zero,ih]

private theorem min_at_cut (a W n : Nat) (low : ∀j, j<n→after a (j+1)<W) {j : Nat} (g : j≤n) :
    cost a j+area a W j=j*W := by
  induction j with
  | zero=>simp [cost,area]
  | succ j ih=>
    have small:=low j (by omega)
    rw [cost,area,Nat.succ_mul]
    have :=ih (by omega)
    omega

private theorem balance (a W j : Nat) : j*W≤cost a j+area a W j := by
  induction j with
  | zero=>simp [cost,area]
  | succ j ih=>rw [cost,area,Nat.succ_mul];omega

private theorem full_bound_area (a W j : Nat) : area a W j≤area a W W := by
  by_cases l:j≤W
  · exact area_mono a W l
  · exact Nat.le_of_eq (flat_area a W W (fun k hk=>by have:=after_lower a (k+1);omega) (by omega))

/-- Finite-part minimum of the actual binary orders for every total weight.
When W is odd the minimizing n is unique. This includes the degree-zero term. -/
theorem binary_minimum (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
    {a : Nat} (ha : 0<a) (W : Nat) :
    ∃n, degreeOrder A one dom a n+area a W W=n*W ∧
      (∀j, j*W≤degreeOrder A one dom a j+area a W W) ∧
      (¬2∣W→∀j,degreeOrder A one dom a j+area a W W=j*W→j=n) := by
  obtain ⟨n,b,lo,hi⟩:=minimizing_cut a W
  have flat:=flat_area a W n hi b
  have val:=min_at_cut a W n lo (Nat.le_refl n)
  refine ⟨n,by rw [binary_cost A one dom size ha,flat,val],?_,?_⟩
  · intro j;rw [binary_cost A one dom size ha]
    have :=balance a W j;have :=full_bound_area a W j;omega
  · intro odd j e;rw [binary_cost A one dom size ha,flat] at e
    rcases Nat.lt_trichotomy j n with lt|eq|gt
    · have first:=lo j lt
      have aj:=area_mono a W (show j+1≤n by omega)
      rw [area] at aj
      have cur:=min_at_cut a W n lo (Nat.le_of_lt lt)
      omega
    · exact eq
    · have strict (i : Nat) (le : n≤i) : W<after a (i+1) := by
        have ev:=after_even ha i;have v:=hi i le
        by_cases same:W=after a (i+1)
        · exact False.elim (odd (same ▸ ev))
        · omega
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show n+1≤j by omega)
      have later (k : Nat) : (n+1+k)*W<cost a (n+1+k)+area a W n := by
        induction k with
        | zero=>simp only [Nat.add_zero,cost,Nat.succ_mul];have :=strict n (Nat.le_refl _);omega
        | succ k ih=>rw [show n+1+(k+1)=n+1+k+1 by omega,Nat.succ_mul,cost]
                     have :=strict (n+1+k) (by omega)
                     omega
      have :=later k;omega

end MZV.ThakurVisibility.BinaryShape
