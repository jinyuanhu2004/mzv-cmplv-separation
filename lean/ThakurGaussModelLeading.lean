import ThakurGaussModel
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
variable {K : Type u} [CutoffRing K]

private theorem sum_low (g : Nat → Series K) (N i : Nat) (h : ∀j,j<N → (g j).coeff i=0) :
    (degreeSum g N).coeff i=0 := by
  rw [sum_coeff,PacketCoefficients.degree_eq N (g:=fun _=>0) h,ds_zero]

theorem sum_initial (g : Nat → Series K) (N j m : Nat) (c : K) (jN : j<N) (h : Initial (g j) m c)
    (le : ∀i,i<N → i≠j → ∀l,l≤m → (g i).coeff l=0) :
    Initial (degreeSum g N) m c := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases eq : j=N
    · subst j
      have small (l : Nat) (lm : l≤m) : (degreeSum g N).coeff l=0 :=
        sum_low g N l (fun i il=>le i (by omega) (by omega) l lm)
      rw [degreeSum,add_comm]
      exact ⟨hasXOrder_add_of_zero_through h.ord small,by
        change (g N).coeff m+(degreeSum g N).coeff m=_
        rw [small m (by omega),add_zero,h.lead]⟩
    · have old := ih (by omega) (fun i il ne=>le i (by omega) ne)
      have sm := le N (by omega) (Ne.symm eq)
      exact ⟨hasXOrder_add_of_zero_through old.ord sm,by change _+(g N).coeff m=_;rw [sm m (by omega),add_zero,old.lead]⟩

private theorem gamma_lt {q i j : Nat} (hq : 1<q) (ij : i<j) : gamma q i<gamma q j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have p : 1<q^(j+1) := Nat.lt_of_lt_of_le hq (by simpa using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤j+1 by omega))
    rw [gamma_step hq]
    by_cases eq : i=j
    · subst i;omega
    · have v := ih (by omega);omega

/-- The first scalar of a model coefficient in the x-adic direction.
When i>d it is W_(i−d); for i≤d it is W_0 times the indicated
leading coefficient of the additive subspace polynomial. -/
theorem model_initial {q : Nat} (hq : 1<q) (one : (1:K)≠0) (hd : DomainLaw K)
    (b W : Nat→Series K) (B T : Nat→K) (hb : ∀j,Initial (b j) (j+1) (B j))
    (ht : ∀j,Initial (W j) 0 (T j)) (d N i : Nat) (span : i≤d+N) :
    Initial (modelCoeff q d N b W i) (slope q d i) (T (i-d)*powK (linearLead q B (d-i)) (q^i)) := by
  let j := i-d
  have ji : j≤i := Nat.sub_le .. 
  have key (h : Nat) (hi : h≤i) (valid : i-h≤d) :
      Initial (W h*raiseBy q h (kernelCoeff q b d) i)
        ((q^i)*gamma q (d-(i-h))) (T h*powK (linearLead q B (d-(i-h))) (q^i)) := by
    have c := coefficient_initial hq one hd b B hb d (i-h) valid
    have tr := (ht h).mul hd (c.power one hd (q^h))
    rw [Nat.zero_add,pow_iters,←Nat.pow_add,Nat.sub_add_cancel hi] at tr
    have cut : slope q d (i-h)*q^h=q^i*gamma q (d-(i-h)) := by
      rw [slope,Nat.mul_right_comm,←Nat.pow_add,Nat.sub_add_cancel hi]
    rw [raiseBy,if_pos hi,iterate_power,←cut];exact tr
  apply sum_initial _ _ j _ _ (by dsimp [j];omega)
  · have s := key j ji (by dsimp [j];omega)
    rw [show d-(i-j)=d-i by dsimp [j];omega] at s
    exact s
  · intro h _ ne l lm
    by_cases hi : h≤i
    · by_cases valid : i-h≤d
      · have t := key h hi valid
        have g : d-i<d-(i-h) := by dsimp [j] at ne;omega
        have gap := Nat.mul_lt_mul_of_pos_left (gamma_lt hq g) (Nat.pow_pos (n:=i) (by omega : 0<q))
        exact t.ord.1 l (by change l≤q^i*gamma q (d-i) at lm;omega)
      · rw [raiseBy,if_pos hi,coefficient_above _ hq _ _ _ (by omega),iterate_power,
          pow_zero_base (Nat.pow_pos (by omega)),mul_zero];rfl
    · rw [raiseBy,if_neg hi,mul_zero];rfl

end MZV.ThakurGauss
