import WeakFinite
import CarlitzAnalyticWeak

namespace MZV.Carlitz.Analytic.Weak
open Thakur CutoffRing WordCuts Carlitz.Stuffle WordConvolution FiniteFieldAverage
variable {K : Type u} [CutoffRing K]

def sign {R : Type v} [CutoffRing R] : Nat→R
  | 0 => 1
  | n+1 => -sign n

theorem sign_square {R : Type v} [CutoffRing R] (n : Nat) : sign (R:=R) n*sign n=1 := by
  induction n with
  | zero => exact mul_one _
  | succ n ih => rw [sign,neg_mul,mul_neg,negneg,ih]

private theorem sum_factor {R : Type v} [CutoffRing R] (c : R) (f : Nat→R) (N : Nat) :
    degreeSum (fun n => c*f n) N=c*degreeSum f N := by
  induction N with
  | zero => exact (mul_zero _).symm
  | succ N ih => rw [degreeSum,ih,degreeSum,mul_add]

theorem finite_weak (q N : Nat) (P : Word) :
    WeakFinite.weak (degreeFactor (K:=K) q) (N+1) P=sign P.length*inclusive q N P := by
  have eq (w : Word) (d : Nat) : WeakFinite.revWeak (degreeFactor (K:=K) q) (d+1) w=
      sign w.length*descending q d w := by
    induction w generalizing d with
    | nil => exact (mul_one (1:Series K)).symm
    | cons a t ih =>
      simp only [WeakFinite.revWeak,List.length_cons,sign,descending]
      rw [←sum_factor]
      congr 1;funext n; rw [ih,neg_mul,neg_mul,←mul_assoc,←mul_assoc,mul_comm (degreeFactor q n a)]
  simpa only [WeakFinite.weak,inclusive,List.length_reverse] using eq P.reverse N

def agrees (j : Nat) (F G : Series K) := ∀i, i≤j → F.coeff i=G.coeff i

theorem agrees_ring (j : Nat) : RingRelation (agrees (K:=K) j) where
  zero _ _ := rfl
  one _ _ := rfl
  neg h i hi := congrArg Neg.neg (h i hi)
  add a b i hi := by change _+_=_+_; rw [a i hi,b i hi]
  mul := by
    intro a b c d ab cd i hi
    have h := Jets.coefficient_mul_agree c a b i (fun v hv => ab v (Nat.le_trans hv hi))
    rw [mul_comm c a,mul_comm c b] at h
    exact h.trans (Jets.coefficient_mul_agree b c d i (fun v hv => cd v (Nat.le_trans hv hi)))

private theorem stable {q : Nat} (hq : 0<q) (one : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    {j N : Nat} (hn : j<N) (w : Word) (pw : Positive w) :
    agrees j (cutoff (degreeFactor q) N w) (li (K:=K) q w) := by
  intro i hi;cases w with
  | nil => rfl
  | cons a t => exact li_coefficient_stable hq one hd t (pw a (List.mem_cons_self ..)) (by omega)

theorem weak_agrees {q : Nat} (hq : 0<q) (one : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    {j N : Nat} (hn : j<N) (P : Word) (pp : Positive P) :
    agrees j (WeakFinite.weak (degreeFactor q) N P) (inverse (li (K:=K) q) P) := by
  rw [inverse_unique (cutoff (degreeFactor q) N) (WeakFinite.weak (degreeFactor q) N) rfl
    (WeakFinite.inverse_identity (degreeFactor q) N) P]
  exact inv_related _ (agrees_ring j) _ _ (stable hq one hd hn) _ pp

theorem inclusive_limit {q : Nat} (hq : 0<q) (one : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    (P : Word) (pp : Positive P) :
    Limit (fun N => inclusive q N P) (sign P.length*inverse (li (K:=K) q) P) := by
  intro j
  refine ⟨j,fun N hN => ?_⟩
  have e := weak_agrees hq one hd (j:=j) (N:=N+1) (by omega) P pp
  rw [finite_weak] at e
  have out := (agrees_ring j).mul (a:=sign P.length) (b:=sign P.length) (fun _ _ => rfl) e
  rwa [←mul_assoc,sign_square,one_mul] at out

def mixedValue (q : Nat) (P T : Word) : Series K :=
  cutSum (fun l r => inverse (li q) l*li q (r++T)) P

theorem mixed_agrees {q : Nat} (hq : 0<q) (one : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    {j N : Nat} (hn : j<N) (P T : Word) (pp : Positive P) (pt : Positive T) :
    agrees j (WeakFinite.mixed (degreeFactor q) N P T) (mixedValue (K:=K) q P T) := by
  apply cut_related _ (agrees_ring j).add
  intro l r e
  have pl : Positive l := fun a ha => pp a (e ▸ List.mem_append_left _ ha)
  have pr : Positive (r++T) := fun a ha => (List.mem_append.mp ha).elim
    (fun hr => pp a (e ▸ List.mem_append_right _ hr)) (pt a)
  exact (agrees_ring j).mul (weak_agrees hq one hd hn _ pl) (stable hq one hd hn _ pr)

theorem mixed_limit {q a : Nat} (hq : 0<q) (one : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    (P E : Word) (pp : Positive P) (pt : Positive (a::E)) :
    Limit (fun N => degreeSum (fun n => inclusive q n P*(degreeFactor q n a*cutoff (degreeFactor q) n E)) N)
      (sign P.length*mixedValue (K:=K) q P (a::E)) := by
  intro j
  refine ⟨j+1,fun N hN => ?_⟩
  have e := mixed_agrees hq one hd (j:=j) (N:=N) (by omega) P (a::E) pp pt
  rw [WeakFinite.mixed_sum] at e
  simp only [finite_weak,mul_assoc] at e
  rw [sum_factor] at e
  have out := (agrees_ring j).mul (a:=sign P.length) (b:=sign P.length) (fun _ _ => rfl) e
  rwa [←mul_assoc,sign_square,one_mul] at out

end MZV.Carlitz.Analytic.Weak
