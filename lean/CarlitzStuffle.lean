import CarlitzAnalytic
import WordCuts

namespace MZV.Carlitz.Stuffle
open Thakur CutoffRing WordCuts

/-- All interleavings and collisions of one letter with a strict word.
Repeated indices are counted with their multiplicities. -/
def insert (c : Nat) : Word → List Word
  | [] => [[c]]
  | a::t => (c::a::t)::((c+a)::t)::(insert c t).map (a::·)

def summap {X : Type u} {R : Type v} [Zero R] [Add R] (g : X → R) : List X → R
  | [] => 0
  | x::t => g x+summap g t

theorem sum_map {X Y R : Type _} [Zero R] [Add R] (f : X→Y) (g : Y→R) (s : List X) :
    summap g (s.map f)=summap (fun x => g (f x)) s := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons,summap,ih]

theorem positive_insert {c : Nat} (hc : 0<c) (s : Word) (hs : Positive s)
    (w : Word) (h : w∈insert c s) : Positive w := by
  have consPos (a : Nat) (s : Word) (ha : 0<a) (hp : Positive s) : Positive (a::s) :=
    fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (hp x)
  induction s generalizing w with
  | nil => obtain rfl := List.mem_singleton.mp h; exact consPos c [] hc (by simp [Positive])
  | cons a t ih =>
    have ha := hs a (List.mem_cons_self ..)
    have ht : Positive t := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp h with rfl|h
    · exact consPos c _ hc hs
    rcases List.mem_cons.mp h with rfl|h
    · exact consPos _ _ (by omega) ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact consPos a _ ha (ih ht _ hv)

section Finite
variable {R : Type u} [CutoffRing R]
private local instance : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
private local instance : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩

private theorem prefix_step (S : Nat→Nat→R) (a d : Nat) (l : List Word) :
    summap (fun w => cutoff S (d+1) (a::w)) l =
    summap (fun w => cutoff S d (a::w)) l + S d a*summap (cutoff S d) l := by
  induction l with
  | nil => simp only [summap,mul_zero,add_zero]
  | cons w l ih => simp only [summap]; rw [ih,cutoff_succ_cons,mul_add]; ac_rfl

private theorem prefix_zero (S : Nat→Nat→R) (a : Nat) (l : List Word) :
    summap (fun w => cutoff S 0 (a::w)) l=0 := by
  induction l with
  | nil => rfl
  | cons w l ih => change 0+_=0; exact (zero_add _).trans ih

/-- The strict harmonic product at every finite cutoff. -/
theorem cutoff_product (S : Nat→Nat→R) (law : ∀ d a b, S d (a+b)=S d a*S d b)
    (c : Nat) (w : Word) (d : Nat) :
    cutoff S d [c]*cutoff S d w=summap (cutoff S d) (insert c w) := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp only [insert,summap,add_zero]; exact mul_one _
    | cons a t =>
      simp only [insert,summap,sum_map,prefix_zero]
      change (0:R)*0=0+(0+0)
      rw [zero_mul,zero_add,zero_add]
  | succ d ih =>
    cases w with
    | nil => simp only [insert,summap,add_zero]; exact mul_one _
    | cons a t =>
      have old := ih (a::t)
      simp only [insert,summap,sum_map] at old ⊢
      rw [prefix_step,←ih t,cutoff_succ_cons S d c [],cutoff_succ_cons S d a t,
        cutoff_succ_cons S d c (a::t),cutoff_succ_cons S d (c+a) t,law]
      change (cutoff S d [c]+S d c*1)*_ = _
      rw [mul_one,add_mul,mul_add,mul_add,old]
      ac_rfl
end Finite

theorem li_product {K : Type u} [CutoffRing K] {q c : Nat} (hq : 0<q) (hc : 0<c)
    (one : (1:K)≠0) (hd : ∀ a b : K, a≠0 → b≠0 → a*b≠0)
    (w : Word) (pw : Positive w) :
    li (K:=K) q [c]*li q w=summap (li q) (insert c w) := by
  apply Series.ext; funext n
  let d := n+1
  let S := degreeFactor (K:=K) q
  have stable (u : Word) (pos : Positive u) (j : Nat) (hj : j≤n) :
      (cutoff S d u).coeff j=(li q u).coeff j := by
    cases u with
    | nil => rfl
    | cons a t => exact li_coefficient_stable hq one hd t (pos a (List.mem_cons_self ..)) (by dsimp [d];omega)
  have prod : (li q [c]*li (K:=K) q w).coeff n=(cutoff S d [c]*cutoff S d w).coeff n := by
    have eq : (fun i : Fin (n+1) => (li (K:=K) q [c]).coeff i.val*(li (K:=K) q w).coeff (n-i.val)) =
        (fun i : Fin (n+1) => (cutoff S d [c]).coeff i.val*(cutoff S d w).coeff (n-i.val)) := by
      funext i
      have p1 : Positive [c] := by simpa [Positive] using hc
      rw [stable [c] p1 i.val (by omega),stable w pw (n-i.val) (by omega)]
    exact congrArg (sumBelow (n+1)) eq
  have sums (v : List Word) (pos : ∀ u∈v, Positive u) :
      (summap (cutoff S d) v).coeff n=(summap (li q) v).coeff n := by
    induction v with
    | nil => rfl
    | cons t v ih =>
      change (cutoff S d t).coeff n+_= (li q t).coeff n+_
      rw [stable t (pos _ (List.mem_cons_self ..)) n (by omega),ih (fun u hu => pos u (List.mem_cons_of_mem _ hu))]
  exact prod.trans ((congrArg (fun F : Series K => F.coeff n)
    (cutoff_product S (fun d a b => Analytic.pow_sum _ a b) c w d)).trans
    (sums _ (positive_insert hc w pw)))

end MZV.Carlitz.Stuffle
