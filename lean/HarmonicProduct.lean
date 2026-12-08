import WeakSeries

/-! The strict harmonic product of two arbitrary Carlitz words. Equal output
words retain their multiplicity. See Tsui, Theorem 2.3, in the Li case. -/
namespace MZV.Carlitz.Harmonic
open Thakur CutoffRing WordCuts Stuffle
variable {R : Type u} [CutoffRing R]

def words : Word → Word → List Word
  | [], v => [v]
  | a::u, [] => [a::u]
  | a::u, b::v =>
      (words u (b::v)).map (a::·) ++ (words (a::u) v).map (b::·) ++ (words u v).map ((a+b)::·)
termination_by u v => u.length+v.length
decreasing_by all_goals simp_wf <;> omega

private theorem cons_pos {a : Nat} {u : Word} (ha : 0<a) (pu : Positive u) : Positive (a::u) :=
  fun x hx=>(List.mem_cons.mp hx).elim (fun h=>h ▸ ha) (pu x)

theorem positive : (u v : Word) → Positive u → Positive v → ∀w∈words u v, Positive w
  | [], v, _, pv => by simpa [words] using pv
  | a::u, [], pu, _ => by simpa [words] using pu
  | a::u, b::v, pu, pv => by
      have ha:=pu a (List.mem_cons_self ..);have hb:=pv b (List.mem_cons_self ..)
      have tu : Positive u:=fun x hx=>pu x (List.mem_cons_of_mem _ hx)
      have tv : Positive v:=fun x hx=>pv x (List.mem_cons_of_mem _ hx)
      intro w hw
      simp only [words,List.mem_append,List.mem_map] at hw
      rcases hw with (⟨_,hu,rfl⟩|⟨_,hv,rfl⟩)|⟨_,huv,rfl⟩
      · exact cons_pos ha (positive _ _ tu pv _ hu)
      · exact cons_pos hb (positive _ _ pu tv _ hv)
      · exact cons_pos (by omega) (positive _ _ tu tv _ huv)
termination_by u v _ _ => u.length+v.length
decreasing_by all_goals simp_wf <;> omega

private theorem sum_append (g : Word→R) (s t : List Word) :
    summap g (s++t)=summap g s+summap g t := by
  induction s with
  | nil => exact (zero_add _).symm
  | cons a s ih => simp only [List.cons_append,summap,ih,add_assoc]

private theorem prefix_step (S : Nat→Nat→R) (a d : Nat) (l : List Word) :
    summap (fun w => cutoff S (d+1) (a::w)) l =
    summap (fun w => cutoff S d (a::w)) l + S d a*summap (cutoff S d) l := by
  induction l with
  | nil => simp only [summap,mul_zero,add_zero]
  | cons w l ih =>
    simp only [summap]; rw [ih,cutoff_succ_cons,mul_add]
    letI : Std.Associative (fun a b : R=>a+b) := ⟨add_assoc⟩
    letI : Std.Commutative (fun a b : R=>a+b) := ⟨add_comm⟩
    ac_rfl

private theorem prefix_zero (S : Nat→Nat→R) (a : Nat) (l : List Word) :
    summap (fun w => cutoff S 0 (a::w)) l=0 := by
  induction l with
  | nil => rfl
  | cons w l ih => change 0+_=0; exact (zero_add _).trans ih


private local instance : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩

theorem finite (S : Nat→Nat→R) (law : ∀d a b, S d (a+b)=S d a*S d b) (d : Nat) (u v : Word) :
    cutoff S d u*cutoff S d v=summap (cutoff S d) (words u v) := by
  induction d generalizing u v with
  | zero =>
    cases u with
    | nil => simp only [words,summap,add_zero];exact FiniteFieldAverage.one_mul _
    | cons a u =>
      cases v with
      | nil => simp only [words,summap,add_zero];exact mul_one _
      | cons b v =>
        simp only [words,sum_append,sum_map,prefix_zero,add_zero]
        exact zero_mul _
  | succ d ih =>
    cases u with
    | nil => simp only [words,summap,add_zero];exact FiniteFieldAverage.one_mul _
    | cons a u =>
      cases v with
      | nil => simp only [words,summap,add_zero];exact mul_one _
      | cons b v =>
        have old:=ih (a::u) (b::v)
        rw [words,sum_append,sum_append,sum_map,sum_map,sum_map] at old ⊢
        rw [prefix_step,prefix_step,prefix_step,←ih u (b::v),←ih (a::u) v,←ih u v,
          cutoff_succ_cons S d a u,cutoff_succ_cons S d b v,add_mul,mul_add,mul_add,old,law]
        ac_rfl

theorem evaluated {K : Type u} [CutoffRing K] {q : Nat} (hq : 0<q) (one : (1:K)≠0)
    (hd : Joint.DomainLaw K) (u v : Word) (pu : Positive u) (pv : Positive v) :
    li (K:=K) q u*li q v=summap (li q) (words u v) := by
  apply Series.ext;funext n
  let d:=n+1
  let S:=degreeFactor (K:=K) q
  have stable (w : Word) (pw : Positive w) : Analytic.Weak.agrees n (cutoff S d w) (li q w) := by
    intro i hi;cases w with
    | nil => rfl
    | cons a t => exact li_coefficient_stable hq one hd t (pw a (List.mem_cons_self ..)) (by dsimp [d];omega)
  have p:=(Analytic.Weak.agrees_ring n).mul (stable u pu) (stable v pv)
  have sums (l : List Word) (pos : ∀w∈l,Positive w) : Analytic.Weak.agrees n (summap (cutoff S d) l) (summap (li q) l) := by
    induction l with
    | nil => exact (Analytic.Weak.agrees_ring n).zero
    | cons a l ih => exact (Analytic.Weak.agrees_ring n).add (stable a (pos _ (List.mem_cons_self ..)))
                       (ih (fun x hx=>pos x (List.mem_cons_of_mem _ hx)))
  rw [finite S (fun _ a b=>Analytic.pow_sum _ a b)] at p
  exact (p n (Nat.le_refl _)).symm.trans (sums _ (positive u v pu pv) n (Nat.le_refl _))

end MZV.Carlitz.Harmonic
