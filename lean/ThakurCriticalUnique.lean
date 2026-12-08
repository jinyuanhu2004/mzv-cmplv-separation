import ThakurCriticalProfiles
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

theorem lower_sum {v : Int} (a : Nat→R) (n : Nat) (h : ∀i,i<n→Lower one hd (a i) v) :
    Lower one hd (degreeSum a n) v := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih=>exact (ih (fun i hi=>h i (by omega))).add one hd (h n (by omega))

private theorem top {P : Series R} {b : Nat} (bd : Bounded P b) (nz : P≠0) :
    ∃j,P.coeff j≠0 ∧ Bounded P j := by
  have below (N : Nat) : (∀i,i<N→P.coeff i=0) ∨ ∃j,j<N ∧ P.coeff j≠0 ∧ ∀i,j<i→i<N→P.coeff i=0 := by
    induction N with
    | zero=>exact Or.inl (by omega)
    | succ n ih=>
      by_cases e : P.coeff n=0
      · rcases ih with z|⟨j,jb,nz,rest⟩
        · exact Or.inl (fun i hi=>by by_cases eq : i=n;exact eq ▸ e;exact z i (by omega))
        · exact Or.inr ⟨j,by omega,nz,fun i ji hi=>by by_cases eq : i=n;exact eq ▸ e;exact rest i ji (by omega)⟩
      · exact Or.inr ⟨n,by omega,e,by omega⟩
  rcases below (b+1) with z|⟨j,jb,jn,high⟩
  · apply False.elim (nz ?_);apply Series.ext;funext i
    by_cases le : i≤b
    · exact z i (by omega)
    · exact bd i (by omega)
  · refine ⟨j,jn,fun i hi=>?_⟩
    by_cases le : i≤b
    · exact high i hi (by omega)
    · exact bd i (by omega)

theorem exact_add {a b : R} {v : Int} (pure : FractionOrder hd a v) (small : Lower one hd b (v+1)) :
    FractionOrder hd (a+b) v := by
  have r:=lower_sub one hd pure (small.neg one hd) (by omega : v<v+1)
  rwa [sub_eq_add_neg,negneg] at r

/-- A bounded polynomial over the infinity-field fraction model which
vanishes on every Frobenius node is identically zero. -/
theorem node_vanishing {q : Nat} (hq : 1<q) (P : Polynomial.Poly R)
    (z : ∀n,(Polynomial.evaluate (iterate q θ n)).cast P=0) : P=0 := by
  apply Subtype.ext
  change P.val=0
  apply Classical.byContradiction
  intro nz
  obtain ⟨bound,bd⟩:=P.property
  obtain ⟨β,chart⟩:=least_chart_exists one hd bd nz
  obtain ⟨j,nonzero,bj⟩:=top one hd bd nz
  obtain ⟨v,ord⟩:=fracOrder_exists one hd nonzero
  let d:=(v-β).toNat+1
  let Q:=q^d
  have qp : v-β<(Q:Int) := by
    have lt : d<Q:=Nat.lt_pow_self hq
    dsimp only [d] at lt;omega
  let y:=iterate q θ d
  let value:=fun i=>P.val.coeff i*powK y i
  let v0 : Int:=v-(Q*j:Nat)
  have oo (i : Nat) : FractionOrder hd ((powK y i):R) (-((Q*i:Nat):Int)) := by
    have a:=fracOrder_pow one hd (node_order one hd q d) i
    exact (show (-((q^d:Nat):Int))*(i:Int)= -((Q*i:Nat):Int) by dsimp only [Q];rw [Int.neg_mul,Int.natCast_mul]) ▸ a
  have lo : Lower one hd (degreeSum value j) (v0+1) := by
    apply lower_sum;intro i ij
    have m := (chart.bound i).mul one hd (show Lower one hd (powK y i) _ from Or.inr ⟨_,oo i,Int.le_refl _⟩)
    apply m.mono one hd
    have diff:=Nat.mul_le_mul_left Q (show i+1≤j by omega)
    rw [Nat.mul_succ] at diff;dsimp only [v0];omega
  have final : FractionOrder hd (value j) v0 := by
    simpa [v0,Int.sub_eq_add_neg] using fracOrder_mul one hd ord (oo j)
  have nonz:=fracOrder_nonzero one hd (exact_add one hd final lo)
  apply nonz
  have e:=z d
  change Polynomial.chosenValue y P=0 at e;rw [Polynomial.value_eq y P bj] at e
  change degreeSum value j+value j=0 at e
  rw [add_comm];exact e

theorem represents_unique {q w : Nat} (hq : 1<q) {S : Nat→Series K} {P F : Polynomial.Poly R}
    (a : Represents one hd hq w S P) (b : Represents one hd hq w S F) : P=F := by
  have eq:=node_vanishing one hd hq (P-F) (fun n=>by rw [map_sub,a.2.2,b.2.2,sub_eq_add_neg,add_neg])
  rw [←sub_plus P F,eq,zero_add]

end MZV.ThakurGauss
