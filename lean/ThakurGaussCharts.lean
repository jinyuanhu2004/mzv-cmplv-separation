import ThakurGaussValuation
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open ValueAlgebra CarlitzInterpolation CarlitzInterpolationAmbient PacketCoefficients
variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

/-- Every coefficient in the independent chart variable has x-adic
order at least n. Integral n is allowed to be negative. -/
def ChartBound (one : (1:K)≠0) (hd : DomainLaw K) (F : Series (Coefficient one hd)) (n : Int) :=
  ∀k,Lower one hd (F.coeff k) n

theorem chart_mono {F : Series (Coefficient one hd)} {n t : Int} (h : ChartBound one hd F n) (t' : t≤n) :
    ChartBound one hd F t := fun i=>(h i).mono one hd t'

theorem chart_add {F G : Series (Coefficient one hd)} {n : Int} (a : ChartBound one hd F n) (b : ChartBound one hd G n) :
    ChartBound one hd (F+G) n := fun i=>(a i).add one hd (b i)

theorem chart_neg {F : Series (Coefficient one hd)} {n : Int} (h : ChartBound one hd F n) :
    ChartBound one hd (-F) n := fun i=>(h i).neg one hd

theorem chart_mul {F G : Series (Coefficient one hd)} {m n : Int} (a : ChartBound one hd F m) (b : ChartBound one hd G n) :
    ChartBound one hd (F*G) (m+n) := by
  intro i
  have finite (N : Nat) (h : Fin N→Coefficient one hd) (low : ∀j,Lower one hd (h j) (m+n)) :
      Lower one hd (sumBelow N h) (m+n) := by
    induction N with
    | zero => exact Or.inl rfl
    | succ N ih => exact (low 0).add one hd (ih (fun j=>h j.succ) (fun j=>low j.succ))
  exact finite _ _ (fun j => (a j.val).mul one hd (b (i-j.val)))

theorem chart_monomial {c : Coefficient one hd} {n : Int} (v : FractionOrder hd c n) (k : Nat) :
    ChartBound one hd (monomial k c) n := by
  intro i;change Lower one hd (if i=k then c else 0) n
  split
  · exact Or.inr ⟨n,v,Int.le_refl _⟩
  · exact Or.inl rfl

theorem chart_pow {F : Series (Coefficient one hd)} {n : Int} (v : ChartBound one hd F n) (j : Nat) :
    ChartBound one hd (powK F j) (n*(j:Int)) := by
  induction j with
  | zero => simpa [powK] using chart_monomial one hd (fracOrder_one one hd) 0
  | succ j ih =>
    have h := chart_mul one hd v ih
    simpa only [Int.natCast_succ,Int.mul_add,Int.mul_one,Int.add_comm] using h

/-- Generic node with chart variable y=θ^(q^d)X. -/
def scaledNode (q d : Nat) : Series (Coefficient one hd) :=
  monomial 1 (iterate q (theta one hd) d)

noncomputable def chartCoefficient {q : Nat} (hq : 1<q) (d i : Nat) : Series (Coefficient one hd) :=
  g (mapNodes constants (nodes one hd hq)) (scaledNode one hd q d) i

def chartCost (q d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => q*chartCost q d i+(q^(d+1)-q^(i+1))

theorem chart_g_step {q : Nat} (hq : 1<q) (d i : Nat) :
    chartCoefficient one hd hq d (i+1)=constants.cast ((nodes one hd hq).inv i)*
    (iterate q (constants.cast (theta one hd)) (i+1)-powK (scaledNode one hd q d) q)*
      powK (chartCoefficient one hd hq d i) q := by
  dsimp [chartCoefficient,g,invD,numerator,mapNodes]
  rw [pow_mul]
  letI : Std.Associative (fun a b : Series (Coefficient one hd)=>a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Series (Coefficient one hd)=>a*b) := ⟨mul_comm⟩
  ac_rfl

theorem chart_g_bound {q : Nat} (hq : 1<q) (d i : Nat) :
    ChartBound one hd (chartCoefficient one hd hq d i) (-(chartCost q d i:Nat)) := by
  induction i with
  | zero =>
    change ChartBound one hd (1*1) (-((0:Nat):Int))
    rw [mul_one];exact chart_monomial one hd (fracOrder_one one hd) 0
  | succ i ih =>
    have ij := chart_monomial one hd (invnode_order one hd hq i) 0
    have t := chart_monomial one hd (node_order one hd q (i+1)) 0
    change ChartBound one hd (constants.cast (iterate q (theta one hd) (i+1))) _ at t
    rw [map_iter] at t
    have n := chart_pow one hd (chart_monomial one hd (node_order one hd q d) 1) q
    change ChartBound one hd (powK (scaledNode one hd q d) q) _ at n
    have e : (-(q^d:Nat):Int)*q= -(q^(d+1):Nat) := by rw [Nat.pow_succ,Int.natCast_mul,Int.neg_mul]
    rw [e] at n
    let ij' : Int := -(max (q^(d+1)) (q^(i+1)):Nat)
    have h₁ : ij'≤ -(q^(i+1):Nat) := by dsimp [ij'];exact Int.neg_le_neg (by exact_mod_cast Nat.le_max_right (q^(d+1)) (q^(i+1)))
    have h₂ : ij'≤ -(q^(d+1):Nat) := by dsimp [ij'];exact Int.neg_le_neg (by exact_mod_cast Nat.le_max_left (q^(d+1)) (q^(i+1)))
    have f := chart_add one hd (chart_mono one hd t h₁) (chart_neg one hd (chart_mono one hd n h₂))
    have product := chart_mul one hd (chart_mul one hd ij f) (chart_pow one hd ih q)
    rw [chart_g_step one hd]
    have deg : (q^(i+1):Nat)+ij'+(-(chartCost q d i:Nat):Int)*q= -(chartCost q d (i+1):Nat) := by
      dsimp only [ij',chartCost]
      have mul : (-(chartCost q d i:Nat):Int)*↑q= -↑(q*chartCost q d i) := by rw [Int.neg_mul,Nat.mul_comm,Int.natCast_mul]
      rw [mul]
      by_cases le : q^(d+1)≤q^(i+1)
      · rw [Nat.max_eq_right le,Nat.sub_eq_zero_of_le le];omega
      · rw [Nat.max_eq_left (by omega)];omega
    rw [←deg];exact product

theorem gamma_step {q : Nat} (hq : 1<q) (n : Nat) :
    gamma q (n+1)=gamma q n+(q^(n+1)-1) := by
  have a := gamma_ellDegree hq (n+1)
  have b := gamma_ellDegree hq n
  change _=q^(n+1)+ellDegree q n at a
  have h := Nat.pow_pos (n:=n+1) (by omega : 0<q);omega

/-- The upper Gauss degree of each g_i from the exact node profile. -/
theorem normalized_g_cost {q : Nat} (hq : 1<q) (d i : Nat) :
    chartCost q d i+slope q d i=q^i*gamma q d := by
  induction i with
  | zero => simp [chartCost,slope]
  | succ i ih =>
    rw [chartCost,slope,Nat.pow_succ']
    have prev := congrArg (q*·) ih
    simp only [Nat.mul_add,slope,←Nat.mul_assoc,←Nat.pow_succ'] at prev
    by_cases le : i<d
    · rw [show d-i=(d-(i+1))+1 by omega,gamma_step hq,Nat.mul_add] at prev
      have jp : 0<q^(d-(i+1)+1) := Nat.pow_pos (by omega)
      have join : q^(i+1)*(q^(d-(i+1)+1)-1)+q^(i+1)=q^(d+1) := by
        rw [←Nat.mul_succ,show (q^(d-(i+1)+1)-1).succ=q^(d-(i+1)+1) by omega,←Nat.pow_add];congr 1;omega
      rw [←Nat.pow_succ']
      change q*chartCost q d i + (q^(i+1)*gamma q (d-(i+1)) + q^(i+1)*(q^(d-(i+1)+1)-1))=q^(i+1)*gamma q d at prev
      have replace : q^(d+1)-q^(i+1)=q^(i+1)*(q^(d-(i+1)+1)-1) := by omega
      rw [replace];omega
    · have less : q^(d+1)≤q^(i+1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Nat.sub_eq_zero_of_le less,Nat.add_zero,Nat.sub_eq_zero_of_le (by omega : d≤i),
        Nat.sub_eq_zero_of_le (by omega : d≤i+1),gamma,Nat.mul_zero,←Nat.pow_succ'] at prev ⊢
      exact prev

end MZV.ThakurGauss
