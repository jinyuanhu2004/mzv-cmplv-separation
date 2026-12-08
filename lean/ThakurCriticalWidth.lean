import ThakurGaussAttainment
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical Carlitz.Analytic ValueAlgebra
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

/-- The first and last coefficient indices attaining a fixed Gauss order. -/
structure ChartSpan (P : Series R) (v : Int) (l r : Nat) : Prop where
  bound : ChartBound one hd P v
  left : FractionOrder hd (P.coeff l) v
  right : FractionOrder hd (P.coeff r) v
  ordered : l≤r
  outside : ∀i,i<l ∨ r<i → Lower one hd (P.coeff i) (v+1)

theorem leastN {P : Nat→Prop} (h : ∃i,P i) : ∃j,P j ∧ ∀i,P i→j≤i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃i,i<n ∧ P i
    · obtain ⟨i,il,p⟩:=e;exact ih i il p
    · refine ⟨n,hn,fun i ip=>?_⟩
      by_cases small : i<n
      · exact False.elim (e ⟨i,small,ip⟩)
      · omega

theorem span_exists {P : Series R} {v : Int} {b : Nat} (bv : Bounded P b) (pv : LeastChart one hd P v) :
    ∃l r,ChartSpan one hd P v l r := by
  obtain ⟨l,ol,first⟩:=leastN pv.attained
  have le (j : Nat) (ord : FractionOrder hd (P.coeff j) v) : j≤b := by
    by_cases h : j≤b
    · exact h
    · exact False.elim (fracOrder_nonzero one hd ord (bv j (by omega)))
  obtain ⟨s,⟨r,orr,e⟩,last⟩:=leastN (P:=fun n=>∃j,FractionOrder hd (P.coeff j) v ∧ b-j=n)
    ⟨b-l,l,ol,rfl⟩
  refine ⟨l,r,pv.bound,ol,orr,first r orr,?_⟩
  intro j out
  rcases pv.bound j with ze|⟨n,on,vn⟩
  · exact Or.inl ze
  · have ne : n≠v := by
      intro eq;subst n
      have lb:=first j on
      have ub:=last (b-j) ⟨j,on,rfl⟩
      have jr:=le j on
      have rr:=le r orr
      omega
    exact Or.inr ⟨n,on,by omega⟩

private theorem unit_binomial (P : Series R) (i : Nat) :
    (nodeFactor 1 (1:R)*P).coeff i=P.coeff i-(if 0<i then P.coeff (i-1) else 0) := by
  rw [nodeFactor,sub_mul]
  change (Lift (1:R)*P).coeff i-(monomial 1 (1:R)*P).coeff i=_
  rw [lift_coeff,one_mul,monomial_mul_coeff]
  by_cases h : 0<i
  · rw [if_pos h,if_pos (by omega),one_mul]
  · rw [if_neg h,if_neg (by omega)]

theorem span_step {P : Series R} {v : Int} {l r : Nat} (h : ChartSpan one hd P v l r) :
    ChartSpan one hd (nodeFactor 1 (1:R)*P) v l (r+1) := by
  have prev (n : Nat) (i : Int) (b : ∀k,k+1=n→Lower one hd (P.coeff k) i) :
      Lower one hd (if 0<n then P.coeff (n-1) else 0) i := by
    split
    · exact b _ (by omega)
    · exact Or.inl rfl
  refine ⟨fun i=>?_,?_,?_,by have := h.ordered;omega,fun i out=>?_⟩
  · rw [unit_binomial,sub_eq_add_neg]
    exact (h.bound i).add one hd ((prev i v (fun k _=>h.bound k)).neg one hd)
  · rw [unit_binomial]
    exact lower_sub one hd h.left (prev l (v+1) (fun k hi=>h.outside k (Or.inl (by omega)))) (by omega)
  · rw [unit_binomial,if_pos (by omega),Nat.add_sub_cancel]
    exact sub_lower one hd (h.outside (r+1) (Or.inr (by omega))) h.right (by omega)
  · rw [unit_binomial,sub_eq_add_neg]
    exact (h.outside i (by omega)).add one hd ((prev i (v+1) (fun k hk=>h.outside k (by omega))).neg one hd)

theorem span_power {P : Series R} {v : Int} {l r : Nat} (h : ChartSpan one hd P v l r) (m : Nat) :
    ChartSpan one hd (powK (nodeFactor 1 (1:R)) m*P) v l (r+m) := by
  induction m with
  | zero => simpa only [powK,one_mul,Nat.add_zero] using h
  | succ m ih => rw [powK,mul_assoc];exact span_step one hd ih

/-- Two polynomials agree at level v if all coefficient differences
have order strictly greater than v. -/
def AgreeAt (P Q : Series R) (v : Int) := ChartBound one hd (P-Q) (v+1)

private theorem negaddR (a b : R) : -(a+b)= -a + -b := by
  letI : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩
  symm;apply neg_unique
  calc _ = (-a+a)+(-b+b) := by ac_rfl
       _ = _ := by rw [left_neg,left_neg,add_zero]

private theorem exact_transfer {a b : R} {v : Int} (close : Lower one hd (a-b) (v+1))
    (e : FractionOrder hd a v) : FractionOrder hd b v := by
  have s : a-(a-b)=b := by rw [sub_eq_add_neg,sub_eq_add_neg,negaddR,negneg,←add_assoc,add_neg,zero_add]
  rw [←s];exact lower_sub one hd e close (by omega)

theorem agree_symm {P Q : Series R} {v : Int} (h : AgreeAt one hd P Q v) : AgreeAt one hd Q P v := by
  intro i
  have ch := (h i).neg one hd
  change Lower one hd (-(P.coeff i-Q.coeff i)) _ at ch
  change Lower one hd (Q.coeff i-P.coeff i) _
  have z : -(P.coeff i-Q.coeff i)=Q.coeff i-P.coeff i := by
    rw [sub_eq_add_neg,negaddR,negneg,sub_eq_add_neg,add_comm]
  rwa [z] at ch

theorem agree_bound {P Q : Series R} {v : Int} (h : AgreeAt one hd P Q v) (bound : ChartBound one hd Q v) :
    ChartBound one hd P v := by
  intro i
  rw [←sub_plus (P.coeff i) (Q.coeff i)]
  exact ((h i).mono one hd (by omega : v≤v+1)).add one hd (bound i)

theorem agree_least {P Q : Series R} {v : Int} (h : AgreeAt one hd P Q v) (pv : LeastChart one hd P v) :
    LeastChart one hd Q v := by
  obtain ⟨i,oi⟩:=pv.attained
  exact ⟨agree_bound one hd (agree_symm one hd h) pv.bound,i,exact_transfer one hd (h i) oi⟩

/-- Multiplicity at X=1 on the first nonzero coefficient polynomial
forces two attained indices at least m apart. -/
theorem multiplicity_width {P T : Series R} {v : Int} {b m : Nat} (p : LeastChart one hd P v)
    (bt : Bounded T b) (close : AgreeAt one hd P (powK (nodeFactor 1 (1:R)) m*T) v) :
    ∃l r,FractionOrder hd (P.coeff l) v ∧ FractionOrder hd (P.coeff r) v ∧ l+m≤r := by
  let U := powK (nodeFactor 1 (1:R)) m*T
  have u : LeastChart one hd U v := agree_least one hd close p
  have nz : T≠0 := by
    intro z;obtain ⟨j,ord⟩ := u.attained;apply fracOrder_nonzero one hd ord
    dsimp only [U];rw [z,mul_zero];rfl
  obtain ⟨w,tw⟩:=least_chart_exists one hd bt nz
  obtain ⟨l,r,span⟩:=span_exists one hd bt tw
  have os:=span_power one hd span m
  have eq : w=v := by
    have low:=exact_le_lower one hd os.left (u.bound l)
    obtain ⟨i,oi⟩:=u.attained
    have hi:=exact_le_lower one hd oi (os.bound i);omega
  subst w
  have sym:=agree_symm one hd close
  exact ⟨l,r+m,exact_transfer one hd (sym l) os.left,exact_transfer one hd (sym _) os.right,
    Nat.add_le_add_right span.ordered _⟩

end MZV.ThakurGauss
