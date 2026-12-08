import OrdinarySummation
/-! The ordinary polynomial lifting theorem for actual subcritical sums.
A single rational denominator clears all coefficients before applying
the normalized summation kernel. -/
namespace MZV.OrdinaryGauge
open Thakur CutoffRing Carlitz Carlitz.Analytic Carlitz.Analytic.Kernel
open CarlitzInterpolation FieldMoments FiniteFieldAverage CarlitzInterpolationAmbient CarlitzSubspace
open CarlitzCanonical ValueAlgebra Joint
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
local notation "θ" => theta one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : Series K=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : Series K=>x*y) := ⟨mul_comm⟩

theorem rational_power {s : R} (rs : IsRational hd s) (k : Nat) : IsRational hd (powK s k : R) := by
  induction k with
  | zero => exact rational_one one hd
  | succ k ih => exact rational_mul hd rs ih

theorem theta_rational : IsRational hd θ :=
  ⟨1,CarlitzSubspace.X 1,_,one_poly,⟨1,bounded_X 1⟩,rfl⟩

private theorem single_clear {s : R} (rs : IsRational hd s) :
    ∃ u v : Series K, v≠0 ∧ Polynomial v ∧ Polynomial u ∧ (incl one hd).cast v*s=(incl one hd).cast u := by
  obtain ⟨u,v,n,hu,hv,rfl⟩:=rs
  refine ⟨u,v,n,hv,hu,?_⟩
  apply Quotient.sound;change (v*u)*1=u*(1*v);rw [mul_one,one_mul,mul_comm]

private theorem joint_clear (z : Nat→R) (rz : ∀i,IsRational hd (z i)) (m : Nat) :
    ∃ (D : Series K) (rows : Rows K) (L : Nat), D≠0 ∧ Polynomial D ∧
      (∀i, Bounded (rows i) L) ∧ (∀i,m≤i → rows i=0) ∧
      ∀ i,i<m → (incl one hd).cast D*z i=(incl one hd).cast (rows i) := by
  induction m with
  | zero =>
    exact ⟨1,fun _=>0,0,seriesOne one,one_poly,fun _ _ _=>rfl,fun _ _=>rfl,by omega⟩
  | succ m ih =>
    obtain ⟨D,F,L,nd,⟨l,bd⟩,bf,supp,eq⟩:=ih
    obtain ⟨u,v,nv,⟨n,bv⟩,⟨a,bu⟩,ee⟩:=single_clear one hd (rz m)
    let G : Rows K := fun i=>if i=m then D*u else v*F i
    refine ⟨v*D,G,max (l+a) (n+L),FieldFrobenius.series_domain hd _ _ nv nd,⟨_,bounded_mul bv bd⟩,?_,?_,?_⟩
    · intro i; by_cases hi : i=m
      · exact fun j hj=>by rw [show G i=D*u from if_pos hi];exact bounded_mul bd bu j (by omega)
      · exact fun j hj=>by rw [show G i=v*F i from if_neg hi];exact bounded_mul bv (bf i) j (by omega)
    · intro i hi;rw [show G i=v*F i from if_neg (by omega),supp i (by omega),mul_zero]
    · intro i hi;rw [(incl one hd).mul]
      by_cases same : i=m
      · subst i;rw [show G m=D*u from if_pos rfl,(incl one hd).mul,←ee];ac_rfl
      · rw [show G i=v*F i from if_neg same,(incl one hd).mul,mul_assoc,eq i (by omega)]

theorem clear_polynomial (F : Series R) (b : Nat) (bf : Bounded F b) (rat : rationalCoefficients one hd F) :
    ∃ (D : Series K) (rows : Rows K) (L : Nat), D≠0 ∧ Polynomial D ∧
      (∀i, Bounded (rows i) L) ∧ (∀i,b<i → rows i=0) ∧
      ordinary one hd rows=Lift ((incl one hd).cast D)*F := by
  let I:=incl one hd
  let z := fun i=>powK θ i*F.coeff i
  have rz (i : Nat) : IsRational hd (z i) := rational_mul hd (rational_power one hd (theta_rational one hd) i) (rat i)
  obtain ⟨D,rows,L,nd,pd,bds,supp,eq⟩:=joint_clear one hd z rz (b+1)
  refine ⟨D,rows,L,nd,pd,bds,supp,?_⟩
  apply Series.ext;funext i;rw [lift_coeff]
  change I.cast (CarlitzSubspace.X i*rows i)=I.cast D*F.coeff i
  rw [I.mul];by_cases low : i≤b
  · rw [←eq i (by omega)];change I.cast (CarlitzSubspace.X i)*(I.cast D*(powK θ i*F.coeff i))=_
    calc
      _ = (powK θ i*I.cast (CarlitzSubspace.X i))*(I.cast D*F.coeff i) := by ac_rfl
      _ = _ := by rw [theta_exponents,one_mul]
  · rw [supp i (by omega),I.zero,bf i (by omega),mul_zero,mul_zero]

private theorem period_scaled {q w : Nat} {v D : Series K} (pd : Polynomial D) (per : Jets.PeriodLine q w v) :
    Jets.PeriodLine q w (D*v) := by
  rcases per with rfl|⟨dv,m⟩
  · exact Or.inl (mul_zero _)
  obtain ⟨T,P,d,p,bT,bP,T0,eq⟩:=m
  obtain ⟨s,bD⟩:=pd
  refine Or.inr ⟨dv,T,D*P,d,s+p,bT,bounded_mul bD bP,T0,?_⟩
  calc
    _ = D*(T*v) := by ac_rfl
    _ = _ := by rw [eq,mul_assoc]

private theorem value_scale (y s : R) (F : Series R) (b : Nat) :
    valueAt y (Lift s*F) b=s*valueAt y F b := by
  unfold valueAt; rw [←degree_scale]
  apply same_sum;intro i _; rw [lift_coeff,mul_assoc]

/-- Ordinary rational polynomial lifting. The terms and their convergent sum
are the actual series in x. The conclusion retains rationality of every
coefficient of the bounded gauge, allowing repeated lifting. -/
theorem lifting {p f q w b : Nat} (hq : 1<q) (size : q=p^f)
    (fr : Geometric.Frobenius K p) (pw : 0<w) (F : Series R)
    (bf : Bounded F b) (rat : rationalCoefficients one hd F) (subcritical : (q-1)*b<q*w)
    (Xn : Nat→Series K) (v : Series K)
    (values : ∀ n, (incl one hd).cast (Xn n)=(incl one hd).cast (degreeFactor q n w)*
      valueAt (iterate q θ n) F b)
    (lim : Weak.Limit (degreeSum Xn) v) (per : Jets.PeriodLine q w v) : Solves one hd q w F := by
  obtain ⟨D,G,L,nD,pD,bG,supp,cleared⟩:=clear_polynomial one hd F b bf rat
  have termwise (n : Nat) : term q w b n G=D*Xn n := by
    apply embed_injective one hd
    change (incl one hd).cast _=(incl one hd).cast _
    rw [term_eval one hd hq (Nat.le_of_lt subcritical),cleared,value_scale,(incl one hd).mul,values];ac_rfl
  have cl : Jets.Converges q w b G (D*v) := by
    intro j; obtain ⟨N,hN⟩:=lim j
    refine ⟨N,fun n hn i hi=>?_⟩
    simp only [termwise,←mul_dsum]
    exact Jets.coefficient_mul_agree D _ _ i (fun t ht=>hN n hn t (Nat.le_trans ht hi))
  have H:=from_period_rows one hd hq size fr pw G bG supp subcritical (D*v) cl (period_scaled pD per)
  obtain ⟨s,rs,sD⟩:=inv_polynomial one hd pD nD
  have out:=solves_scale one hd s rs H
  rw [cleared,←mul_assoc,←constants.mul,sD,constants.one,one_mul] at out
  exact out

end MZV.OrdinaryGauge
