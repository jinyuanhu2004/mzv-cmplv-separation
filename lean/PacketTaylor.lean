import PacketCoefficientData

/-! Taylor expansion in one monic coefficient around an arbitrary unit.
Only finitely many terms affect a specified degree. -/
namespace MZV.PacketCoefficients

open Thakur CutoffRing Carlitz FieldMoments Packets
variable {K : Type u} [CutoffRing K]

private local instance {R : Type v} [CutoffRing R] : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
private local instance {R : Type v} [CutoffRing R] : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
private local instance {R : Type v} [CutoffRing R] : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
private local instance {R : Type v} [CutoffRing R] : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩

private theorem mono_times (i j : Nat) (b c : K) :
    monomial i b * monomial j c = monomial (i+j) (b*c) := by
  apply Series.ext
  funext n
  rw [monomial_mul_coeff]
  change (if i≤n then b*(if n-i=j then c else 0) else 0) = if n=i+j then b*c else 0
  by_cases e : n=i+j
  · rw [if_pos e,if_pos (by omega),if_pos (by omega)]
  · rw [if_neg e]
    by_cases h : i≤n
    · rw [if_pos h,if_neg (by omega),mul_zero]
    · rw [if_neg h]

private theorem mono_add (i : Nat) (b c : K) : monomial i b+monomial i c=monomial i (b+c) := by
  apply Series.ext
  funext n
  change (if n=i then b else 0)+(if n=i then c else 0)=if n=i then b+c else 0
  by_cases h : n=i <;> simp [h,add_zero]

private theorem mono_zero (i : Nat) : monomial i (0:K)=0 := by
  apply Series.ext
  funext n
  change (if n=i then (0:K) else 0)=0
  simp

def taylorTerm (J : Series K) (m : Nat) (b : K) (s k : Nat) : Series K :=
  monomial (m*k) (negBinom s k * scalarPow b k) * seriesPow J (s+k)

private theorem taylor_zero (J : Series K) (m : Nat) (b : K) (s : Nat) :
    taylorTerm J m b s 0 = seriesPow J s := by
  simp only [taylorTerm,Nat.mul_zero,binom_zero,scalarPow,mul_one,Nat.add_zero]
  change (1: Series K)*seriesPow J s=_
  rw [mul_comm,mul_one]

private theorem drop_unit {D J : Series K} (h : D*J=1) (k : Nat) :
    D*seriesPow J (k+1) = seriesPow J k := by
  rw [seriesPow,← mul_assoc,h,mul_comm (1:Series K),mul_one]

private theorem taylor_step_terms {D J : Series K} (h : D*J=1) (m : Nat) (b : K) (s k : Nat) :
    D*taylorTerm J m b (s+1) (k+1) + monomial m b*taylorTerm J m b (s+1) k =
      taylorTerm J m b s (k+1) := by
  simp only [taylorTerm]
  let H := monomial (m*(k+1)) (negBinom (s+1) (k+1)*scalarPow b (k+1))
  have e : D*(H*seriesPow J (s+1+(k+1))) = H*seriesPow J (s+(k+1)) := by
    rw [←mul_assoc,mul_comm D H,mul_assoc,show s+1+(k+1)=(s+(k+1))+1 by omega,drop_unit h]
  rw [e,←mul_assoc (monomial m b),mono_times,show m+m*k=m*(k+1) by rw [Nat.mul_succ,Nat.add_comm],
    show s+1+k=s+(k+1) by omega,←add_mul,mono_add]
  congr 2
  change negBinom (s+1) (k+1) * (b*scalarPow b k) + b*(negBinom (s+1) k * scalarPow b k) =
    negBinom s (k+1) * (b*scalarPow b k)
  calc _ = (negBinom (s+1) (k+1) + negBinom (s+1) k)*(b*scalarPow b k) := by rw [add_mul]; ac_rfl
    _ = _ := by rw [pascal]

private def trunc (J : Series K) (m : Nat) (b : K) (s N : Nat) :=
  degreeSum (taylorTerm J m b s) (N+1)

private theorem trunc_step {D J : Series K} (h : D*J=1) (m : Nat) (b : K) (s N : Nat) :
    (D+monomial m b)*trunc J m b (s+1) N =
      trunc J m b s N + monomial m b*taylorTerm J m b (s+1) N := by
  induction N with
  | zero =>
    change _*(0+taylorTerm J m b (s+1) 0)=(0+taylorTerm J m b s 0)+_
    rw [zero_add,zero_add,add_mul,taylor_zero,taylor_zero,drop_unit h]
  | succ N ih =>
    change _*(trunc J m b (s+1) N+taylorTerm J m b (s+1) (N+1))=
      (trunc J m b s N+taylorTerm J m b s (N+1))+_
    rw [mul_add,ih,add_mul,← taylor_step_terms h m b s N]
    have exch (x y z u : Series K) : (x+y)+(z+u)=(x+(z+y))+u := by
      rw [←add_assoc,add_assoc x y z,add_comm y z]
    exact exch ..

private theorem trunc_initial (J : Series K) (m : Nat) (b : K) (N : Nat) : trunc J m b 0 N=1 := by
  induction N with
  | zero => change 0+taylorTerm J m b 0 0=1; rw [zero_add,taylor_zero]; rfl
  | succ N ih =>
    change trunc J m b 0 N + taylorTerm J m b 0 (N+1)=1
    rw [ih,taylorTerm,negBinom,if_neg (by omega),zero_mul,mono_zero,zero_mul,add_zero]

private def Agree (n : Nat) (f g : Series K) : Prop := ∀ j≤n, f.coeff j=g.coeff j

private theorem agree_prod {f g u v : Series K} {n : Nat} (h : Agree n f g) (h' : Agree n u v) :
    Agree n (f*u) (g*v) := by
  intro j hj
  change sumBelow (j+1) (fun i => f.coeff i.val*u.coeff (j-i.val)) =
    sumBelow (j+1) (fun i => g.coeff i.val*v.coeff (j-i.val))
  apply congrArg (sumBelow _)
  funext i
  rw [h _ (by omega), h' _ (by omega)]

private theorem trunc_invisible (J : Series K) (m : Nat) (hm : 0<m) (b : K) (s N i : Nat)
    (hi : i≤N) : (monomial m b * taylorTerm J m b s N).coeff i = 0 := by
  rw [taylorTerm,← mul_assoc,mono_times,monomial_mul_coeff]
  have hle := Nat.le_mul_of_pos_left N hm
  rw [if_neg (by omega)]

private theorem expansion {D J L : Series K} (h : D*J=1) (m : Nat) (hm : 0<m) (b : K)
    (hL : (D+monomial m b)*L=1) (s N : Nat) :
    Agree N (seriesPow L s) (trunc J m b s N) := by
  induction s with
  | zero => rw [trunc_initial]; exact fun _ _ => rfl
  | succ s ih =>
    have eq : Agree N ((D+monomial m b)*trunc J m b (s+1) N) (trunc J m b s N) := by
      rw [trunc_step h]
      intro i hi
      change _ + (monomial m b*taylorTerm J m b (s+1) N).coeff i=_
      rw [trunc_invisible J m hm b (s+1) N i hi,add_zero]
    have h' := agree_prod (f := L) (g := L) (fun _ _ => rfl) eq
    rw [←mul_assoc,mul_comm L _, hL,mul_comm (1:Series K),mul_one] at h'
    have hi := agree_prod (f := L) (g := L) (fun _ _ => rfl) ih
    exact fun i hh => (hi i hh).trans (h' i hh).symm

private theorem coeff_degreeSum (f : Nat → Series K) (D n : Nat) :
    (degreeSum f D).coeff n = degreeSum (fun k => (f k).coeff n) D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    change (degreeSum f D).coeff n+(f D).coeff n=degreeSum _ D + _
    rw [ih]

private theorem degree_congr {R : Type u} [CutoffRing R] {f g : Nat → R} (D : Nat)
    (h : ∀ i<D, f i=g i) : degreeSum f D=degreeSum g D := by
  induction D with
  | zero => rfl
  | succ D ih => rw [degreeSum,degreeSum,ih (fun i hi => h i (by omega)),h D (by omega)]

/-- Exact finite Taylor expansion of (D+b*x^m)^(-s) at coefficient n,
where D is an arbitrary unit, J=D⁻¹ and L=(D+b*x^m)⁻¹. -/
theorem coefficient_taylor {D J L : Series K} (h : D*J=1) (m : Nat) (hm : 0<m) (b : K)
    (hL : (D+monomial m b)*L=1) (s n : Nat) :
    (seriesPow L s).coeff n =
      degreeSum (fun k => if m*k≤n then
        (negBinom s k*scalarPow b k)*(seriesPow J (s+k)).coeff (n-m*k) else 0) (n+1) := by
  rw [expansion h m hm b hL s n n (Nat.le_refl _),trunc,coeff_degreeSum]
  apply degree_congr
  intro k _
  exact monomial_mul_coeff _ _ _ _

end MZV.PacketCoefficients
