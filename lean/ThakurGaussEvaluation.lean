import ThakurGaussNormalizer
universe w
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open Carlitz.Analytic
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a*b) := ⟨mul_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a*b) := ⟨mul_comm⟩
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a+b) := ⟨add_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a+b) := ⟨add_comm⟩

def eval (g : Nat → R) (n : Nat) (z : R) := degreeSum (fun i => g i*powK z i) n

theorem ds_zero (n : Nat) : degreeSum (fun _ => (0:R)) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degreeSum,ih,add_zero]

theorem ds_add (u v : Nat→R) (n : Nat) : degreeSum (fun i => u i+v i) n=degreeSum u n+degreeSum v n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [degreeSum,ih,degreeSum,degreeSum];ac_rfl

theorem ds_times (u : Nat→R) (c : R) (n : Nat) : degreeSum (fun i => c*u i) n=c*degreeSum u n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [degreeSum,ih,degreeSum,mul_add]

theorem ds_first (u : Nat→R) (n : Nat) : degreeSum u (n+1)=u 0+degreeSum (fun i => u (i+1)) n := by
  induction n with
  | zero => change 0+u 0=u 0+0;rw [zero_add,add_zero]
  | succ n ih => rw [degreeSum,ih,degreeSum,add_assoc]

theorem eval_linear (c : R) (g : Nat→R) (n : Nat) (z : R) :
    eval (fun i => c*g i) n z=c*eval g n z := by
  simp only [eval,mul_assoc,ds_times]

theorem eval_sum (g h : Nat→R) (n : Nat) (z : R) :
    eval (fun i => g i+h i) n z=eval g n z+eval h n z := by
  simp [eval,add_mul,ds_add]

theorem eval_monol (k : Nat) (z : R) (g : Series R) (c : R) (N : Nat) :
    eval (monomial k c*g).coeff (N+k) z = c*powK z k*eval g.coeff N z := by
  have formula (n : Nat) : (monomial k c*g).coeff n*powK z n =
      if k≤n then (c*powK z k)*(g.coeff (n-k)*powK z (n-k)) else 0 := by
    rw [monomial_mul_coeff]
    split <;> rename_i h
    · rw [show powK z n=powK z k*powK z (n-k) by rw [←pow_add, Nat.add_sub_of_le h]]
      ac_rfl
    · exact zero_mul _
  change degreeSum _ _=_
  rw [funext formula]
  induction N with
  | zero =>
    have h : degreeSum (fun n => if k≤n then c*powK z k*(g.coeff (n-k)*powK z (n-k)) else 0) k=degreeSum (fun _ => 0) k :=
      PacketCoefficients.degree_eq k (fun i hi => if_neg (by omega))
    rw [Nat.zero_add,h,ds_zero,eval,degreeSum,mul_zero]
  | succ N ih =>
    rw [show N+1+k=N+k+1 by omega,degreeSum,ih,if_pos (by omega),Nat.add_sub_cancel]
    change _=(c*powK z k)*(eval g.coeff N z+g.coeff N*powK z N)
    rw [mul_add]

theorem eval_extend (g : Nat → R) (z : R) (a b : Nat) (le : a≤b) (van : ∀i,a≤i → g i=0) :
    eval g b z=eval g a z := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases det : a=b+1
    · rw [det]
    · change eval g b z+g b*powK z b=_
      rw [van b (by omega),zero_mul,add_zero,ih (by omega)]

theorem eval_mono (r : Nat) (c z : R) (N : Nat) (rN : r<N) :
    eval (monomial r c).coeff N z=c*powK z r := by
  induction N with
  | zero => omega
  | succ N ih =>
    change eval (monomial r c).coeff N z+(if N=r then c else 0)*powK z N=_
    by_cases e : r=N
    · subst N;rw [if_pos rfl]
      have h : eval (monomial r c).coeff r z=degreeSum (fun _ => 0) r := by
        apply PacketCoefficients.degree_eq;intro i il
        change (if i=r then c else 0)*_=0
        rw [if_neg (by omega),zero_mul]
      rw [h,ds_zero,zero_add]
    · rw [if_neg (by omega),zero_mul,add_zero,ih (by omega)]

theorem eval_pow_shift (z b : R) (t M : Nat) (tm : t<M) :
    eval (powK (translate b) t).coeff M z=powK (z-b) t := by
  have ord (k : Nat) : Bounded (powK (translate b) k) k := fun n hn => (shift_power_coeff b k n).trans (if_neg (by omega))
  have core (k : Nat) : eval (powK (translate b) k).coeff (k+1) z=powK (z-b) k := by
    induction k with
    | zero =>
      change eval (monomial 0 (1:R)).coeff 1 z=1
      rw [eval_mono 0 _ _ _ (by omega),powK,mul_one]
    | succ k ih =>
      let P := powK (translate b) k
      have prod : powK (translate b) (k+1)=CarlitzSubspace.X 1*P+monomial 0 (-b)*P := by
        change (CarlitzSubspace.X 1-constants.cast b)*P=_
        rw [sub_eq_add_neg,add_mul,←constants.neg];rfl
      rw [prod]
      change eval (fun i => (monomial 1 (1:R)*P).coeff i+(monomial 0 (-b)*P).coeff i) (k+1+1) z=_
      rw [eval_sum,
        eval_monol 1 z P 1 (k+1),show k+1+1=k+1+1+0 by omega,eval_monol 0 z P (-b) (k+1+1),
        eval_extend P.coeff z (k+1) (k+1+1) (by omega) (fun i hi => ord k i (by omega))]
      simp only [P,ih,powK,one_mul,mul_one,sub_eq_add_neg,add_mul]
  rw [eval_extend _ _ (t+1) M tm (fun n hn => ord t n (by omega)),core]

/-- The finite-field average of a polynomial represented by its Taylor
coefficients can be evaluated at an arbitrary scalar argument. -/
theorem eval_average (A : Alphabet K) (C : ScalarMap K R) (b : R) (g : Nat → R) (M n : Nat)
    (mn : M≤n) (z : R) :
    eval (avg A C b g M) n z=trace A.elems (fun a => eval g M (z-C.cast a*b)) := by
  induction M with
  | zero =>
    change degreeSum (fun i => 0*powK z i) n=trace A.elems (fun _ => 0)
    simp only [zero_mul,ds_zero,FiniteFieldAverage.trace_zero]
  | succ M ih =>
    have row : avg A C b g (M+1)=fun i => avg A C b g M i+
        g M*(trace A.elems (fun a => powK (translate (C.cast a*b)) M)).coeff i := by
      funext i
      change _+(if i≤M then _ else 0)=_+_
      rw [avg_scaled_power];congr 1
      by_cases il : i≤M
      · simp only [if_pos il];ac_rfl
      · simp only [if_neg il,mul_zero]
    rw [row,eval_sum,eval_linear,ih (by omega)]
    have linear_trace (ls : List K) (h : K→Series R) : eval (trace ls h).coeff n z=
        trace ls (fun a => eval (h a).coeff n z) := by
      induction ls with
      | nil => change degreeSum (fun i => 0*powK z i) n=0;simp only [zero_mul,ds_zero]
      | cons a ls ih =>
        change eval (fun i => (h a).coeff i+(trace ls h).coeff i) n z=_+_
        rw [eval_sum,ih];rfl
    rw [linear_trace,trace_congr _ _ (fun a => powK (z-C.cast a*b) M) (fun a _ => eval_pow_shift _ _ _ n (by omega)),←trace_mul,←trace_add]
    rfl

end MZV.ThakurGauss
