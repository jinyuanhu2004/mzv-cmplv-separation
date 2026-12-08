import ThakurGaussBound
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint GeneralGrowth PacketCoefficients
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a+b) := ⟨add_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a+b) := ⟨add_comm⟩
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a*b) := ⟨mul_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a*b) := ⟨mul_comm⟩

def PolyFun (R : Type v) [CutoffRing R] (F : Series R→Series R) : Prop :=
  ∃g : Nat→R, ∃N, F=poly g N

private theorem padded (g : Nat→R) (a b : Nat) (le : a≤b) (v : Series R) :
    poly (fun i => if i<a then g i else 0) b v=poly g a v := by
  induction b with
  | zero =>
    rw [show a=0 by omega];rfl
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq];apply degree_eq
      intro i hi;dsimp only;rw [if_pos hi]
    · change poly (fun i=>if i<a then g i else 0) b v+constants.cast (if b<a then g b else 0)*powK v b=_
      rw [if_neg (by omega),constants.zero,zero_mul,add_zero,ih (by omega)]

theorem polyfun_zero : PolyFun R (fun _=>0) := ⟨fun _=>0,0,rfl⟩

theorem polyfun_monomial (c : R) (k : Nat) : PolyFun R (fun v=>constants.cast c*powK v k) := by
  refine ⟨fun i=>if i=k then c else 0,k+1,?_⟩
  funext v
  change _=degreeSum _ k+constants.cast (if k=k then c else 0)*powK v k
  rw [if_pos rfl,degree_eq k (g:=fun _=>0) (fun i hi=>by dsimp only;rw [if_neg (by omega),constants.zero,zero_mul]),ds_zero,zero_add]

theorem polyfun_add {F G : Series R→Series R} (f : PolyFun R F) (g : PolyFun R G) :
    PolyFun R (fun z=>F z+G z) := by
  obtain ⟨u,m,rfl⟩ := f;obtain ⟨v,n,rfl⟩ := g
  let N := max m n
  refine ⟨fun i => (if i<m then u i else 0)+(if i<n then v i else 0),N,?_⟩
  funext z
  rw [←padded u m N (Nat.le_max_left ..),←padded v n N (Nat.le_max_right ..)]
  simp only [poly,constants.add,add_mul,ds_add]

theorem polyfun_monomial_mul {F : Series R→Series R} (f : PolyFun R F) (c : R) (r : Nat) :
    PolyFun R (fun z=>constants.cast c*powK z r*F z) := by
  obtain ⟨g,N,rfl⟩ := f
  let h := fun i => if r≤i then c*g (i-r) else 0
  have de (n : Nat) (z : Series R) : constants.cast c*powK z r*poly g n z=poly h (n+r) z := by
    induction n with
    | zero =>
      rw [Nat.zero_add,show poly g 0 z=0 from rfl,mul_zero]
      change _=degreeSum _ r
      rw [degree_eq r (g:=fun _ => 0) (fun i hi => by simp [h,show ¬r≤i by omega,constants.zero,zero_mul]),ds_zero]
    | succ n ih =>
      rw [show n+1+r=n+r+1 by omega]
      change _*(poly g n z+constants.cast (g n)*powK z n)=poly h (n+r) z+constants.cast (h (n+r))*powK z (n+r)
      rw [mul_add,ih,show h (n+r)=c*g n by simp [h],constants.mul,pow_add];ac_rfl
  exact ⟨h,N+r,funext (de N)⟩

theorem polyfun_mul {F G : Series R→Series R} (f : PolyFun R F) (g : PolyFun R G) :
    PolyFun R (fun z=>F z*G z) := by
  obtain ⟨u,M,rfl⟩ := f
  induction M with
  | zero => simpa only [poly,degreeSum,zero_mul] using (polyfun_zero (R:=R))
  | succ M ih =>
    have h := polyfun_add ih (polyfun_monomial_mul g (u M) M)
    have eq : (fun z=>poly u (M+1) z*G z)=fun z=>poly u M z*G z+(constants.cast (u M)*powK z M)*G z :=
      funext (fun z=>add_mul ..)
    rw [eq];exact h

theorem polyfun_one : PolyFun R (fun _=>1) := by
  simpa only [powK,constants.one,mul_one] using polyfun_monomial (1:R) 0

theorem polyfun_identity : PolyFun R id := by
  simpa only [powK,constants.one,one_mul,mul_one,id] using polyfun_monomial (1:R) 1

theorem polyfun_const (c : R) : PolyFun R (fun _=>constants.cast c) := by
  simpa only [powK,mul_one] using polyfun_monomial c 0

theorem polyfun_pow {F : Series R→Series R} (f : PolyFun R F) (n : Nat) : PolyFun R (fun z=>powK (F z) n) := by
  induction n with
  | zero => exact polyfun_one
  | succ n ih => exact polyfun_mul f ih

theorem polyfun_neg {F : Series R→Series R} (f : PolyFun R F) : PolyFun R (fun z=> -(F z)) := by
  have h := polyfun_monomial_mul f (-1) 0
  simpa only [powK,constants.neg,constants.one,mul_one,neg_mul,one_mul] using h

theorem polyfun_sub {F G : Series R→Series R} (f : PolyFun R F) (g : PolyFun R G) :
    PolyFun R (fun z=>F z-G z) := by simpa only [sub_eq_add_neg] using polyfun_add f (polyfun_neg g)

theorem kernel_poly (q : Nat) (b : Nat→R) (d : Nat) : PolyFun R (kernel q (fun i=>constants.cast (b i)) d) := by
  induction d with
  | zero => exact polyfun_identity
  | succ d ih =>
    have c : PolyFun R (fun _ => powK (kernel q (fun i=>constants.cast (b i)) d (constants.cast (b d))) (q-1)) := by
      have map (d : Nat) (z : R) : constants.cast (kernel q b d z)=kernel q (fun i=>constants.cast (b i)) d (constants.cast z) := by
        induction d generalizing z with
        | zero => rfl
        | succ d ih => rw [kernel,map_sub,constants.mul,constants.pow,constants.pow,ih,ih];rfl
      rw [←map,←constants.pow];exact polyfun_const _
    exact polyfun_sub (polyfun_pow ih q) (polyfun_mul c ih)

theorem test_poly (q : Nat) (b : Nat→R) (d : Nat) : PolyFun R (latticeTest q (fun i=>constants.cast (b i)) d) := by
  induction d with
  | zero => exact polyfun_one
  | succ d ih => exact polyfun_mul (polyfun_pow (kernel_poly q b d) _) ih

/-- Every finite polynomial invariant under a shift for each basis
direction satisfies the exact Thakur packet bound. -/
theorem invariant_polynomial_bound (A : Alphabet K) (C : ScalarMap K R) {p f : Nat} (hp : PrimeBase p)
    (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    (eOne : (1:R)≠0) (ed : DomainLaw R) (F : Frobenius (Series (Series R)) A.elems.length)
    (b : Nat→Series R) (orders : ∀i,HasXOrder (b i) (i+1)) (d : Nat)
    (P : Series (Series R)→Series (Series R)) (polynomial : PolyFun (Series R) P)
    (invar : ∀i,i<d → ∀a∈A.elems,∀z,P (z-(comp constants (comp constants C)).cast a*constants.cast (b i))=P z)
    (n v : Nat) (pv : HasXOrder ((P (CarlitzSubspace.X 1)).coeff n) v) :
    degreeOrder A one hd (n+1) d≤d*(n+1)+v+gamma A.elems.length d := by
  obtain ⟨g,M,rep⟩ := polyfun_mul polynomial (test_poly A.elems.length b d)
  let B := max M (n+1)
  have repr : poly (fun i => if i<M then g i else 0) B=fun z=>P z*latticeTest A.elems.length (fun i=>constants.cast (b i)) d z := by
    rw [rep];exact funext (padded g M B (Nat.le_max_left ..))
  exact invariant_trace_bound A C hp one hd size hq eOne ed F b orders d P _ B n v
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)) invar repr pv

end MZV.ThakurGauss
