import CarlitzResidues

namespace MZV.CarlitzPellarin
open Thakur CutoffRing Carlitz CarlitzSubspace CarlitzInterpolation CarlitzResidues FieldMoments FiniteFieldAverage
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]

def constantTerm : ScalarMap (Series R) R where
  cast f := f.coeff 0
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul f g := mul_constant f g

private theorem at_zero_c {q : Nat} (hq : 1<q) (t : R) (d : Nat) : P q t d 1 0=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [P,ih,pow_one_base,iterate_power,pow_zero_base (Nat.pow_pos (by omega : 0<q)),zero_mul,
      pow_zero_base (by omega),zero_mul,sub_eq_add_neg,neg_zero,add_zero]

private theorem deriv_order {q : Nat} (F : Frobenius (Series R) q) (t : R) (d : Nat) :
    ∃ w : Series R, deriv q (Lift t) (-X 1) d=X (q^d-1)*w := by
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  induction d with
  | zero => exact ⟨1,(mul_one _).symm⟩
  | succ d ih =>
    obtain ⟨w,ew⟩ := ih
    have Q : 0<q^d := Nat.pow_pos (by have := F.size;omega)
    have negX : -X (K:=R) 1=X 1* -(1:Series R) := by rw [mul_neg,mul_one]
    rw [deriv,ew,negX,iterate_power,pow_mul,pow_mul (X 1),Xpow,Nat.one_mul,pow_mul,Xpow]
    let h := powK (powK (-(1:Series R)) (q^d)) (q-1)*powK (D q (Lift t) d) (q-1)
    refine ⟨-(h*w),?_⟩
    have ex : q^d*(q-1)+(q^d-1)=q^(d+1)-1 := by
      rw [Nat.pow_succ,Nat.mul_sub,Nat.mul_one]
      have := Nat.le_mul_of_pos_right (q^d) (by have := F.size;omega : 0<q)
      omega
    have xe : (X (q^d*(q-1))*X (q^d-1) : Series R)=X (q^(d+1)-1) := (Xadd ..).trans (congrArg X ex)
    rw [neg_mul,mul_neg,←xe]
    apply congrArg Neg.neg
    dsimp only [h]
    ac_rfl

def positiveMoments (a : R) : Series R := ⟨fun k => powK a k⟩

private theorem positive_inverse (a : R) : (1-Lift a*X 1)*positiveMoments a=1 := by
  rw [sub_mul,one_mul,mul_assoc]
  apply Series.ext;funext n
  change powK a n-(monomial 0 a*(X 1*positiveMoments a)).coeff n=_
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,monomial_mul_coeff,one_mul]
  cases n with
  | zero => rw [if_neg (by decide : ¬1≤0),mul_zero,sub_eq_add_neg,neg_zero,add_zero];rfl
  | succ n => rw [if_pos (by omega),Nat.add_sub_cancel];change _-(a*powK a n)=0;exact
                (sub_eq_add_neg _ _).trans (add_neg _)

private theorem coeff_trace {α : Type s} (ls : List α) (f : α → Series R) (i : Nat) :
    (trace ls f).coeff i=trace ls (fun a => (f a).coeff i) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => change (f a).coeff i+(trace ls f).coeff i=(f a).coeff i+_
                    rw [ih];rfl

/-- The positive-power moments of each affine monic space vanish strictly
below q^d−1. Precomposing with the q-Frobenius in t is allowed. -/
theorem positive_affine_moment_zero (A : Alphabet K) (one : (1:K)≠0) (dom : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (FS : Frobenius (Series R) A.elems.length) (N : Nodes R A.elems.length) (B : ScalarMap K R)
    (b₀ : R) (d k : Nat) (lo : k<A.elems.length^d-1) :
    trace (monics A d) (fun l => powK (b₀+coeffPoly B N.t l) k)=0 := by
  let q := A.elems.length
  let b : Series R := 1-Lift b₀*X 1
  let t := Lift N.t
  let Z : Series R := -X 1
  let A0 := P q t d b Z
  let v (l : List K) := positiveMoments (b₀+coeffPoly B N.t l)
  let H := trace (monics A d) v
  have h (l : List K) (_ : l∈monics A d) : (b+Z*coeffPoly (comp constants B) t l)*v l=1 := by
    have eq : b+Z*coeffPoly (comp constants B) t l=1-Lift (b₀+coeffPoly B N.t l)*X 1 := by
      dsimp only [b,Z,t,Lift]
      rw [←map_coeffPoly,constants.add,add_mul,neg_mul,mul_comm (X 1),sub_eq_add_neg,sub_eq_add_neg]
      let x := constants.cast b₀*X 1
      let y := constants.cast (coeffPoly B N.t l)*X 1
      change 1 + -x + -y=1 + -(x+y)
      rw [add_assoc]
      apply congrArg ((1:Series R)+·)
      apply neg_unique
      letI : Std.Associative (fun a b : Series R => a+b) := ⟨add_assoc⟩
      letI : Std.Commutative (fun a b : Series R => a+b) := ⟨add_comm⟩
      calc
        _ = (-x+x)+(-y+y) := by ac_rfl
        _ = _ := by rw [left_neg,left_neg,add_zero]
    rw [eq]
    exact positive_inverse _
  have eq := partial_fractions A one dom FS (comp constants B) t d b Z v h
  change A0*H=deriv q t Z d at eq
  have c0 : A0.coeff 0=1 := by
    let V := (constantTerm : ScalarMap (Series R) R)
    change V.cast (P q t d b Z)=1
    rw [map_P]
    have eZ : V.cast Z=0 := by change -(0:R)=0;exact neg_zero
    have eb : V.cast b=1 := by
      dsimp only [b]
      rw [map_sub,V.one,V.mul,show V.cast (X 1)=0 from rfl,mul_zero,sub_eq_add_neg,neg_zero,add_zero]
    rw [eZ,eb,at_zero_c FS.size]
  obtain ⟨w,hw⟩ := deriv_order FS N.t d
  have eh : H=X (q^d-1)*(w*unitInverse A0) := by
    have u := unit_inverse c0
    calc
      _ = (A0*unitInverse A0)*H := by rw [u,one_mul]
      _ = (A0*H)*unitInverse A0 := by
        letI : Std.Associative (fun a b : Series R => a*b) := ⟨mul_assoc⟩
        letI : Std.Commutative (fun a b : Series R => a*b) := ⟨mul_comm⟩
        ac_rfl
      _ = _ := by rw [eq,hw,mul_assoc]
  have low := congrArg (fun z : Series R => z.coeff k) eh
  change (trace (monics A d) v).coeff k=(X (q^d-1)*(w*unitInverse A0)).coeff k at low
  rw [coeff_trace,monomial_mul_coeff,if_neg (Nat.not_le_of_gt lo)] at low
  exact low

theorem positive_moment_zero (A : Alphabet K) (one : (1:K)≠0) (dom : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (FS : Frobenius (Series R) A.elems.length) (N : Nodes R A.elems.length) (B : ScalarMap K R)
    (d k : Nat) (lo : k<A.elems.length^d-1) :
    trace (monics A d) (fun l => powK (monic N B d l) k)=0 := positive_affine_moment_zero A one dom FS N B (powK N.t d) d k lo

private theorem with_unit {x y a v : R} (av : a*v=1) (eq : a*x=a*y) : x=y := by
  have hh := congrArg (v*·) eq
  change v*(a*x)=v*(a*y) at hh
  simpa only [←mul_assoc,mul_comm v a,av,one_mul] using hh

private theorem zero_C {q : Nat} (N : Nodes R q) (z : R) : C N 0 z=z := by
  change 0+coeff N 0 0*z=z
  rw [show coeff N 0 0=1 from mul_one _,one_mul,zero_add]

private theorem C_add {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) (a b : R) :
    C N n (a+b)=C N n a+C N n b := by
  apply with_unit (unit_D F N n)
  rw [mul_add,normalize F,normalize F,normalize F,P_add F]

private theorem fixed_C {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) (a : R) (fix : powK a q=a) :
    C N (n+1) a=0 := by
  induction n with
  | zero =>
    apply with_unit (N.unit 0)
    rw [mul_zero,C_step F,zero_C,fix,sub_eq_add_neg,add_neg]
  | succ n ih =>
    apply with_unit (N.unit (n+1))
    rw [mul_zero,C_step F,ih,pow_zero_base (by have := F.size;omega),sub_eq_add_neg,neg_zero,add_zero]

theorem C_shift {q : Nat} (F : Frobenius R q) (N : Nodes R q) (d : Nat) (z : R) :
    C N (d+1) (N.t*z)=iterate q N.t (d+1)*C N (d+1) z+C N d z := by
  let t := N.t
  let br := bracket q t (d+1)
  let D0 := D q t d
  let D1 := D q t (d+1)
  let U := C N (d+1) z
  let V := C N d z
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  have shift := (shift_and_norm F N.t d).1 z 1
  have norm := (shift_and_norm F N.t d).2
  have rec := C_step F N d z
  change br*U=powK V q-V at rec
  have vpow : powK V q=br*U+V := by rw [rec,sub_plus]
  have step : C N (d+1) (t*z)=t*U+powK V q := by
    apply with_unit (unit_D F N (d+1))
    rw [normalize F N,shift]
    change t*P q t (d+1) z 1+br*powK (P q t d z 1) q=D1*(t*U+powK V q)
    rw [←normalize F N (d+1),←normalize F N d,pow_mul,mul_add]
    change t*(D1*U)+br*(powK D0 q*powK V q)=D1*(t*U)+D1*powK V q
    have nb : D1=br*powK D0 q := norm
    rw [nb];ac_rfl
  rw [step,vpow,←add_assoc,←add_mul]
  change (t+(iterate q t (d+1)-t))*U+V=_
  rw [add_comm t,sub_plus]

/-- Newton basis in the evaluation parameter y. -/
def product (q : Nat) (t y : R) : Nat → R
  | 0 => 1
  | n+1 => (y-iterate q t n)*product q t y n

private theorem newton_shift {q : Nat} (F : Frobenius R q) (N : Nodes R q) (z y : R) (m : Nat) :
    degreeSum (fun i => product q N.t y i*C N i (N.t*z)) (m+1)=
      y*degreeSum (fun i => product q N.t y i*C N i z) m +
      product q N.t y m*iterate q N.t m*C N m z := by
  let t := N.t
  let b := product q t y
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
  induction m with
  | zero => simp only [degreeSum,product,iterate,zero_C,zero_add,mul_zero,one_mul]
  | succ m ih =>
    change degreeSum _ (m+1)+b (m+1)*C N (m+1) (t*z)=y*(degreeSum _ m+b m*C N m z)+b (m+1)*iterate q t (m+1)*C N (m+1) z
    rw [ih,C_shift F N,mul_add,mul_add]
    have eq : b m*iterate q t m+b (m+1)=y*b m := by
      change b m*iterate q t m+(y-iterate q t m)*b m=y*b m
      rw [sub_mul,mul_comm (b m),add_comm,sub_plus]
    have eq' := congrArg (·*C N m z) eq
    change (_+_)*_=(_*_)*_ at eq'
    rw [add_mul] at eq'
    calc
      _ = y*degreeSum (fun i => b i*C N i z) m+
        ((b m*iterate q t m*C N m z+b (m+1)*C N m z)+b (m+1)*iterate q t (m+1)*C N (m+1) z) := by dsimp only [b,t];ac_rfl
      _ = _ := by rw [eq'];dsimp only [b,t];ac_rfl

private theorem fixed_add_sum {q : Nat} (F : Frobenius R q) (N : Nodes R q) (a x y : R)
    (fix : powK a q=a) (m : Nat) :
    degreeSum (fun i => product q N.t y i*C N i (a+x)) (m+1) =
      a+degreeSum (fun i => product q N.t y i*C N i x) (m+1) := by
  induction m with
  | zero => simp only [degreeSum,product,zero_C,one_mul,zero_add]
  | succ m ih =>
    change degreeSum _ (m+1)+product q N.t y (m+1)*C N (m+1) (a+x)=a+(degreeSum _ (m+1)+_)
    rw [ih,C_add F N,fixed_C F N m a fix,zero_add,add_assoc]

/-- Newton evaluation of any monic f from its Carlitz coefficients C_i(f(t)). -/
theorem monic_newton (A : Alphabet K) (one : (1:K)≠0) (dom : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (N : Nodes R A.elems.length) (B : ScalarMap K R) (y : R) (l : List K) :
    degreeSum (fun i => product A.elems.length N.t y i*C N i (monic N B l.length l)) (l.length+1)=
      powK y l.length+coeffPoly B y l := by
  let q := A.elems.length
  induction l with
  | nil => simp only [List.length_nil,degreeSum,monic,powK,coeffPoly,add_zero,zero_C,product,one_mul,zero_add]
  | cons a l ih =>
    let n := l.length
    let m := monic N B n l
    have mono : monic N B (n+1) (a::l)=B.cast a+N.t*m := by
      change N.t*powK N.t n+(B.cast a+N.t*coeffPoly B N.t l)=B.cast a+N.t*(powK N.t n+coeffPoly B N.t l)
      rw [mul_add]
      letI : Std.Associative (fun a b : R => a+b) := ⟨add_assoc⟩
      letI : Std.Commutative (fun a b : R => a+b) := ⟨add_comm⟩
      ac_rfl
    have fixeda : powK (B.cast a) q=B.cast a := by rw [←B.pow,fixed A F.size one dom]
    have top : C N (n+1) m=0 := by
      apply with_unit (N.unit n)
      rw [C_step F N,mul_zero,show C N n m=1 from monic_one A one dom F N B n rfl,pow_one_base,sub_eq_add_neg,add_neg]
    rw [List.length_cons,mono,fixed_add_sum F N _ _ _ fixeda,newton_shift F N,top,mul_zero,add_zero,ih]
    change B.cast a+y*(powK y n+coeffPoly B y l)=y*powK y n+(B.cast a+y*coeffPoly B y l)
    rw [mul_add]
    letI : Std.Associative (fun a b : R => a+b) := ⟨add_assoc⟩
    letI : Std.Commutative (fun a b : R => a+b) := ⟨add_comm⟩
    ac_rfl

private theorem sum_mul (a : Nat → R) (b : R) (m : Nat) :
    degreeSum a m*b=degreeSum (fun i => a i*b) m := by
  induction m with
  | zero => exact zero_mul _
  | succ m ih => rw [degreeSum,degreeSum,add_mul,ih]

private theorem trace_sum {α : Type w} (ls : List α) (a : Nat → α → R) (m : Nat) :
    trace ls (fun l => degreeSum (fun i => a i l) m)=degreeSum (fun i => trace ls (a i)) m := by
  induction m with
  | zero => exact trace_zero _
  | succ m ih => change trace ls (fun l => degreeSum (fun i => a i l) m+a m l)=_
                 rw [trace_add,ih];rfl

private theorem sum_zero (a : Nat → R) (m : Nat) (az : ∀ i, i<m → a i=0) : degreeSum a m=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [degreeSum,ih (fun i hi => az i (by omega)),az m (by omega),add_zero]

private theorem low_trace (A : Alphabet K) (one : (1:K)≠0) (dom : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (n i : Nat) (lo : i<n) :
    trace (monics A n) (fun l => C N i (monic N B n l)*reciprocal N n (monic N B n l))=0 := by
  let q := A.elems.length
  let m := monic N B n
  have eq (l : List K) (hl : l∈monics A n) :
      C N i (m l)*reciprocal N n (m l)=reciprocal N i (m l) := by
    have unit := (times_reciprocal F N n (m l)).trans (monic_one A one dom F N B n ((mem_monics ..).1 hl))
    rw [←times_reciprocal F N i,mul_comm (m l),mul_assoc,unit,mul_one]
  rw [trace_congr _ _ _ eq]
  unfold reciprocal
  rw [trace_sum (monics A n) (fun j l => coeff N i j*powK (m l) (q^j-1))]
  apply sum_zero
  intro j hj
  have small := Nat.pow_lt_pow_of_lt F.size (show j<n by omega)
  have pos : 0<q^j := Nat.pow_pos (by have := F.size;omega)
  have bd : q^j-1<q^n-1 := by change q^j<q^n at small;omega
  rw [trace_mul,positive_moment_zero A one dom FS N B n _ bd,mul_zero]

/-- The polynomial-valued degree sum with one evaluation parameter.
Each reciprocal in the sum is the explicit inverse previously constructed. -/
theorem pellarin_sum (A : Alphabet K) (one : (1:K)≠0) (dom : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (y : R) (n : Nat) :
    trace (monics A n) (fun l => (powK y n+coeffPoly B y l)*reciprocal N n (monic N B n l))=
      product A.elems.length N.t y n*invL N n := by
  let q := A.elems.length
  let m := monic N B n
  let v (l : List K) := reciprocal N n (m l)
  let b := product q N.t y
  have nn (l : List K) (hl : l∈monics A n) : powK y n+coeffPoly B y l=degreeSum (fun i => b i*C N i (m l)) (n+1) := by
    have h := monic_newton A one dom F N B y l
    rw [(mem_monics ..).1 hl] at h
    exact h.symm
  have z (l : List K) (hl : l∈monics A n) : (powK y n+coeffPoly B y l)*v l=
      degreeSum (fun i => b i*(C N i (m l)*v l)) (n+1) := by
    rw [nn l hl,sum_mul];simp only [mul_assoc]
  have single : trace (monics A n) v=invL N n := by
    have old := interpolation A one dom F FS N B n 0
    rw [interpolator,if_pos rfl] at old
    simp only [powK,mul_one] at old
    change 1=trace (monics A n) (fun l => ell N n*v l) at old
    rw [trace_mul] at old
    apply with_unit (unit_ell N n)
    exact old.symm.trans (unit_ell N n).symm
  rw [trace_congr _ _ _ z,trace_sum (monics A n) (fun i l => b i*(C N i (m l)*v l)),degreeSum]
  have earlier : degreeSum (fun i => trace (monics A n) (fun l => b i*(C N i (m l)*v l))) n=0 := by
    apply sum_zero
    intro i hi
    rw [trace_mul,low_trace A one dom F FS N B n i hi,mul_zero]
  rw [earlier,zero_add,trace_mul]
  have top (l : List K) (hl : l∈monics A n) : C N n (m l)*v l=v l := by
    rw [show C N n (m l)=1 from monic_one A one dom F N B n ((mem_monics ..).1 hl),one_mul]
  rw [trace_congr _ _ _ top,single]

def frobMap {q : Nat} (F : Frobenius R q) (k : Nat) : ScalarMap R R where
  cast z := iterate q z k
  zero := by rw [iterate_power,pow_zero_base (Nat.pow_pos (by have := F.size;omega : 0<q))]
  one := iterate_one q k
  mul a b := iter_mul q k a b
  add a b := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate,ih,F.add]

theorem monic_map {q : Nat} (F : Frobenius R q) (N : Nodes R q) (B : ScalarMap K R)
    (fixed : ∀ a : K, powK (B.cast a) q=B.cast a) (k n : Nat) (l : List K) :
    (frobMap F k).cast (monic N B n l)=monic (mapNodes (frobMap F k) N) B n l := by
  let V := frobMap F k
  have fixed' (a : K) (s : Nat) : iterate q (B.cast a) s=B.cast a := by
    induction s with
    | zero => rfl
    | succ s ih => rw [iterate,ih,fixed]
  have ce : coeffPoly (comp V B) (V.cast N.t) l=coeffPoly B (V.cast N.t) l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [coeffPoly,ih];rw [show (comp V B).cast a=B.cast a from fixed' a k]
  change V.cast (powK N.t n+coeffPoly B N.t l)=_
  rw [V.add,V.pow,map_coeffPoly,ce];rfl

/-- At weight q^k−1 the normalized degree sum has an explicit product.
The polynomial parameter of every monic is the same θ before and after
Frobenius specialization. -/
theorem special_sum (A : Alphabet K) (one : (1:K)≠0) (dom : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (n k : Nat) :
    trace (monics A n) (fun l => powK (reciprocal N n (monic N B n l)) (A.elems.length^k-1))=
      product A.elems.length (iterate A.elems.length N.t k) N.t n*iterate A.elems.length (invL N n) k := by
  let q := A.elems.length
  let V := frobMap F k
  let NN := mapNodes V N
  let m := monic N B n
  let m' := monic NN B n
  let v (l : List K) := reciprocal N n (m l)
  let v' (l : List K) := reciprocal NN n (m' l)
  let Q := q^k
  have qq : 0<Q := Nat.pow_pos (by have := F.size;omega : 0<q)
  have fixeda (a : K) : powK (B.cast a) q=B.cast a := by rw [←B.pow,fixed A F.size one dom]
  have term (l : List K) (hl : l∈monics A n) : m l*v' l=powK (v l) (Q-1) := by
    have len := (mem_monics ..).1 hl
    have unit : m l*v l=1 := (times_reciprocal F N n (m l)).trans (monic_one A one dom F N B n len)
    have unit' : m' l*v' l=1 := (times_reciprocal F NN n (m' l)).trans (monic_one A one dom F NN B n len)
    have mapm : V.cast (m l)=m' l := monic_map F N B fixeda k n l
    have muv : m' l*V.cast (v l)=1 := by rw [←mapm,←V.mul,unit,V.one]
    have eq : v' l=V.cast (v l) := with_unit unit' (unit'.trans muv.symm)
    rw [eq]
    change m l*iterate q (v l) k=_
    rw [iterate_power,show powK (v l) (q^k)=v l*powK (v l) (Q-1) from
      congrArg (powK (v l)) (by change Q=Q-1+1;omega),←mul_assoc,unit,one_mul]
  have pell := pellarin_sum A one dom F FS NN B N.t n
  change trace (monics A n) (fun l => m l*v' l)=product q NN.t N.t n*invL NN n at pell
  rw [trace_congr _ _ _ term,←map_invL V N n] at pell
  exact pell

/-- Alternative ℓ-ratio form of the numerator product in the formula for
S_n(q^(k+1)−1), with no division needed. -/
theorem product_ell {q : Nat} (N : Nodes R q) (k n : Nat) :
    ell N k*product q (iterate q N.t (k+1)) N.t n=ell N (k+n) := by
  induction n with
  | zero => exact mul_one _
  | succ n ih =>
    rw [product,iter_iter,show k+1+n=k+n+1 by omega]
    rw [show k+(n+1)=(k+n)+1 by omega,ell]
    have swap : N.t-iterate q N.t (k+n+1)= -bracket q N.t (k+n+1) := by
      apply neg_unique;rw [bracket,sub_chain,sub_eq_add_neg,add_neg]
    rw [swap,←ih]
    letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
    ac_rfl

end MZV.CarlitzPellarin
