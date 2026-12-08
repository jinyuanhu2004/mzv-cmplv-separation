import CarlitzMomentSeries
import CarlitzAnalytic

/-! Carlitz's normalized additive interpolation polynomial. -/
namespace MZV.CarlitzInterpolation
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace

variable {R : Type u} [CutoffRing R]

/-- The usual coefficient algebra in which [i]=θ^(q^i)−θ is invertible for i>0. -/
structure Nodes (R : Type u) [CutoffRing R] (q : Nat) where
  t : R
  inv : Nat → R
  unit : ∀ n, bracket q t (n+1)*inv n=1

def invL {q : Nat} (N : Nodes R q) : Nat → R
  | 0 => 1
  | n+1 => -(N.inv n)*invL N n

def invD {q : Nat} (N : Nodes R q) : Nat → R
  | 0 => 1
  | n+1 => N.inv n*powK (invD N n) q

def ell {q : Nat} (N : Nodes R q) : Nat → R
  | 0 => 1
  | n+1 => -(bracket q N.t (n+1))*ell N n

private theorem neg_times_neg (a b : R) : (-a)*(-b)=a*b := by rw [neg_mul,mul_neg,negneg]

theorem unit_ell {q : Nat} (N : Nodes R q) (n : Nat) : ell N n*invL N n=1 := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction n with
  | zero => exact mul_one _
  | succ n ih =>
    change (_*_)*(_*_)=_
    calc
      _ = ((-bracket q N.t (n+1))*(-N.inv n))*(ell N n*invL N n) := by ac_rfl
      _ = _ := by rw [neg_times_neg,N.unit,ih,mul_one]

theorem unit_D {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) : D q N.t n*invD N n=1 := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction n with
  | zero => exact mul_one _
  | succ n ih =>
    rw [(shift_and_norm F N.t n).2,invD]
    calc
      _ = (bracket q N.t (n+1)*N.inv n)*(powK (D q N.t n) q*powK (invD N n) q) := by ac_rfl
      _ = _ := by rw [N.unit,←pow_mul,ih,pow_one_base,mul_one]

theorem iter_mul (q k : Nat) (a b : R) : iterate q (a*b) k=iterate q a k*iterate q b k := by
  simp only [iterate_power,pow_mul]

theorem iter_neg {q : Nat} (F : Frobenius R q) (k : Nat) (a : R) : iterate q (-a) k= -iterate q a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,iterate,ih,pow_neg F]

theorem iter_sub {q : Nat} (F : Frobenius R q) (k : Nat) (a b : R) :
    iterate q (a-b) k=iterate q a k-iterate q b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate,iterate,iterate,ih,pow_sub F]

theorem iter_iter (q a b : Nat) (t : R) : iterate q (iterate q t a) b=iterate q t (a+b) := by
  simp only [iterate_power,pow_iters,Nat.pow_add]

theorem bracket_sum {q : Nat} (F : Frobenius R q) (t : R) (a b : Nat) :
    iterate q (bracket q t a) b + bracket q t b=bracket q t (a+b) := by
  rw [bracket,iter_sub F,iter_iter,bracket,bracket,sub_chain]

/-- Coefficient of z^(q^i) in C_n. -/
def coeff {q : Nat} (N : Nodes R q) (n i : Nat) :=
  if i≤n then invD N i*iterate q (invL N (n-i)) i else 0

private theorem first {q : Nat} (N : Nodes R q) (n : Nat) : coeff N n 0=invL N n := by
  simp only [coeff,Nat.zero_le,if_true,Nat.sub_zero,invD,iterate,one_mul]

private theorem shift {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n i : Nat) :
    powK (coeff N n i) q=bracket q N.t (i+1)*coeff N (n+1) (i+1) := by
  by_cases e : i≤n
  · simp only [coeff,if_pos e,if_pos (Nat.succ_le_succ e),Nat.succ_sub_succ,invD,iterate,pow_mul]
    rw [←mul_assoc,←mul_assoc,N.unit,one_mul]
  · simp only [coeff,if_neg e,if_neg (fun h => e (Nat.le_of_succ_le_succ h)),mul_zero]
    exact pow_zero_base (by have := F.size;omega)

private theorem next {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n i : Nat) (bound : i≤n) :
    -(coeff N n i)=iterate q (bracket q N.t (n+1-i)) i*coeff N (n+1) i := by
  have ee : n+1-i=(n-i)+1 := by omega
  simp only [coeff,if_pos bound,if_pos (Nat.le_step bound),ee,invL,iter_mul,iter_neg F]
  simp only [neg_mul,mul_neg]
  apply congrArg Neg.neg
  have unit : iterate q (bracket q N.t (n-i+1)) i*iterate q (N.inv (n-i)) i=1 := by
    rw [←iter_mul,N.unit,iterate_one]
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  symm
  calc
    _ = (iterate q (bracket q N.t (n-i+1)) i*iterate q (N.inv (n-i)) i)*
      (invD N i*iterate q (invL N (n-i)) i) := by ac_rfl
    _ = _ := by rw [unit,one_mul]

def raised (q : Nat) (a : Nat → R) : Nat → R
  | 0 => 0
  | i+1 => powK (a i) q

theorem coeff_step {q : Nat} (F : Frobenius R q) (N : Nodes R q) {n i : Nat} (bd : i≤n+1) :
    bracket q N.t (n+1)*coeff N (n+1) i=raised q (coeff N n) i-coeff N n i := by
  cases i with
  | zero =>
    rw [first,first,raised,invL,←mul_assoc,mul_neg,N.unit,neg_mul,one_mul,sub_eq_add_neg,zero_add]
  | succ i =>
    rw [raised,shift F N n i,sub_eq_add_neg]
    by_cases le : i+1≤n
    · rw [next F N n (i+1) le,←add_mul,add_comm (bracket q N.t _),bracket_sum F,
          show n+1-(i+1)+(i+1)=n+1 by omega]
    · have ei : n=i := by omega
      subst n
      rw [show coeff N i (i+1)=0 from if_neg (by omega),neg_zero,add_zero]

/-- Evaluation of a q-linearized polynomial with r available terms. -/
def linear (q : Nat) (a : Nat → R) (z : R) (r : Nat) :=
  degreeSum (fun i => a i*iterate q z i) r

def C {q : Nat} (N : Nodes R q) (n : Nat) (z : R) := linear q (coeff N n) z (n+1)

theorem linear_mul (q : Nat) (b : R) (a : Nat → R) (z : R) (r : Nat) :
    b*linear q a z r=linear q (fun i => b*a i) z r := by
  induction r with
  | zero => exact mul_zero _
  | succ r ih => change b*(linear q a z r+_)=linear q _ z r+_
                 rw [mul_add,ih,←mul_assoc]

theorem linear_congr (q : Nat) (a b : Nat → R) (z : R) (r : Nat)
    (eq : ∀ i, i<r → a i=b i) : linear q a z r=linear q b z r := by
  induction r with
  | zero => rfl
  | succ r ih => change linear q a z r+a r*_=linear q b z r+b r*_
                 rw [ih (fun i h => eq i (by omega)),eq r (by omega)]

theorem linear_sub (q : Nat) (a b : Nat → R) (z : R) (r : Nat) :
    linear q (fun i => a i-b i) z r=linear q a z r-linear q b z r := by
  induction r with
  | zero => change (0:R)=0-0;rw [sub_eq_add_neg,neg_zero,add_zero]
  | succ r ih =>
    change linear q _ z r+(a r-b r)*_=(_+_)-(_+_)
    rw [ih,sub_mul]
    have neg (x y : R) : -(x+y)= -x + -y := by
      symm;apply neg_unique
      letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
      letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
      calc
        _ = (-x+x)+(-y+y) := by ac_rfl
        _ = _ := by rw [left_neg,left_neg,add_zero]
    simp only [sub_eq_add_neg,neg,linear]
    letI : Std.Associative (fun x y : R => x+y) := ⟨add_assoc⟩
    letI : Std.Commutative (fun x y : R => x+y) := ⟨add_comm⟩
    ac_rfl

theorem linear_raised {q : Nat} (F : Frobenius R q) (a : Nat → R) (z : R) (r : Nat) :
    linear q (raised q a) z (r+1)=powK (linear q a z r) q := by
  induction r with
  | zero =>
    change 0+0*z=powK 0 q
    rw [zero_mul,zero_add,pow_zero_base (by have := F.size;omega)]
  | succ r ih =>
    change linear q (raised q a) z (r+1) + powK (a r) q*powK (iterate q z r) q=
      powK (linear q a z r+a r*iterate q z r) q
    rw [ih,F.add,pow_mul]

theorem C_step {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) (z : R) :
    bracket q N.t (n+1)*C N (n+1) z=powK (C N n z) q-C N n z := by
  unfold C
  rw [linear_mul,linear_congr q _ (fun i => raised q (coeff N n) i-coeff N n i) z (n+1+1)
    (fun i h => coeff_step F N (by omega)),linear_sub,linear_raised F]
  change _-(_+coeff N n (n+1)*_) = _
  rw [show coeff N n (n+1)=0 from if_neg (by omega),zero_mul,add_zero]
  rfl

/-- Carlitz's explicit coefficients recover the subspace polynomial of
the finite-dimensional vector space of polynomials of degree < n. -/
theorem normalize {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) (z : R) :
    D q N.t n*C N n z=P q N.t n z 1 := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction n with
  | zero => change 1*(0+coeff N 0 0*z)=z;rw [first,invL,one_mul,zero_add,one_mul]
  | succ n ih =>
    rw [(shift_and_norm F N.t n).2,show bracket q N.t (n+1)*powK (D q N.t n) q*C N (n+1) z =
        (bracket q N.t (n+1)*C N (n+1) z)*powK (D q N.t n) q by ac_rfl, C_step F]
    change _=powK (P q N.t n z 1) q-powK (iterate q (1:R) n*D q N.t n) (q-1)*P q N.t n z 1
    rw [iterate_one,one_mul,←ih,pow_mul,mul_comm (powK (C N n z) q-_) _,mul_sub]
    apply congrArg (fun a : R => powK (D q N.t n) q*powK (C N n z) q-a)
    have powe : powK (D q N.t n) q=D q N.t n*powK (D q N.t n) (q-1) := by
      have e : q=q-1+1 := by have := F.size;omega
      exact congrArg (powK (D q N.t n)) e
    rw [powe]
    ac_rfl

/-- Product of the factors θ^(q^i)−y^(q^j), 1≤j≤i. Frobenius moves
all old factors one place when i increases. -/
def numerator (q : Nat) (t y : R) : Nat → R
  | 0 => 1
  | i+1 => (iterate q t (i+1)-powK y q)*powK (numerator q t y i) q

def g {q : Nat} (N : Nodes R q) (y : R) (i : Nat) := invD N i*numerator q N.t y i

private theorem ell_ratio {q : Nat} (N : Nodes R q) (n : Nat) :
    (-bracket q N.t (n+1))*invL N (n+1)=invL N n := by
  rw [invL,←mul_assoc,neg_times_neg,N.unit,one_mul]

private theorem opposite (a b : R) : a-b= -(b-a) := by
  apply neg_unique
  rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem at_node_low {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n i : Nat) (le : i≤n) :
    numerator q N.t (iterate q N.t n) i=iterate q (ell N n*invL N (n-i)) i := by
  induction i with
  | zero => simpa only [numerator,Nat.sub_zero,iterate] using (unit_ell N n).symm
  | succ i ih =>
    let m := n-(i+1)
    have em : m+1=n-i := by dsimp [m];omega
    have en : (m+1)+(i+1)=n+1 := by dsimp [m];omega
    have fac : iterate q N.t (i+1)-powK (iterate q N.t n) q=iterate q (-bracket q N.t (m+1)) (i+1) := by
      rw [iter_neg F,bracket,iter_sub F,iter_iter,en];exact opposite .. 
    rw [numerator,fac,ih (by omega),←iterate,←iter_mul]
    apply congrArg (iterate q · (i+1))
    letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
    calc
      _ = ell N n*((-bracket q N.t (m+1))*invL N (m+1)) := by rw [em];ac_rfl
      _ = _ := by rw [ell_ratio]

private theorem at_node_high {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n i : Nat) (lt : n<i) :
    numerator q N.t (iterate q N.t n) i=0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [numerator]
    by_cases e : n=i
    · subst i
      rw [iterate,sub_eq_add_neg,add_neg,zero_mul]
    · rw [ih (by omega),pow_zero_base (by have := F.size;omega),mul_zero]

/-- Evaluation at every Carlitz node. In particular g_i(y_n)=0 for i>n. -/
theorem g_node {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n i : Nat) :
    g N (iterate q N.t n) i=coeff N n i*iterate q (ell N n) i := by
  unfold g
  by_cases e : i≤n
  · rw [at_node_low F N n i e,iter_mul,coeff,if_pos e,mul_comm (iterate q (ell N n) i),mul_assoc]
  · rw [at_node_high F N n i (by omega),coeff,if_neg e,mul_zero,zero_mul]

theorem E_at_node {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) (z : R) :
    linear q (g N (iterate q N.t n)) z (n+1)=C N n (ell N n*z) := by
  have lin (r : Nat) : linear q (g N (iterate q N.t n)) z r=linear q (coeff N n) (ell N n*z) r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      change linear q _ z r+g N (iterate q N.t n) r*iterate q z r =
        linear q _ (ell N n*z) r+coeff N n r*iterate q (ell N n*z) r
      rw [ih,g_node F,iter_mul,mul_assoc]
  exact lin _

variable {K : Type v} [CutoffRing K]

private theorem fixed_prod {q : Nat} (F : Frobenius R q) (a b : R) (fixed : powK a q=a) :
    powK (a*b) q-powK b (q-1)*(a*b)=0 := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  have e : q=q-1+1 := by have := F.size;omega
  rw [pow_mul,fixed,show powK b q=b*powK b (q-1) from congrArg (powK b) e,
    show a*(b*powK b (q-1))=powK b (q-1)*(a*b) by ac_rfl,sub_eq_add_neg,add_neg]

theorem low_root (A : Alphabet K) (one : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (B : ScalarMap K R) (t : R) (l : List K) :
    P A.elems.length t l.length (coeffPoly B t l) 1=0 := by
  have aux (n : Nat) (l : List K) (len : l.length=n) : P A.elems.length t n (coeffPoly B t l) 1=0 := by
    induction n generalizing l with
    | zero => have e := List.eq_nil_of_length_eq_zero len;subst l;rfl
    | succ n ih =>
      cases h : l.reverse with
      | nil => have e : l=[] := by simpa using congrArg List.reverse h
               subst l;simp at len
      | cons b bs =>
        have e : l=bs.reverse++[b] := by simpa using congrArg List.reverse h
        rw [e] at len ⊢
        have ll : bs.reverse.length=n := by simpa using len
        have bq : powK (B.cast b) A.elems.length=B.cast b := by rw [←B.pow,fixed A F.size one hd]
        have hz := ih bs.reverse ll
        change powK (P _ t n _ 1) _-powK (iterate _ (1:R) n*D _ t n) (_-1)*P _ t n _ 1=0
        rw [coeffPoly_snoc,ll,P_add F,mul_comm (powK t n),P_scalar _ _ _ _ _ bq,hz,zero_add,iterate_one,one_mul]
        exact fixed_prod F _ _ bq
  exact aux _ _ rfl

def monic {q : Nat} (N : Nodes R q) (B : ScalarMap K R) (n : Nat) (l : List K) :=
  powK N.t n+coeffPoly B N.t l

theorem monic_one (A : Alphabet K) (one : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (N : Nodes R A.elems.length) (B : ScalarMap K R)
    (n : Nat) {l : List K} (len : l.length=n) : C N n (monic N B n l)=1 := by
  let q := A.elems.length
  have h := normalize F N n (monic N B n l)
  rw [monic,P_add F,←len,low_root A one hd F,add_zero,len] at h
  change D q N.t n*C N n (monic N B n l)=D q N.t n at h
  have h' := congrArg (invD N n*·) h
  simpa only [←mul_assoc,mul_comm (invD N n) (D q N.t n),show D q N.t n*invD N n=1 from unit_D F N n,one_mul] using h'

/-- An explicit reciprocal of a monic at the parameter θ. -/
def reciprocal {q : Nat} (N : Nodes R q) (n : Nat) (x : R) :=
  degreeSum (fun i => coeff N n i*powK x (q^i-1)) (n+1)

theorem times_reciprocal {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) (x : R) :
    x*reciprocal N n x=C N n x := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  have aux (r : Nat) : x*degreeSum (fun i => coeff N n i*powK x (q^i-1)) r=linear q (coeff N n) x r := by
    induction r with
    | zero => exact mul_zero _
    | succ r ih =>
      have e : q^r=q^r-1+1 := by have := Nat.pow_pos (by have := F.size;omega : 0<q) (n:=r);omega
      change x*(_+(coeff N n r*powK x (q^r-1)))=linear _ _ _ r+coeff N n r*iterate q x r
      rw [mul_add,ih,iterate_power,show powK x (q^r)=x*powK x (q^r-1) from congrArg (powK x) e]
      ac_rfl
  exact aux _

theorem deriv_eq {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) :
    deriv q N.t 1 n=D q N.t n*invL N n := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih =>
    rw [deriv,iterate_one,one_mul,ih,(shift_and_norm F N.t n).2,invL]
    have powe : powK (D q N.t n) q=D q N.t n*powK (D q N.t n) (q-1) := by
      have e : q=q-1+1 := by have := F.size;omega
      exact congrArg (powK (D q N.t n)) e
    rw [powe,neg_mul,neg_mul,mul_neg]
    apply congrArg Neg.neg
    symm
    calc
      _ = (bracket q N.t (n+1)*N.inv n)*(powK (D q N.t n) (q-1)*(D q N.t n*invL N n)) := by
        ac_rfl
      _ = _ := by rw [N.unit,one_mul]

variable {T : Type w} [CutoffRing T]

def mapNodes {q : Nat} (V : ScalarMap R T) (N : Nodes R q) : Nodes T q where
  t := V.cast N.t
  inv i := V.cast (N.inv i)
  unit n := by
    have e := congrArg V.cast (N.unit n)
    simpa only [bracket,V.mul,map_sub,map_iter,V.one] using e

theorem map_invL {q : Nat} (V : ScalarMap R T) (N : Nodes R q) (n : Nat) :
    V.cast (invL N n)=invL (mapNodes V N) n := by
  induction n with
  | zero => exact V.one
  | succ n ih => simp only [invL,V.mul,V.neg,ih,mapNodes]

theorem map_invD {q : Nat} (V : ScalarMap R T) (N : Nodes R q) (n : Nat) :
    V.cast (invD N n)=invD (mapNodes V N) n := by
  induction n with
  | zero => exact V.one
  | succ n ih => simp only [invD,V.mul,V.pow,ih,mapNodes]

theorem map_ell {q : Nat} (V : ScalarMap R T) (N : Nodes R q) (n : Nat) :
    V.cast (ell N n)=ell (mapNodes V N) n := by
  induction n with
  | zero => exact V.one
  | succ n ih => simp only [ell,bracket,V.mul,V.neg,map_sub,map_iter,ih,mapNodes]

abbrev Lift (r : R) : Series R := constants.cast r

/-- The normalized reciprocal-power moments of the genuine degree-n monics.
Its coefficient at u−1 is the sum of (ℓ_n/f)^u. -/
def moments {q : Nat} (A : Alphabet K) (B : ScalarMap K R) (N : Nodes R q) (n : Nat) : Series R :=
  trace (monics A n) (fun l => reciprocalMoments (ell N n*reciprocal N n (monic N B n l)))

private theorem coeff_trace {α : Type s} (ls : List α) (g : α → Series R) (i : Nat) :
    (trace ls g).coeff i=trace ls (fun a => (g a).coeff i) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change (g a).coeff i+(trace ls g).coeff i=(g a).coeff i+trace ls _
    rw [ih]

theorem moment_coeff {q : Nat} (A : Alphabet K) (B : ScalarMap K R) (N : Nodes R q) (n i : Nat) :
    (moments A B N n).coeff i=
      trace (monics A n) (fun l => powK (ell N n*reciprocal N n (monic N B n l)) (i+1)) :=
  coeff_trace .. 

/-- The exact reciprocal identity at y_n. The left factor is 1−Σ_i g_i(y_n)Z^(q^i). -/
theorem generating_at_node (A : Alphabet K) (one : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (n : Nat) :
    (1-linear A.elems.length (g (mapNodes constants N) (Lift (iterate A.elems.length N.t n)))
      (X 1) (n+1))*moments A B N n=1 := by
  let q := A.elems.length
  let L := ell N n
  let Z : Series R := X 1
  let V := (constants : ScalarMap R (Series R))
  let NN := mapNodes V N
  let M := moments A B N n
  let v (l : List K) := reciprocal N n (monic N B n l)
  let f (l : List K) := Lift (invL N n)*reciprocalMoments (L*v l)
  let b := Lift (powK N.t n)-Lift L*Z
  let t := Lift N.t
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  have lu : Lift L*Lift (invL N n)=1 := by dsimp only [Lift,L];rw [←constants.mul,unit_ell,constants.one]
  have inv (l : List K) (hl : l∈monics A n) : (b+1*coeffPoly (comp V B) t l)*f l=1 := by
    let m := monic N B n l
    have unit : m*v l=1 := (times_reciprocal F N n m).trans (monic_one A one hd F N B n ((mem_monics ..).1 hl))
    have u : (m*invL N n)*(L*v l)=1 := by
      letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
      letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
      calc
        _ = (m*v l)*(L*invL N n) := by ac_rfl
        _ = _ := by rw [unit,unit_ell,mul_one]
    have eq : (b+1*coeffPoly (comp V B) t l)*Lift (invL N n) = Lift (m*invL N n)-Z := by
      change (Lift (powK N.t n)-Lift L*Z+1*coeffPoly (comp V B) (V.cast N.t) l)*_=_
      rw [one_mul,←map_coeffPoly,show Lift (powK N.t n)-Lift L*Z + V.cast (coeffPoly B N.t l) =
        Lift m-Lift L*Z by
          change _=V.cast (powK N.t n+coeffPoly B N.t l)-Lift L*Z
          rw [V.add,sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-_),←add_assoc],
        sub_mul,show Lift L*Z*Lift (invL N n)=(Lift L*Lift (invL N n))*Z by ac_rfl,lu,one_mul]
      exact congrArg (·-Z) (V.mul m (invL N n)).symm
    dsimp only [f]
    rw [←mul_assoc,eq]
    exact affine_reciprocal _ _ u
  have pf := partial_fractions A one hd FS (comp V B) t n b 1 f inv
  have pe : P q t n b 1 = Lift (D q N.t n)*(1-C NN n (Lift L*Z)) := by
    dsimp only [b]
    rw [P_sub FS]
    have ee : P q t n (Lift (powK N.t n)) 1=Lift (D q N.t n) := by
      change P q (V.cast N.t) n (V.cast (powK N.t n)) 1=V.cast (D q N.t n)
      rw [V.pow,map_D];rfl
    rw [ee]
    change _-P q NN.t n (Lift L*Z) 1=_
    rw [←normalize FS NN,show D q NN.t n=Lift (D q N.t n) from (map_D V q n N.t).symm,mul_sub,mul_one]
  have sum : trace (monics A n) f=Lift (invL N n)*M := trace_mul _ _ _
  have der : deriv q t 1 n=Lift (D q N.t n)*Lift (invL N n) := by
    change deriv q (V.cast N.t) 1 n=V.cast (D q N.t n)*V.cast (invL N n)
    rw [←V.one,←map_deriv,deriv_eq F N,V.mul]
  change P q t n b 1*trace (monics A n) f=deriv q t 1 n at pf
  rw [pe,sum,der] at pf
  have du : Lift (invD N n)*Lift (D q N.t n)=1 := by
    dsimp only [Lift];rw [←constants.mul,mul_comm,unit_D F N,constants.one]
  let E := C NN n (Lift L*Z)
  have result : (1-E)*M=1 := by
    calc
      _ = (Lift L*Lift (invD N n))*((Lift (D q N.t n)*(1-E))*(Lift (invL N n)*M)) := by
        calc
          _ = (Lift L*Lift (invL N n))*(Lift (invD N n)*Lift (D q N.t n))*((1-E)*M) := by rw [lu,du,mul_one,one_mul]
          _ = _ := by ac_rfl
      _ = _ := by
        rw [pf,show Lift L*Lift (invD N n)*(Lift (D q N.t n)*Lift (invL N n)) =
          (Lift L*Lift (invL N n))*(Lift (invD N n)*Lift (D q N.t n)) by ac_rfl,lu,du,mul_one]
  change (1-linear q (g NN (V.cast (iterate q N.t n))) Z (n+1))*M=1
  rw [map_iter]
  change (1-linear q (g NN (iterate q NN.t n)) Z (n+1))*M=1
  rw [E_at_node FS NN n Z]
  change (1-C NN n (ell (mapNodes V N) n*Z))*M=1
  rw [←map_ell V N]
  exact result

theorem map_g {q : Nat} (V : ScalarMap R T) (N : Nodes R q) (y : R) (i : Nat) :
    V.cast (g N y i)=g (mapNodes V N) (V.cast y) i := by
  have num (j : Nat) : V.cast (numerator q N.t y j)=numerator q (V.cast N.t) (V.cast y) j := by
    induction j with
    | zero => exact V.one
    | succ j ih => simp only [numerator,V.mul,V.pow,ih,map_sub,map_iter]
  simp only [g,V.mul,map_invD,num,mapNodes]

/-- P_{k+1}(y), defined without reference to any degree n or to its node.
The recurrence extracts the reciprocal of 1−Σ_i g_i(y)Z^(q^i). -/
def interpolator {q : Nat} (N : Nodes R q) (y : R) (k : Nat) : R :=
  if k=0 then 1 else degreeSum (fun i => if _e : 0<q^i ∧ q^i≤k then
    g N y i*interpolator N y (k-q^i) else 0) (k+1)
termination_by k
decreasing_by omega

private theorem moments_conv {q : Nat} (N : Nodes R q) (y : R) (k r : Nat) (M : Series R) :
    (linear q (g (mapNodes constants N) (Lift y)) (X 1) r*M).coeff k=
      degreeSum (fun i => if q^i≤k then g N y i*M.coeff (k-q^i) else 0) r := by
  induction r with
  | zero => change ((0:Series R)*M).coeff k=0;rw [zero_mul];rfl
  | succ r ih =>
    change ((linear q _ (X 1) r + g (mapNodes constants N) (Lift y) r*iterate q (X 1) r)*M).coeff k=
      _+(if q^r≤k then g N y r*M.coeff (k-q^r) else 0)
    rw [add_mul,←map_g constants N y r,iterate_power,Xpow,Nat.one_mul]
    have mono : constants.cast (g N y r)*X (q^r)=monomial (q^r) (g N y r) := by
      apply Series.ext;funext n
      change (monomial 0 (g N y r)*monomial (q^r) 1).coeff n=_
      rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
      change g N y r*(if n=q^r then 1 else 0)=(if n=q^r then g N y r else 0)
      split <;> first | exact mul_one _ | exact mul_zero _
    rw [mono]
    change _+(monomial (q^r) (g N y r)*M).coeff k=_
    rw [monomial_mul_coeff,ih]

private theorem sum_pad (a : Nat → R) (r h : Nat) (rh : r≤h) (az : ∀ i, r≤i → a i=0) :
    degreeSum a h=degreeSum a r := by
  induction h with
  | zero =>
    have e : r=0 := by omega
    rw [e]
  | succ h ih =>
    by_cases e : r=h+1
    · rw [e]
    · rw [degreeSum,az h (by omega),add_zero,ih (by omega)]

private theorem sum_congr (a b : Nat → R) (r : Nat) (eq : ∀ i, i<r → a i=b i) :
    degreeSum a r=degreeSum b r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [degreeSum,degreeSum,ih (fun i hi => eq i (by omega)),eq r (by omega)]

/-- At every node the same P_{k+1} gives the normalized sum of the
(k+1)-st reciprocal powers of all monics of degree n. -/
theorem interpolation (A : Alphabet K) (one : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (n k : Nat) :
    interpolator N (iterate A.elems.length N.t n) k=
      trace (monics A n) (fun l => powK (ell N n*reciprocal N n (monic N B n l)) (k+1)) := by
  let q := A.elems.length
  let y := iterate q N.t n
  let M := moments A B N n
  let E := linear q (g (mapNodes constants N) (Lift y)) (X 1) (n+1)
  have hq : 1<q := F.size
  have gen := generating_at_node A one hd F FS N B n
  change (1-E)*M=1 at gen
  rw [sub_mul,one_mul] at gen
  have eq : M=1+E*M := by rw [←gen,sub_plus]
  rw [←moment_coeff]
  change interpolator N y k=M.coeff k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let a (i : Nat) := if q^i≤k then g N y i*M.coeff (k-q^i) else 0
    have rec : M.coeff k=(1:Series R).coeff k+degreeSum a (n+1) := by
      have h := congrArg (fun W : Series R => W.coeff k) eq
      change M.coeff k=(1:Series R).coeff k+(E*M).coeff k at h
      exact h.trans (congrArg ((1:Series R).coeff k+·) (moments_conv N y k (n+1) M))
    have afterN (i : Nat) (he : n+1≤i) : a i=0 := by
      dsimp only [a,y];rw [g_node F N n i,show coeff N n i=0 from if_neg (by omega),zero_mul,zero_mul]
      split <;> rfl
    have afterK (i : Nat) (he : k+1≤i) : a i=0 := by
      have := Nat.lt_pow_self (n:=i) hq
      exact if_neg (by omega)
    have full : degreeSum a (n+1)=degreeSum a (k+1) := by
      by_cases e : k≤n
      · exact sum_pad a _ _ (by omega) afterK
      · exact (sum_pad a _ _ (by omega) afterN).symm
    rw [rec,full,interpolator]
    by_cases z : k=0
    · subst k
      simp only [if_pos rfl]
      change (1:R)=1+(0+a 0)
      have az : a 0=0 := if_neg (by simp)
      rw [az,add_zero,add_zero]
    · rw [if_neg z]
      have oe : (1:Series R).coeff k=0 := if_neg z
      rw [oe,zero_add]
      apply sum_congr
      intro i _
      by_cases b : q^i≤k
      · have p : 0<q^i := Nat.pow_pos (by omega)
        dsimp only [a]
        have dec : k-q^i<k := by omega
        rw [dif_pos ⟨p,b⟩,if_pos b,ih _ dec]
      · dsimp only [a]
        rw [dif_neg (fun h => b h.2),if_neg b]

theorem map_interpolator {q : Nat} (V : ScalarMap R T) (N : Nodes R q) (y : R) (k : Nat) :
    V.cast (interpolator N y k)=interpolator (mapNodes V N) (V.cast y) k := by
  have sm (a : Nat → R) (r : Nat) : V.cast (degreeSum a r)=degreeSum (fun i => V.cast (a i)) r := by
    induction r with
    | zero => exact V.zero
    | succ r ih => rw [degreeSum,degreeSum,V.add,ih]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [interpolator.eq_1 N y k,interpolator.eq_1 (mapNodes V N) (V.cast y) k]
    by_cases z : k=0
    · rw [if_pos z,if_pos z,V.one]
    · rw [if_neg z,if_neg z,sm]
      apply sum_congr
      intro i _
      by_cases e : 0<q^i ∧ q^i≤k
      · rw [dif_pos e,dif_pos e,V.mul,map_g,ih _ (by omega)]
      · rw [dif_neg e,dif_neg e,V.zero]

theorem at_theta (A : Alphabet K) (one : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (k : Nat) : interpolator N N.t k=1 := by
  have e := interpolation A one hd F FS N B 0 k
  change interpolator N N.t k=powK (1*reciprocal N 0 (1+0)) (k+1)+0 at e
  rw [add_zero,one_mul,add_zero] at e
  have tr := (times_reciprocal F N 0 1).trans (show C N 0 1=1 by
    change (0+coeff N 0 0*1)=1;rw [first,invL,mul_one,zero_add])
  rw [one_mul] at tr
  rw [tr,pow_one_base] at e
  exact e

open MZV.Carlitz.Analytic (Bounded bounded_X bounded_mul bounded_pow bounded_add)

private theorem constant_bounded (v : R) (d : Nat) : Bounded (Lift v) d := by
  intro n hn
  exact if_neg (by omega)

private theorem larger {P : Series R} {a b : Nat} (h : Bounded P a) (ab : a≤b) : Bounded P b :=
  fun n hn => h n (by omega)

private theorem bounded_sub {P Q : Series R} {a : Nat} (h : Bounded P a) (k : Bounded Q a) :
    Bounded (P-Q) a := by
  intro n hn
  change P.coeff n-Q.coeff n=0
  rw [h n hn,k n hn,sub_eq_add_neg,neg_zero,add_zero]

private theorem degree_recur (q n : Nat) : ellDegree q (n+1)=q+q*ellDegree q n := by
  induction n with
  | zero => simp [ellDegree]
  | succ n ih =>
    change q^(n+1+1)+ellDegree q (n+1)=q+q*(q^(n+1)+ellDegree q n)
    rw [ih,Nat.mul_add,Nat.pow_succ'];omega

theorem ell_cost {q : Nat} (hq : 1<q) (i : Nat) :
    (q-1)*ellDegree q i+q=q*q^i := by
  induction i with
  | zero => simp [ellDegree]
  | succ i ih =>
    rw [degree_recur,Nat.mul_add,Nat.mul_left_comm (q-1) q,Nat.pow_succ]
    rw [show q^i*q=q*q^i by ac_rfl,←ih,Nat.mul_add]
    have e : (q-1)*q+q=q*q := by rw [←Nat.succ_mul];congr 1;omega
    omega

/-- Ordinary degree of g_i(y) is at most q+⋯+q^i. -/
theorem g_bounded {q : Nat} (N : Nodes R q) (i : Nat) :
    Bounded (g (mapNodes constants N) (X 1) i) (ellDegree q i) := by
  have num (j : Nat) : Bounded (numerator q (Lift N.t) (X 1) j) (ellDegree q j) := by
    induction j with
    | zero => exact bounded_X 0
    | succ j ih =>
      let x : Series R := X 1
      have c : Bounded (iterate q (Lift N.t) (j+1)) q := by
        rw [←map_iter constants];exact constant_bounded _ _
      have xb : Bounded (powK x q) q := by dsimp only [x];rw [Xpow,Nat.one_mul];exact bounded_X _
      have pb := bounded_pow ih q
      rw [CarlitzSubspace.series_pow] at pb
      rw [numerator,degree_recur]
      exact bounded_mul (bounded_sub c xb) pb
  have cg : Bounded (invD (mapNodes constants N) i) 0 := by rw [←map_invD];exact constant_bounded _ _
  simpa only [Nat.zero_add] using bounded_mul cg (num i)

private theorem sum_bounded (a : Nat → Series R) (m r : Nat) (h : ∀ i, i<r → Bounded (a i) m) :
    Bounded (degreeSum a r) m := by
  induction r with
  | zero => intro n _;rfl
  | succ r ih => exact bounded_add (ih (fun i e => h i (by omega))) (h r (by omega))

/-- Ordinary y-degree bound deg P_u≤q(u−1)/(q−1). The realization
uses the coefficientwise polynomial in the independent variable y. -/
theorem interpolator_bounded {q : Nat} (hq : 1<q) (N : Nodes R q) (k : Nat) :
    Bounded (interpolator (mapNodes constants N) (X 1) k) (q*k/(q-1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [interpolator]
    by_cases z : k=0
    · rw [if_pos z]
      have b := constant_bounded (1:R) (q*k/(q-1))
      change Bounded (constants.cast (1:R)) _ at b
      rwa [constants.one] at b
    · rw [if_neg z]
      apply sum_bounded
      intro i _
      by_cases e : 0<q^i ∧ q^i≤k
      · rw [dif_pos e]
        apply larger (bounded_mul (g_bounded N i) (ih (k-q^i) (by omega)))
        apply (Nat.le_div_iff_mul_le (by omega : 0<q-1)).mpr
        rw [Nat.add_mul,Nat.mul_comm (ellDegree q i),Nat.mul_comm (_/(q-1))]
        have bound := Nat.mul_div_le (q*(k-q^i)) (q-1)
        have split : q*(k-q^i)+q*q^i=q*k := by rw [←Nat.mul_add];congr 1;omega
        have costs := ell_cost hq i
        omega
      · rw [dif_neg e]
        intro n _;rfl

end MZV.CarlitzInterpolation



