import CarlitzResidues
import CarlitzInterpolationAmbient

namespace MZV.CarlitzCutoffInterpolation
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation CarlitzResidues
variable {R : Type u} [CutoffRing R]

def tail {q : Nat} (N : Nodes R q) (y : R) (r : Nat) : Series R :=
  degreeSum (fun i => monomial (q^(i+1)-1) (g N y (i+1))) r

def cutoffCoeff {q : Nat} (N : Nodes R q) (y : R) (k : Nat) : R :=
  if k=0 then 1 else -degreeSum (fun i => if _e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k then
    g N y (i+1)*cutoffCoeff N y (k-(q^(i+1)-1)) else 0) (k+1)
termination_by k
decreasing_by omega

def G {q : Nat} (N : Nodes R q) (y : R) : Series R := ⟨cutoffCoeff N y⟩

private theorem sum_pad (a : Nat → R) (r h : Nat) (rh : r≤h) (az : ∀ i, r≤i → a i=0) :
    degreeSum a h=degreeSum a r := by
  induction h with
  | zero => have e : r=0 := Nat.eq_zero_of_le_zero rh;rw [e]
  | succ h ih =>
    by_cases e : r=h+1
    · rw [e]
    · rw [degreeSum,az h (by omega),add_zero,ih (by omega)]

private theorem sum_congr (a b : Nat → R) (r : Nat) (eq : ∀ i, i<r → a i=b i) :
    degreeSum a r=degreeSum b r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [degreeSum,degreeSum,ih (fun i hi => eq i (by omega)),eq r (by omega)]

private theorem mono_x (m : Nat) (a : R) : Lift a*X m=monomial m a := by
  apply Series.ext;funext k
  change (monomial 0 a*X m).coeff k=_
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
  change a*(if k=m then 1 else 0)=(if k=m then a else 0)
  split <;> first | exact mul_one _ | exact mul_zero _

theorem g_zero {q : Nat} (N : Nodes R q) (y : R) : g N y 0=1 := mul_one _

theorem x_tail {q : Nat} (hq : 1<q) (N : Nodes R q) (y : R) (n : Nat) :
    X 1*(1+tail N y n)=linear q (g (mapNodes constants N) (Lift y)) (X 1) (n+1) := by
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  induction n with
  | zero => change X 1*(1+0)=0+g (mapNodes constants N) (Lift y) 0*X 1
            rw [g_zero,one_mul,add_zero,zero_add,mul_one]
  | succ n ih =>
    change X 1*(1+(tail N y n+monomial (q^(n+1)-1) (g N y (n+1))))=
      linear q _ (X 1) (n+1)+g (mapNodes constants N) (Lift y) (n+1)*iterate q (X 1) (n+1)
    rw [←add_assoc,mul_add,ih,←map_g constants N y (n+1),iterate_power,Xpow,Nat.one_mul,←mono_x]
    have nz : 0<q^(n+1) := Nat.pow_pos (by omega)
    rw [show X 1*(Lift (g N y (n+1))*X (q^(n+1)-1))=
      Lift (g N y (n+1))*(X 1*X (q^(n+1)-1)) by ac_rfl,Xadd,show 1+(q^(n+1)-1)=q^(n+1) by omega]

private theorem tail_conv {q : Nat} (N : Nodes R q) (y : R) (k r : Nat) (M : Series R) :
    (tail N y r*M).coeff k=degreeSum (fun i => if q^(i+1)-1≤k then g N y (i+1)*M.coeff (k-(q^(i+1)-1)) else 0) r := by
  induction r with
  | zero => change ((0:Series R)*M).coeff k=0;rw [zero_mul];rfl
  | succ r ih =>
    change ((tail N y r+monomial (q^(r+1)-1) (g N y (r+1)))*M).coeff k=_
    rw [add_mul]
    change (tail N y r*M).coeff k+(monomial (q^(r+1)-1) (g N y (r+1))*M).coeff k=_+_
    rw [ih,monomial_mul_coeff]

theorem inverse_at_node {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) :
    (1+tail N (iterate q N.t n) n)*G N (iterate q N.t n)=1 := by
  let y := iterate q N.t n
  let H := G N y
  have hq := F.size
  have p (i : Nat) : 0<q^(i+1)-1 := by have := Nat.lt_pow_self (n:=i+1) hq;omega
  change (1+tail N y n)*H=1
  rw [add_mul,one_mul]
  apply Series.ext;funext k
  change cutoffCoeff N y k+(tail N y n*H).coeff k=_
  rw [tail_conv,cutoffCoeff]
  let a (i : Nat) := if q^(i+1)-1≤k then g N y (i+1)*H.coeff (k-(q^(i+1)-1)) else 0
  have afterN (i : Nat) (hn : n≤i) : a i=0 := by
    dsimp only [a,y];rw [g_node F N n (i+1),show coeff N n (i+1)=0 from if_neg (by omega),zero_mul,zero_mul]
    split <;> rfl
  have afterK (i : Nat) (hk : k+1≤i) : a i=0 := by
    have := Nat.lt_pow_self (n:=i+1) hq
    exact if_neg (by omega)
  have full : degreeSum a n=degreeSum a (k+1) := by
    by_cases e : k+1≤n
    · exact sum_pad a _ _ e afterK
    · exact (sum_pad a _ _ (by omega) afterN).symm
  rw [full]
  by_cases z : k=0
  · subst k;rw [if_pos rfl]
    change (1:R)+(0+a 0)=1
    rw [show a 0=0 from if_neg (by have := p 0;omega),add_zero,add_zero]
  · rw [if_neg z]
    have same : (degreeSum (fun i => if _e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k then
      g N y (i+1)*cutoffCoeff N y (k-(q^(i+1)-1)) else 0) (k+1))=degreeSum a (k+1) := by
      apply sum_congr
      intro i _
      by_cases e : q^(i+1)-1≤k
      · rw [dif_pos ⟨p i,e⟩];exact (if_pos e).symm
      · rw [dif_neg (fun h => e h.2)];exact (if_neg e).symm
    rw [same,left_neg]
    exact (if_neg z).symm

abbrev E {q : Nat} (N : Nodes R q) (n : Nat) : Series R :=
  linear q (g (mapNodes constants N) (Lift (iterate q N.t n))) (X 1) (n+1)

abbrev H {q : Nat} (N : Nodes R q) (n : Nat) : Series R := G N (iterate q N.t n)

theorem EG {q : Nat} (F : Frobenius R q) (N : Nodes R q) (n : Nat) : E N n*H N n=X 1 := by
  dsimp only [E,H]
  rw [←x_tail F.size N (iterate q N.t n) n,mul_assoc,inverse_at_node F,mul_one]

private theorem at_C {q : Nat} (FS : Frobenius (Series R) q) (N : Nodes R q) (n : Nat) (Z : Series R) :
    linear q (g (mapNodes constants N) (Lift (iterate q N.t n))) Z (n+1)=
      C (mapNodes constants N) n (Lift (ell N n)*Z) := by
  let NN := mapNodes constants N
  change linear q (g NN (constants.cast (iterate q N.t n))) Z (n+1)=_
  rw [map_iter]
  change linear q (g NN (iterate q NN.t n)) Z (n+1)=_
  rw [E_at_node FS NN n Z,←map_ell]

private theorem dilate_linear {q : Nat} (N : Nodes R q) (y b : R) (r : Nat) :
    (dilate b).cast (linear q (g (mapNodes constants N) (Lift y)) (X 1) r)=
    linear q (g (mapNodes constants N) (Lift y)) (Lift b*X 1) r := by
  induction r with
  | zero => exact (dilate b).zero
  | succ r ih =>
    change (dilate b).cast (linear q _ (X 1) r+g (mapNodes constants N) (Lift y) r*iterate q (X 1) r)=_
    rw [(dilate b).add,ih,(dilate b).mul,←map_g constants N y r,dilate_lift,map_iter,dilate_x]
    rw [show Lift (g N y r)=g (mapNodes constants N) (Lift y) r from map_g constants N y r];rfl

abbrev factor {q : Nat} (N : Nodes R q) (n : Nat) := -bracket q N.t (n+1)

private theorem factor_unit {q : Nat} (N : Nodes R q) (n : Nat) :
    Lift (-(N.inv n))*Lift (factor N n)=1 := by
  rw [show Lift (-N.inv n)*Lift (factor N n)=Lift ((-N.inv n)*(-bracket q N.t (n+1))) from (constants.mul ..).symm,
    neg_mul,mul_neg,negneg,mul_comm,N.unit]
  exact constants.one

/-- The denominator at two consecutive nodes, with the variable rescaled
by b=θ−θ^(q^(n+1)). -/
theorem E_step {q : Nat} (FS : Frobenius (Series R) q) (N : Nodes R q) (n : Nat) :
    Lift (factor N n)*E N (n+1) =
      (dilate (factor N n)).cast (E N n)*(1-powK ((dilate (factor N n)).cast (E N n)) (q-1)) := by
  let b := factor N n
  let T := (dilate b).cast (E N n)
  let NN := mapNodes constants N
  let Y := Lift (ell N (n+1))*X 1
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  have arg : Lift (ell N n)*(Lift b*X 1)=Y := by
    dsimp only [Y,ell,Lift,b,factor]
    rw [constants.mul]
    ac_rfl
  have old : T=C NN n Y := (dilate_linear N (iterate q N.t n) b _).trans
    ((at_C FS N n _).trans (congrArg (C NN n) arg))
  have new : E N (n+1)=C NN (n+1) Y := at_C FS N (n+1) (X 1)
  have step := C_step FS NN n Y
  rw [←new,←old] at step
  have cast : Lift b= -bracket q NN.t (n+1) := by
    change constants.cast (-bracket q N.t (n+1))=_
    rw [constants.neg,bracket,map_sub,map_iter];rfl
  change Lift b*E N (n+1)=T*(1-powK T (q-1))
  rw [cast,neg_mul,step,mul_sub,mul_one,show T*powK T (q-1)=powK T q from
    congrArg (powK T) (by have := FS.size;omega : q-1+1=q)]
  symm;apply neg_unique
  rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem dilated_support {e r : Nat} {F : Series R} (h : supported e r F) (c : R) :
    supported e r ((dilate c).cast F) := fun k hk => by change powK c k*F.coeff k=0;rw [h k hk,mul_zero]

/-- The change of the strict-cutoff generating function under a single
degree step is exactly the indicated congruence class of the old moments. -/
theorem H_step {q : Nat} (F : Frobenius R q) (FS : Frobenius (Series R) q) (N : Nodes R q)
    (n : Nat) (M : Series R) (hm : (1-E N n)*M=1) :
    H N (n+1)=(dilate (factor N n)).cast (H N n)+
      (Lift (factor N n)*X 1)*part (q-1) (q-1-1) ((dilate (factor N n)).cast M) := by
  let b := factor N n
  let e := q-1
  let Y := Lift b*X 1
  let T := (dilate b).cast (E N n)
  let A := (dilate b).cast (H N n)
  let B := H N (n+1)
  let J := (dilate b).cast M
  let D := 1-powK T e
  let v := part e (e-1) J
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  have old : T*A=Y := by
    dsimp only [T,A,Y];rw [←(dilate b).mul,EG F,dilate_x]
  have update : T*D=Lift b*E N (n+1) := (E_step FS N n).symm
  have next : T*(D*B)=T*A := by rw [←mul_assoc,update,mul_assoc,EG F,old]
  have cancelY {u v : Series R} (eq : Y*u=Y*v) : u=v := by
    apply Xcancel 1
    have xu (w : Series R) : Lift (-N.inv n)*(Y*w)=X 1*w := by
      dsimp only [Y,b]
      rw [←mul_assoc,←mul_assoc,factor_unit N n,one_mul]
    rw [←xu u,eq,xu]
  have db : D*B=A := by
    apply cancelY
    rw [←old]
    calc
      _ = A*(T*(D*B)) := by ac_rfl
      _ = A*(T*A) := congrArg (A*·) next
      _ = _ := by ac_rfl
  have he : 0<e := by have := F.size;dsimp [e];omega
  have pure := dilated_support (support_E F.size N (iterate q N.t n) (n+1)) b
  have unit : (1-T)*J=1 := by
    have h := congrArg (dilate b).cast hm
    simpa only [(dilate b).mul,map_sub,(dilate b).one] using h
  have proj : D*v=powK T (e-1) := projected_reciprocal he pure unit
  have t0 : T.coeff 0=0 := by
    change powK b 0*(E N n).coeff 0=0
    unfold E
    rw [←x_tail F.size N (iterate q N.t n) n,mul_constant]
    change 1*(0*_)=0;rw [zero_mul,mul_zero]
  have de : D.coeff 0=1 := by
    obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    change (1:R)-(powK T e).coeff 0=1
    rw [ej,powK,mul_constant,t0,zero_mul,sub_eq_add_neg,neg_zero,add_zero]
  change B=A+Y*v
  apply cancel_unit de
  rw [db,mul_add,show D*(Y*v)=Y*(D*v) by ac_rfl,proj,←old,
    show T*A*powK T (e-1)=(T*powK T (e-1))*A by ac_rfl,
    show T*powK T (e-1)=powK T e from congrArg (powK T) (by omega : e-1+1=e)]
  change A=(1-powK T e)*A+powK T e*A
  rw [sub_mul,one_mul,sub_plus]

private theorem predecessor_mod {e k : Nat} (he : 0<e) (div : e∣k+1) : k%e=(e-1)%e := by
  obtain ⟨a,ea⟩ := div
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by intro z;rw [z,Nat.mul_zero] at ea;omega : a≠0)
  rw [hm,Nat.mul_succ] at ea
  have eq : k=(e-1)+e*m := by omega
  rw [eq,Nat.add_mul_mod_self_left]

theorem cutoff_step {K : Type v} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Frobenius R A.elems.length) (FS : Frobenius (Series R) A.elems.length)
    (N : Nodes R A.elems.length) (B : ScalarMap K R) (n k : Nat) (div : A.elems.length-1∣k+1) :
    cutoffCoeff N (iterate A.elems.length N.t (n+1)) (k+1) =
      powK (factor N n) (k+1)*(cutoffCoeff N (iterate A.elems.length N.t n) (k+1)+
        interpolator N (iterate A.elems.length N.t n) k) := by
  let q := A.elems.length
  let e := q-1
  let b := factor N n
  let M := CarlitzInterpolation.moments A B N n
  let Y := iterate q N.t n
  let J := (dilate b).cast M
  have Hs := H_step F FS N n M (generating_at_node A one hd F FS N B n)
  have eq := congrArg (fun s : Series R => s.coeff (k+1)) Hs
  change cutoffCoeff N (iterate q N.t (n+1)) (k+1) =
    powK b (k+1)*cutoffCoeff N Y (k+1)+((Lift b*X 1)*part e (e-1) J).coeff (k+1) at eq
  change cutoffCoeff N (iterate q N.t (n+1)) (k+1)=powK b (k+1)*_
  rw [eq,mul_add,mono_x,monomial_mul_coeff,if_pos (by omega),Nat.add_sub_cancel]
  have hres : k%e=(e-1)%e := predecessor_mod (by have := F.size; dsimp [e,q];omega) div
  have sel : (part e (e-1) J).coeff k=powK b k*M.coeff k := if_pos hres
  have mm : M.coeff k=interpolator N Y k := (moment_coeff A B N n k).trans (interpolation A one hd F FS N B n k).symm
  rw [sel,←mul_assoc,mm]
  rfl

theorem initial {q : Nat} (F : Frobenius R q) (N : Nodes R q) (k : Nat) : cutoffCoeff N N.t (k+1)=0 := by
  have eq := inverse_at_node F N 0
  change (1+0)*G N N.t=1 at eq
  rw [add_zero,one_mul] at eq
  exact congrArg (fun z : Series R => z.coeff (k+1)) eq

open MZV.Carlitz.Analytic (Bounded bounded_add bounded_mul bounded_pow)
private theorem cost_degree {q : Nat} (hq : 1<q) (i : Nat) : ellDegree q i*(q-1)=q*(q^i-1) := by
  induction i with
  | zero => simp [ellDegree]
  | succ i ih =>
    rw [ellDegree,Nat.add_mul,ih,Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one]
    have jp : 0<q^i := Nat.pow_pos (by omega)
    have ne : q≤q*q^i := Nat.le_mul_of_pos_right _ jp
    have gt : q^(i+1)≤q^(i+1)*q := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_comm (q^(i+1)) q] at gt ⊢
    have eq : q^(i+1)=q*q^i := Nat.pow_succ' .. 
    omega

private theorem sum_bounded (a : Nat → Series R) (m r : Nat) (h : ∀ i, i<r → Bounded (a i) m) :
    Bounded (degreeSum a r) m := by
  induction r with
  | zero => intro n _;rfl
  | succ r ih => exact bounded_add (ih (fun i e => h i (by omega))) (h r (by omega))

theorem cutoff_bounded {q : Nat} (hq : 1<q) (N : Nodes R q) (k : Nat) :
    Bounded (cutoffCoeff (mapNodes constants N) (X 1) k) (q*k/(q-1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [cutoffCoeff]
    by_cases z : k=0
    · rw [if_pos z]
      intro n hn;exact if_neg (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    · rw [if_neg z]
      have h := sum_bounded (R:=R) (fun i => if _e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k then
        g (mapNodes constants N) (X 1) (i+1)*cutoffCoeff (mapNodes constants N) (X 1) (k-(q^(i+1)-1)) else 0)
        (q*k/(q-1)) (k+1) (by
          intro i _
          dsimp only
          by_cases e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k
          · simp only [e,dif_pos,if_true]
            have b := bounded_mul (g_bounded N (i+1)) (ih (k-(q^(i+1)-1)) (by omega))
            have le : ellDegree q (i+1)+(q*(k-(q^(i+1)-1))/(q-1))≤q*k/(q-1) := by
              apply (Nat.le_div_iff_mul_le (by omega : 0<q-1)).mpr
              rw [Nat.add_mul,cost_degree hq,Nat.mul_comm (_/(q-1))]
              have lb := Nat.mul_div_le (q*(k-(q^(i+1)-1))) (q-1)
              have split : q*(q^(i+1)-1)+q*(k-(q^(i+1)-1))=q*k := by rw [←Nat.mul_add];congr 1;omega
              omega
            exact fun n hi => b n (by omega)
          · simp only [e,dif_neg,if_false];intro n _;rfl)
      intro n hn
      exact (congrArg Neg.neg (h n hn)).trans neg_zero

private theorem g_factor {q : Nat} (F : Frobenius R q) (N : Nodes R q) (y : R) (i : Nat) :
    ∃ a, g N y (i+1)=powK (N.t-y) (q^(i+1))*a := by
  have num (j : Nat) : ∃ a,numerator q N.t y (j+1)=powK (N.t-y) (q^(j+1))*a := by
    induction j with
    | zero => refine ⟨1,?_⟩
              change (powK N.t q-powK y q)*powK (1:R) q=_
              rw [pow_one_base,Nat.pow_one,pow_sub F]
    | succ j ih =>
      obtain ⟨a,e⟩ := ih
      refine ⟨(iterate q N.t (j+1+1)-powK y q)*powK a q,?_⟩
      rw [numerator,e,pow_mul,pow_iters,Nat.pow_succ q (j+1)]
      letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
      letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
      ac_rfl
  obtain ⟨a,e⟩ := num i
  exact ⟨invD N (i+1)*a,by rw [g,e,←mul_assoc,mul_comm (invD N (i+1)),mul_assoc]⟩

private theorem sum_multiple (a : R) (f : Nat → R) (r : Nat) (h : ∀ i,i<r → ∃ c,f i=a*c) :
    ∃ c,degreeSum f r=a*c := by
  induction r with
  | zero => exact ⟨0,(mul_zero _).symm⟩
  | succ r ih =>
    obtain ⟨c,hc⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨d,hd⟩ := h r (by omega)
    exact ⟨c+d,by rw [degreeSum,hc,hd,mul_add]⟩

/-- The positive cutoff coefficient G_u(y) has at least u+1 factors of
θ−y, including after specialization in a coefficient algebra. -/
theorem cutoff_multiple {q : Nat} (F : Frobenius R q) (N : Nodes R q) (y : R) (u : Nat) (pu : 0<u) :
    ∃ c,cutoffCoeff N y u=powK (N.t-y) (u+1)*c := by
  let b := N.t-y
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction u using Nat.strongRecOn with
  | ind u ih =>
    let a (i : Nat) := if _e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤u then
        g N y (i+1)*cutoffCoeff N y (u-(q^(i+1)-1)) else 0
    have hm (i : Nat) : ∃ c,a i=powK b (u+1)*c := by
      by_cases e : 0<q^(i+1)-1 ∧ q^(i+1)-1≤u
      · dsimp only [a];rw [dif_pos e]
        let m := u-(q^(i+1)-1)
        have low : m<u := by dsimp [m];omega
        have eu : q^(i+1)+m=u+1 := by dsimp [m];omega
        have hh : ∃ c,cutoffCoeff N y m=powK b m*c := by
          by_cases z : m=0
          · exact ⟨cutoffCoeff N y m,by rw [z,powK,one_mul]⟩
          · obtain ⟨c,hc⟩ := ih m low (by omega)
            exact ⟨b*c,by rw [hc];change (b*powK b m)*c=powK b m*(b*c);ac_rfl⟩
        obtain ⟨c,hc⟩ := hh
        obtain ⟨d,hd⟩ := g_factor F N y i
        refine ⟨d*c,?_⟩
        change g N y (i+1)*cutoffCoeff N y m=_
        rw [hd,hc,←eu,FieldMoments.pow_add]
        dsimp only [b]
        ac_rfl
      · exact ⟨0,by dsimp only [a];rw [dif_neg e,mul_zero]⟩
    obtain ⟨c,hc⟩ := sum_multiple (powK b (u+1)) a (u+1) (fun i _ => hm i)
    refine ⟨-c,?_⟩
    rw [cutoffCoeff,if_neg (by omega)]
    change -(degreeSum a (u+1))=_
    rw [hc,mul_neg]

section Ambient
open CarlitzInterpolationAmbient ValueAlgebra Joint
variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (domain : DomainLaw K)
local instance : CutoffRing (Coefficient one domain) := ambientRing one domain

/-- Actual strict cutoff of an even singleton, interpolated in the same
fraction field and with the same θ as the Thakur degree factor. -/
theorem actual_cutoff (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n k : Nat) (div : A.elems.length-1∣k+1) :
    cutoffCoeff (nodes one domain hq) (iterate A.elems.length (theta one domain) n) (k+1)=
      powK (ell (nodes one domain hq) n) (k+1)*(incl one domain).cast (cutoff (powerSum A) n [k+1]) := by
  let N := nodes one domain hq
  let I := incl one domain
  obtain ⟨F,FS⟩ := ambient_frobenius one domain A hp size hq
  change cutoffCoeff N (iterate A.elems.length N.t n) (k+1)=_
  induction n with
  | zero =>
    rw [show cutoffCoeff N (iterate A.elems.length N.t 0) (k+1)=0 from initial F N k,
      show cutoff (powerSum A) 0 [k+1]=0 from rfl,I.zero,mul_zero]
  | succ n ih =>
    have intr : interpolator N (iterate A.elems.length N.t n) k=powK (ell N n) (k+1)*I.cast (powerSum A n (k+1)) :=
      actual_interpolation one domain A hp size hq n k
    rw [cutoff_step A one domain F FS N (base one domain) n k div,ih,intr,cutoff_succ_cons,
      show cutoff (powerSum A) n []=1 from rfl,mul_one,I.add,ell,pow_mul,mul_assoc]
    rw [mul_add (powK (ell N n) (k+1))]

end Ambient

end MZV.CarlitzCutoffInterpolation

