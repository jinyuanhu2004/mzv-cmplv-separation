import CarlitzCanonicalReversal

/-! Complementary mixed gauge obstruction in the ordinary polynomial ring. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace
  CarlitzInterpolation CarlitzInterpolationAmbient ValueAlgebra Joint CarlitzPellarin
open MZV.Carlitz.Analytic (Bounded)

variable {R : Type u} [CutoffRing R]

def reverseAt (m : Nat) (F : Series R) : Series R := ⟨fun i => if i≤m then F.coeff (m-i) else 0⟩

def nodeFactor (k : Nat) (c : R) : Series R := Lift c-X k
def reverseFactor (k : Nat) (c : R) : Series R := monomial k c-1

theorem node_coeff (k : Nat) (c : R) (F : Series R) (n : Nat) :
    (nodeFactor k c*F).coeff n=c*F.coeff n-(if k≤n then F.coeff (n-k) else 0) := by
  rw [nodeFactor,sub_mul]
  change (Lift c*F).coeff n-(X k*F).coeff n=_
  simp only [Lift,constants,monomial_mul_coeff,if_pos (Nat.zero_le n),Nat.sub_zero,one_mul]

private theorem rev_coeff (k : Nat) (c : R) (F : Series R) (n : Nat) :
    (reverseFactor k c*F).coeff n=(if k≤n then c*F.coeff (n-k) else 0)-F.coeff n := by
  rw [reverseFactor,sub_mul,one_mul]
  change (monomial k c*F).coeff n-_=_
  rw [monomial_mul_coeff]

theorem bound_node {m : Nat} (k : Nat) (c : R) (F : Series R) (bd : Bounded F m) :
    Bounded (nodeFactor k c*F) (m+k) := by
  intro n high;rw [node_coeff,if_pos (by omega),bd _ (by omega),bd _ (by omega),mul_zero,sub_eq_add_neg,add_neg]

theorem reverse_node {m : Nat} (k : Nat) (c : R) (F : Series R) (bd : Bounded F m) :
    reverseAt (m+k) (nodeFactor k c*F)=reverseFactor k c*reverseAt m F := by
  apply Series.ext;funext j
  rw [rev_coeff]
  change (if j≤m+k then (nodeFactor k c*F).coeff (m+k-j) else 0)=
    (if k≤j then c*(if j-k≤m then F.coeff (m-(j-k)) else 0) else 0)-(if j≤m then F.coeff (m-j) else 0)
  by_cases outer : j≤m+k
  · rw [if_pos outer,node_coeff]
    by_cases low : k≤j
    · rw [if_pos low,if_pos (by omega : j-k≤m),show m-(j-k)=m+k-j by omega]
      by_cases mid : j≤m
      · rw [if_pos mid,if_pos (by omega : k≤m+k-j),show m+k-j-k=m-j by omega]
      · rw [if_neg mid,if_neg (by omega : ¬k≤m+k-j)]
    · rw [if_neg low,bd _ (by omega : m<m+k-j),mul_zero]
      by_cases mid : j≤m
      · rw [if_pos mid,if_pos (by omega : k≤m+k-j),show m+k-j-k=m-j by omega]
      · rw [if_neg mid,if_neg (by omega : ¬k≤m+k-j)]
  · rw [if_neg outer,if_pos (by omega : k≤j),if_neg (by omega : ¬j-k≤m),if_neg (by omega : ¬j≤m),
      mul_zero,sub_eq_add_neg,add_neg]

theorem reverse_spread {q : Nat} (hq : 0<q) (m : Nat) (F : Series R) :
    reverseAt (q*m) (spread q F)=spread q (reverseAt m F) := by
  apply Series.ext;funext j
  change (if j≤q*m then (if (q*m-j)%q=0 then F.coeff ((q*m-j)/q) else 0) else 0)=
    (if j%q=0 then (if j/q≤m then F.coeff (m-j/q) else 0) else 0)
  have base : j%q+q*(j/q)=j := Nat.mod_add_div j q
  by_cases hi : j≤q*m
  · rw [if_pos hi]
    by_cases div : j%q=0
    · rw [if_pos div]
      have eq : j=q*(j/q) := by omega
      have le : j/q≤m := by
        by_cases le : j/q≤m
        · exact le
        · have gt := Nat.mul_lt_mul_of_pos_left (show m<j/q by omega) hq;omega
      have sub : q*m-j=q*(m-j/q) := by rw [Nat.mul_sub,←eq]
      rw [if_pos le,sub,Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ hq]
    · rw [if_neg div,if_neg (fun z => div (Nat.mod_eq_zero_of_dvd (by
        have h := Nat.dvd_sub (Nat.dvd_mul_right q m) (Nat.dvd_of_mod_eq_zero z)
        simpa only [Nat.sub_sub_self hi] using h)))]
  · rw [if_neg hi]
    by_cases div : j%q=0
    · rw [if_pos div,if_neg (fun le => hi (by have := Nat.mul_le_mul_left q le;omega))]
    · rw [if_neg div]

theorem powered_rev {m : Nat} (c : R) (F : Series R) (bd : Bounded F m) (t : Nat) :
    Bounded (powK (nodeFactor 1 c) t*F) (m+t) ∧
    reverseAt (m+t) (powK (nodeFactor 1 c) t*F)=powK (reverseFactor 1 c) t*reverseAt m F := by
  induction t with
  | zero => simpa only [powK,one_mul,Nat.add_zero] using And.intro bd (rfl : reverseAt m F=reverseAt m F)
  | succ t ih =>
    simp only [powK,mul_assoc]
    refine ⟨bound_node 1 c _ ih.1,?_⟩
    rw [show m+(t+1)=m+t+1 by omega,reverse_node 1 c _ ih.1,ih.2]

theorem lift_coeff (v : R) (F : Series R) (j : Nat) : (Lift v*F).coeff j=v*F.coeff j := by
  change (monomial 0 v*F).coeff j=_
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]

private theorem opposite (a b : R) : a-b= -(b-a) := by
  apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem reverse_linear (c : R) :
    reverseFactor 1 c=Lift (-1:R)*(1-Lift c*X 1) := by
  have mon : Lift c*X 1=monomial 1 c := by
    apply Series.ext;funext i;rw [lift_coeff]
    change (c*(if i=1 then (1:R) else 0))=(if i=1 then c else 0)
    by_cases e : i=1 <;> simp [e,mul_one,mul_zero]
  rw [mon,reverseFactor,opposite _ (1:Series R),show Lift (-1:R)= -(1:Series R) by rw [Lift,constants.neg,constants.one],
    neg_mul,one_mul]

private theorem neg_zero_coeff (F : Series R) (j : Nat) : (-F).coeff j= -(F.coeff j) := rfl

/-- The low reversed coefficients of the forward mixed-gauge equation.
The sign cancels after comparing its constant coefficient. -/
theorem gauge_reversal {q B m : Nat} (hq : 1<q) (mB : m<B) (t : Nat) (balance : q*m=m+t+B)
    (T θ : R) (F : Series R) (bd : Bounded F m) (monic : F.coeff m=1)
    (high : ∀ n,m+t<n → (spread q F).coeff n=
      (nodeFactor B T*(powK (nodeFactor 1 θ) t*F)).coeff n) :
    let P := reverseAt m F;
    ∀ j,j<B → (spread q P).coeff j=(powK (1-Lift θ*X 1) t*P).coeff j := by
  let P := reverseAt m F
  let M := powK (1-Lift θ*X 1) t
  let sig := powK (-1:R) t
  have p0 : P.coeff 0=1 := by change (if 0≤m then F.coeff (m-0) else 0)=1;simp [monic]
  obtain ⟨power,rev⟩ := powered_rev θ F bd t
  have shapes := reverse_node B T _ power
  rw [rev] at shapes
  have eig (j : Nat) (hj : j<B) : (spread q P).coeff j=(-sig)*(M*P).coeff j := by
    have inside : j≤q*m := by omega
    have hh := high (q*m-j) (by omega)
    have lhs : (spread q P).coeff j=(spread q F).coeff (q*m-j) := by
      change (spread q (reverseAt m F)).coeff j=_
      rw [←reverse_spread (by omega)];exact if_pos inside
    rw [lhs,hh]
    have e := congrArg (fun Z : Series R => Z.coeff j) shapes
    change (if j≤m+t+B then _ else 0)=_ at e
    rw [if_pos (by omega),←balance] at e
    dsimp only at e
    rw [rev_coeff,if_neg (by omega : ¬B≤j),sub_eq_add_neg,zero_add] at e
    rw [e,reverse_linear,pow_mul,←constants.pow,mul_assoc,lift_coeff,neg_mul]
  have unit : -sig=1 := by
    have z := eig 0 (by omega)
    change (if 0%q=0 then P.coeff (0/q) else 0)= _ at z
    have m0 : M.coeff 0=1 := by
      change constantTerm.cast (powK _ t)=1
      rw [constantTerm.pow]
      have a : constantTerm.cast (1-Lift θ*X 1)=1 := by
        change 1-(Lift θ*X 1).coeff 0=1
        rw [lift_coeff];change 1-θ*0=1;rw [mul_zero,sub_eq_add_neg,neg_zero,add_zero]
      rw [a,pow_one_base]
    simp only [Nat.zero_mod,if_pos rfl,Nat.zero_div,mul_constant,m0,p0,mul_one] at z
    exact z.symm
  change ∀ j,j<B → (spread q P).coeff j=(M*P).coeff j
  intro j hj
  rw [eig j hj,unit,one_mul]

theorem last_nonzero (F : Series R) (m : Nat) (bd : Bounded F m) (nz : F≠0) :
    ∃ l,l≤m ∧ Bounded F l ∧ F.coeff l≠0 := by
  induction m with
  | zero =>
    refine ⟨0,Nat.le_refl _,bd,fun e => nz ?_⟩
    apply Series.ext;funext n;cases n with
    | zero => exact e
    | succ n => exact bd _ (by omega)
  | succ m ih =>
    by_cases top : F.coeff (m+1)=0
    · obtain ⟨l,le,bd',nz'⟩ := ih (fun n hn => by
        by_cases e : n=m+1
        · exact e ▸ top
        · exact bd n (by omega))
      exact ⟨l,by omega,bd',nz'⟩
    · exact ⟨m+1,Nat.le_refl _,bd,top⟩

theorem last_node {m k : Nat} (pk : 0<k) (c : R) (F : Series R)
    (bd : Bounded F m) (nz : F.coeff m≠0) : (nodeFactor k c*F).coeff (m+k)≠0 := by
  rw [node_coeff,bd _ (by omega),mul_zero,if_pos (by omega),Nat.add_sub_cancel,sub_eq_add_neg,zero_add]
  intro e;apply nz;simpa only [negneg,neg_zero] using congrArg Neg.neg e

theorem last_power {m : Nat} (c : R) (F : Series R) (bd : Bounded F m) (nz : F.coeff m≠0)
    (t : Nat) : (powK (nodeFactor 1 c) t*F).coeff (m+t)≠0 := by
  induction t with
  | zero => simpa only [powK,one_mul,Nat.add_zero] using nz
  | succ t ih => rw [powK,mul_assoc];exact last_node (by decide : 0<1) c _ (powered_rev c F bd t).1 ih

theorem spread_bound {q : Nat} {m : Nat} (F : Series R) (bd : Bounded F m) :
    Bounded (spread q F) (q*m) := by
  intro n hi
  change (if n%q=0 then F.coeff (n/q) else 0)=0
  by_cases dv : n%q=0
  · have e := Nat.mod_add_div n q
    rw [if_pos dv,bd]
    by_cases le : n/q≤m
    · have := Nat.mul_le_mul_left q le;omega
    · omega
  · rw [if_neg dv]

theorem gauge_full_degree {q B m : Nat} (hq : 1<q) (mB : m<B) (t : Nat) (balance : q*m=m+t+B)
    (T θ : R) (F : Series R) (bd : Bounded F m) (nz : F≠0)
    (high : ∀ n,m+t<n → (spread q F).coeff n=
      (nodeFactor B T*(powK (nodeFactor 1 θ) t*F)).coeff n) : F.coeff m≠0 := by
  obtain ⟨l,lm,bound,top⟩ := last_nonzero F m bd nz
  by_cases e : l=m
  · exact e ▸ top
  have less : q*l<l+t+B := by
    have dpos : 0<m-l := by omega
    have gt : m-l<q*(m-l) := by simpa using Nat.mul_lt_mul_of_pos_right hq dpos
    have sum : q*m=q*(m-l)+q*l := by rw [←Nat.mul_add,Nat.sub_add_cancel lm]
    omega
  have e := high (l+t+B) (by omega)
  rw [spread_bound F bound _ less] at e
  exact False.elim (last_node (by omega : 0<B) T _ (powered_rev θ F bound t).1 (last_power θ F bound top t) e.symm)

theorem degree_scale (c : R) (e : Nat→R) (n : Nat) :
    degreeSum (fun i => c*e i) n=c*degreeSum e n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [degreeSum,degreeSum,ih,mul_add]

theorem same_sum (f g : Nat→R) (n : Nat) (h : ∀ i,i<n → f i=g i) : degreeSum f n=degreeSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [degreeSum,degreeSum,h n (by omega),ih (fun i hi => h i (by omega))]

private theorem reindex_sum (f : Nat→R) (m : Nat) :
    degreeSum (fun i => f (m-i)) (m+1)=degreeSum f (m+1) := by
  have shift (g : Nat→R) (n : Nat) : degreeSum g (n+1)=g 0+degreeSum (fun i => g (i+1)) n := by
    induction n with
    | zero => change 0+g 0=g 0+0;rw [zero_add,add_zero]
    | succ n ih => rw [degreeSum,ih,add_assoc];rfl
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [shift,show degreeSum f (m+1+1)=degreeSum f (m+1)+f (m+1) by rfl]
    simp only [Nat.sub_zero,Nat.add_sub_add_right]
    rw [ih,add_comm]

theorem spread_scale (c : R) (q : Nat) (F : Series R) :
    spread q (Lift c*F)=Lift c*spread q F := by
  apply Series.ext;funext n
  rw [lift_coeff];change (if n%q=0 then (Lift c*F).coeff (n/q) else 0)=c*(if n%q=0 then _ else 0)
  by_cases dv : n%q=0 <;> simp only [dv,if_true,if_false,lift_coeff,mul_zero]

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- A bounded mixed gauge vanishes if it has a root at its first
Frobenius node; the bounded forcing is exactly the high-coefficient hypothesis.
The polynomial is arbitrary, including nonmonic polynomials of smaller degree. -/
theorem mixed_gauge_obstruction {q B m : Nat} (hq : 1<q) (mB : m<B) (t : Nat)
    (balance : q*m=m+t+B) (T : Coefficient one dom) (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (high : ∀ n,m+t<n → (spread q F).coeff n=
      (nodeFactor B T*(powK (nodeFactor 1 (theta one dom)) t*F)).coeff n)
    (root : degreeSum (fun i => F.coeff i*powK (theta one dom) (q*i)) (m+1)=0) : F=0 := by
  apply Classical.byContradiction;intro nz
  let θ := theta one dom
  obtain ⟨c,hc⟩ := inverse_exists one dom (F.coeff m) (gauge_full_degree hq mB t balance T θ F bd nz high)
  let G := Lift c*F
  have bg : Bounded G m := fun i hi => by change (Lift c*F).coeff i=0;rw [lift_coeff,bd i hi,mul_zero]
  have mono : G.coeff m=1 := (lift_coeff c F m).trans ((mul_comm ..).trans hc)
  have hg (n : Nat) (hn : m+t<n) : (spread q G).coeff n=(nodeFactor B T*(powK (nodeFactor 1 θ) t*G)).coeff n := by
    letI : Std.Associative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_comm⟩
    change (spread q (Lift c*F)).coeff n=_
    rw [spread_scale,lift_coeff,high n hn,←lift_coeff]
    congr 1;dsimp [G,θ];ac_rfl
  let P := reverseAt m G
  have p0 : P.coeff 0=1 := by change (if 0≤m then G.coeff (m-0) else 0)=1;simp [mono]
  have con := gauge_reversal hq mB t balance T θ G bg mono hg
  apply reversal_at_node_ne one dom hq mB t P p0 con
  let term i := F.coeff i*powK θ (q*i)
  calc
    _ = degreeSum (fun i => c*term (m-i)) (m+1) := by
      apply same_sum;intro i hi
      change (if i≤m then G.coeff (m-i) else 0)*_=_
      rw [if_pos (by omega)];change ((Lift c*F).coeff (m-i))*_=_
      rw [lift_coeff,mul_assoc]
    _ = c*degreeSum term (m+1) := by rw [degree_scale,reindex_sum]
    _ = 0 := by rw [show degreeSum term (m+1)=0 from root,mul_zero]

/-- Finite polynomial evaluation through inclusive degree d. -/
def valueAt (y : R) (F : Series R) (d : Nat) := degreeSum (fun j => F.coeff j*powK y j) (d+1)

theorem value_spread {q : Nat} (y : R) (F : Series R) (n : Nat) :
    valueAt y (spread q F) n=degreeSum (fun i => F.coeff i*powK y (q*i)) (n/q+1) := by
  induction n with
  | zero =>
    simp only [valueAt,degreeSum,spread,Nat.zero_mod,if_pos rfl,if_true,Nat.zero_div,Nat.mul_zero]
  | succ n ih =>
    change valueAt y (spread q F) n+((if (n+1)%q=0 then F.coeff ((n+1)/q) else 0)*powK y (n+1))=_
    rw [ih]
    by_cases dv : (n+1)%q=0
    · have inc := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero dv)
      have id := Nat.mod_add_div (n+1) q
      rw [dv,Nat.zero_add,inc] at id
      rw [if_pos dv,inc,show degreeSum (fun i => F.coeff i*powK y (q*i)) (n/q+1+1)=
        degreeSum (fun i => F.coeff i*powK y (q*i)) (n/q+1)+F.coeff (n/q+1)*powK y (q*(n/q+1)) by rfl,id]
    · rw [if_neg dv,zero_mul,add_zero,Nat.succ_div_of_not_dvd (fun h => dv (Nat.mod_eq_zero_of_dvd h))]

theorem value_add (y : R) (F G : Series R) (d : Nat) :
    valueAt y (F+G) d=valueAt y F d+valueAt y G d := by
  have h (n : Nat) : degreeSum (fun i => (F+G).coeff i*powK y i) n=
      degreeSum (fun i => F.coeff i*powK y i) n+degreeSum (fun i => G.coeff i*powK y i) n := by
    induction n with
    | zero => exact (add_zero _).symm
    | succ n ih =>
      letI : Std.Associative (fun a b : R => a+b) := ⟨add_assoc⟩
      letI : Std.Commutative (fun a b : R => a+b) := ⟨add_comm⟩
      simp only [degreeSum,ih]
      change _+((F.coeff n+G.coeff n)*powK y n)=_;rw [add_mul];ac_rfl
  exact h _

theorem value_extend {m d : Nat} (y : R) (F : Series R) (bd : Bounded F m)
    (le : m≤d) : valueAt y F d=valueAt y F m := by
  induction d with
  | zero => have := Nat.eq_zero_of_le_zero le;subst m;rfl
  | succ d ih =>
    by_cases eq : m=d+1
    · rw [eq]
    · change valueAt y F d+(F.coeff (d+1)*powK y (d+1))=_
      rw [bd _ (by omega),zero_mul,add_zero,ih (by omega)]

/-- Evaluation at c annihilates (c−y)F. -/
private theorem vanishes_at_factor (c : R) (F : Series R) (d : Nat) :
    valueAt c (nodeFactor 1 c*F) d=F.coeff d*powK c (d+1) := by
  letI : Std.Associative (fun a b : R => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : R => a*b) := ⟨mul_comm⟩
  induction d with
  | zero =>
    change 0+(nodeFactor 1 c*F).coeff 0*1=_
    rw [node_coeff,if_neg (by decide),sub_eq_add_neg,neg_zero,add_zero,mul_one,zero_add,
      powK,powK,mul_one,mul_comm]
  | succ d ih =>
    change valueAt c (nodeFactor 1 c*F) d+(nodeFactor 1 c*F).coeff (d+1)*powK c (d+1)=_
    rw [ih,node_coeff,if_pos (by omega),Nat.add_sub_cancel,sub_mul,
      show c*F.coeff (d+1)*powK c (d+1)=F.coeff (d+1)*powK c (d+1+1) by change _=F.coeff (d+1)*(c*powK c (d+1));ac_rfl]
    rw [add_comm,sub_plus]

/-- The mixed gauge equation with bounded forcing D and D(θ)=0 forces
the polynomial and the forcing to vanish identically. -/
theorem complementary_gauge_zero {q B m : Nat} (hq : 1<q) (mB : m<B) {t : Nat} (pt : 0<t)
    (balance : q*m=m+t+B) (T : Coefficient one dom) (F D : Series (Coefficient one dom))
    (bd : Bounded F m) (dd : Bounded D (m+t))
    (eq : spread q F=nodeFactor B T*(powK (nodeFactor 1 (theta one dom)) t*F)+D)
    (d0 : valueAt (theta one dom) D (m+t)=0) : F=0 ∧ D=0 := by
  let θ := theta one dom
  have high (n : Nat) (hn : m+t<n) : (spread q F).coeff n=(nodeFactor B T*(powK (nodeFactor 1 θ) t*F)).coeff n := by
    rw [eq];change _+D.coeff n=_;rw [dd n hn,add_zero]
  have atQ := congrArg (fun G => valueAt θ G (q*m)) eq
  dsimp only at atQ
  rw [value_spread,Nat.mul_div_cancel_left _ (by omega),value_add,
    value_extend θ D dd (by omega),d0,add_zero] at atQ
  have mult : valueAt θ (nodeFactor B T*(powK (nodeFactor 1 θ) t*F)) (q*m)=0 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    let G := nodeFactor B T*(powK (nodeFactor 1 θ) s*F)
    have bG : Bounded G (m+s+B) := bound_node B T _ (powered_rev θ F bd s).1
    letI : Std.Associative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_comm⟩
    rw [show nodeFactor B T*(powK (nodeFactor 1 θ) (s+1)*F)=nodeFactor 1 θ*G by change _=_*(_*(_*_));rw [powK];ac_rfl,
      vanishes_at_factor,bG _ (by omega),zero_mul]
  have zero := mixed_gauge_obstruction one dom hq mB t balance T F bd high (atQ.trans mult)
  refine ⟨zero,?_⟩
  have sz : spread q (0:Series (Coefficient one dom))=0 := by
    apply Series.ext;funext i;change (if i%q=0 then (0:Coefficient one dom) else 0)=_;split <;> rfl
  rw [zero,sz,mul_zero,mul_zero,zero_add] at eq
  exact eq.symm

end MZV.CarlitzCanonical
