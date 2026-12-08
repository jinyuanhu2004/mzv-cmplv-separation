import CarlitzAnalyticJets

/-! Transport root multiplicities between the nodes y_j=θ^(q^j).
Taylor coefficients in Y are themselves full Laurent-coordinate power
series in x=1/θ. Coefficients are fixed under the substitution Z↦Z^q. -/
namespace MZV.Carlitz.Analytic.Multiplicity
open Thakur CutoffRing Kernel FiniteFieldAverage PacketCoefficients

variable {K : Type u} [CutoffRing K]
abbrev Bi (K : Type u) := Series (Series K)
private abbrev C (F : Series K) : Bi K := monomial 0 F
private abbrev Z : Bi K := 1+X 1

local instance : Std.Associative (fun a b : Bi K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Bi K => a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Bi K => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Bi K => a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : Series K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a*b) := ⟨mul_comm⟩

theorem char_series {p : Nat} (ch : HasCharacteristic p K) : HasCharacteristic p (Series K) := by
  have h (n : Nat) : natScalar (K:=Series K) n=CarlitzSubspace.constants.cast (natScalar (K:=K) n) := by
    induction n with
    | zero => exact CarlitzSubspace.constants.zero.symm
    | succ n ih => rw [natScalar,ih,natScalar,CarlitzSubspace.constants.add,CarlitzSubspace.constants.one]
  refine ⟨by rw [h,ch.vanishes,CarlitzSubspace.constants.zero],?_⟩
  intro n hn hnp hz
  rw [h] at hz
  exact ch.lower n hn hnp (congrArg (fun s : Series K => s.coeff 0) hz)

theorem dom_series (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) :
    ∀ x y : Series K, x≠0 → y≠0 → x*y≠0 := by
  intro x y hx hy h
  obtain ⟨i,oi⟩:=exists_hasXOrder hx
  obtain ⟨j,oj⟩:=exists_hasXOrder hy
  exact (hasXOrder_mul hd oi oj).2 (congrArg (fun s : Series K => s.coeff (i+j)) h)

private theorem pow_iter (U : Bi K) (a b : Nat) :
    seriesPow U (a*b)=seriesPow (seriesPow U a) b := by
  induction b with
  | zero => simp [seriesPow]
  | succ b ih => rw [Nat.mul_succ,pow_sum,ih,seriesPow,mul_comm]

private theorem unit_mul (k : Nat) (P : Bi K) (i : Nat) :
    ((1+X k)*P).coeff i=P.coeff i+(if k≤i then P.coeff (i-k) else 0) := by
  rw [add_mul,one_mulS]
  change _+(X k*P).coeff i=_
  rw [Xcoeff]

private theorem dilate_coeff {q : Nat} (hq : 0<q) (s m : Nat) :
    (seriesPow (1+X (K:=Series K) q) s).coeff (q*m)=(seriesPow Z s).coeff m := by
  induction s generalizing m with
  | zero =>
    change (if q*m=0 then (1:Series K) else 0)=(if m=0 then 1 else 0)
    by_cases e : m=0
    · simp [e]
    · rw [if_neg (Nat.ne_of_gt (Nat.mul_pos hq (by omega))),if_neg e]
  | succ s ih =>
    rw [seriesPow,seriesPow,unit_mul,unit_mul]
    cases m with
    | zero => simp only [Nat.mul_zero,if_neg (by omega : ¬q≤0),if_neg (by decide : ¬1≤0),add_zero]; exact ih 0
    | succ m =>
      rw [if_pos (by rw [Nat.mul_succ]; omega),if_pos (by omega),Nat.mul_succ,
          Nat.add_sub_cancel,Nat.add_sub_cancel,←Nat.mul_succ,ih,ih]

def count (q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => q*count q j+1

def taylor (q w j : Nat) : List (Nat×Series K) → Bi K
  | [] => 0
  | (s,c)::g => C (X ((w-(q-1)*s)*count q j)*c)*seriesPow Z s + taylor q w j g

def shiftTaylor (q w j : Nat) : List (Nat×Series K) → Bi K
  | [] => 0
  | (s,c)::g => C (X ((w-(q-1)*s)*count q (j+1))*c)*seriesPow Z (q*s) + shiftTaylor q w j g

def multiplier (q w j : Nat) : Bi K := seriesPow (C (X ((q-1)*count q j))-Z) w

def residual (q w j : Nat) (g : List (Nat×Series K)) : Bi K :=
  shiftTaylor q w j g-multiplier q w j*taylor q w j g

private theorem shift_coeff {p q f : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (w j m : Nat) (g : List (Nat×Series K)) :
    (shiftTaylor q w j g).coeff (q*m)=(taylor q w (j+1) g).coeff m := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    obtain ⟨s,c⟩:=t
    let U : Series K := X ((w-(q-1)*s)*count q (j+1))*c
    change (C U*seriesPow Z (q*s)).coeff (q*m)+(shiftTaylor q w j g).coeff (q*m)=
      (C U*seriesPow Z s).coeff m+(taylor q w (j+1) g).coeff m
    rw [ih,monomial_mul_coeff,monomial_mul_coeff,if_pos (Nat.zero_le _),if_pos (Nat.zero_le _),
      Nat.sub_zero,Nat.sub_zero,pow_iter]
    have zq : seriesPow (Z:Bi K) q=1+X q := by
      rw [eq,FieldFrobenius.series_pow_add_prime_power hp (char_series ch) (dom_series hd),pow_one,X_pow,Nat.mul_one]
    rw [zq,dilate_coeff (by omega)]

private theorem base_multiplier (w : Nat) : multiplier (K:=K) 2 w 0=X w*C (seriesPow (-1) w) := by
  have e : (1-Z:Bi K)= -X 1 := by
    apply add_cancel (c:=Z); rw [sub_plus]; unfold Z
    rw [add_comm (1:Bi K),←add_assoc,left_neg,zero_add]
  have neg : (-1:Bi K)*X 1= -X 1 := by rw [neg_mul,one_mulS]
  have sp (n : Nat) : seriesPow (C (-1:Series K)) n=C (seriesPow (-1:Series K) n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [seriesPow,ih,seriesPow]; exact (CarlitzSubspace.constants.mul ..).symm
  have n1 : C (-1:Series K)=(-1:Bi K) := by
    change CarlitzSubspace.constants.cast (-(1:Series K))=_
    rw [CarlitzSubspace.constants.neg,CarlitzSubspace.constants.one]
  change seriesPow (C (X (1*0))-Z) w=_
  rw [show C (X (1*0))=(1:Bi K) from rfl,e,←neg,pow_product,
      X_pow,Nat.mul_one,←n1,sp,mul_comm]

/-- Root propagation at the Carlitz nodes. If the forcing through chart
d−1 has the indicated orders at Y=0, the Taylor expansion of the gauge at
the d-th node vanishes in every degree m with q^d m<w. -/
theorem transport {p q f w d : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (g : List (Nat×Series K))
    (pos : 0<d) (hF : ∀ j, j<d → ∀ r, q^j*r<w → (residual q w j g).coeff r=0) :
    ∀ m, q^d*m<w → (taylor q w d g).coeff m=0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    intro m hm
    have e : q^d*(q*m)<w := by simpa only [Nat.pow_succ,Nat.mul_assoc] using hm
    have h := hF d (by omega) (q*m) e
    change (shiftTaylor q w d g).coeff (q*m)-(multiplier q w d*taylor q w d g).coeff (q*m)=0 at h
    have zero : (multiplier q w d*taylor q w d g).coeff (q*m)=0 := by
      cases d with
      | zero =>
        have eq0 : multiplier (K:=K) q w 0=multiplier 2 w 0 := by
          unfold multiplier; simp only [count,Nat.mul_zero]
        rw [eq0,base_multiplier,mul_assoc,Xcoeff,if_neg (by simpa only [Nat.pow_zero,Nat.one_mul] using Nat.not_le_of_gt e)]
      | succ d =>
        rw [mul_comm]
        apply mul_coeff_zero_of_left
        intro i hi
        apply ih (by omega) (fun j hj r hr=>hF j (by omega) r hr) i
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) e
    rw [zero,sub_eq_add_neg,neg_zero,add_zero,shift_coeff hp hq eq ch hd] at h
    exact h

/-- Normalize the polynomial forcing at y_j(1+Y) and weight w. -/
def normalize (q w j : Nat) (F : Rows K) : Nat → Bi K
  | 0 => C (X ((q*w)*count q j)*F 0)
  | B+1 => C (X ((q*w-(q-1)*(B+1))*count q j)*F (B+1))*seriesPow Z (B+1)+normalize q w j F B

private theorem Cmul (a b : Series K) : C (a*b)=C a*C b := CarlitzSubspace.constants.mul .. 
private theorem Cadd (a b : Series K) : C (a+b)=C a+C b := CarlitzSubspace.constants.add ..
private theorem Csub (a b : Series K) : C (a-b)=C a-C b := by
  rw [sub_eq_add_neg,sub_eq_add_neg,Cadd]; exact congrArg (C a+·) (CarlitzSubspace.constants.neg _)
private theorem Czero : C (0:Series K)=0 := CarlitzSubspace.constants.zero
private theorem CXadd (a b : Nat) : C (X (K:=K) (a+b))=C (X a)*C (X b) := by rw [X_add,Cmul]

theorem norm_add (q w j b : Nat) (F G : Rows K) :
    normalize q w j (fun i =>F i+G i) b=normalize q w j F b+normalize q w j G b := by
  induction b with
  | zero => simp only [normalize,mul_add,Cadd]
  | succ b ih => simp only [normalize,mul_add,Cadd,add_mul,ih]; ac_rfl

private theorem norm_sub (q w j b : Nat) (F G : Rows K) :
    normalize q w j (fun i =>F i-G i) b=normalize q w j F b-normalize q w j G b := by
  induction b with
  | zero => simp only [normalize,mul_sub,Csub]
  | succ b ih =>
    change C (X _*(F (b+1)-G (b+1)))*seriesPow Z (b+1)+normalize q w j (fun i => F i-G i) b=_
    rw [mul_sub,Csub,sub_mul,ih,normalize,normalize]
    apply add_cancel (c:=C (X _*G (b+1))*seriesPow Z (b+1)+normalize q w j G b)
    rw [sub_plus]
    calc
      _ = ((C (X _*F (b+1))*seriesPow Z (b+1)-C (X _*G (b+1))*seriesPow Z (b+1))+C (X _*G (b+1))*seriesPow Z (b+1))+
        ((normalize q w j F b-normalize q w j G b)+normalize q w j G b) := by ac_rfl
      _ = _ := by rw [sub_plus,sub_plus]; ac_rfl

private def mono (s : Nat) (c : Series K) : Rows K := fun i=>if i=s then c else 0

theorem norm_mono (q w j b s : Nat) (c : Series K) : normalize q w j (mono s c) b =
    if s≤b then C (X ((q*w-(q-1)*s)*count q j)*c)*seriesPow Z s else 0 := by
  induction b with
  | zero =>
    by_cases e : s=0
    · subst s; simp only [normalize,mono,if_pos rfl,Nat.le_refl,if_true,Nat.mul_zero,Nat.sub_zero,seriesPow,mul_one]
    · simp only [normalize,mono,if_neg (Ne.symm e),mul_zero,Czero,if_neg (by omega : ¬s≤0)]
  | succ b ih =>
    by_cases e : s=b+1
    · subst s; rw [normalize,show mono (b+1) c (b+1)=c from if_pos rfl,ih,if_neg (by omega),add_zero,if_pos (Nat.le_refl _)]
    · rw [normalize,show mono s c (b+1)=0 from if_neg (Ne.symm e),mul_zero,Czero,zero_mul,zero_add,ih]
      by_cases le : s≤b <;> simp [le,show (s≤b+1)↔s≤b by omega]

private theorem norm_den {q W j B : Nat} (w s : Nat) (c : Series K) (hs : s+w≤B)
    (hB : (q-1)*(s+w)≤q*W) :
    normalize q W j (denRows w s c) B=
    C (X ((q*W-(q-1)*(s+w))*count q j)*c)*seriesPow Z s*
      seriesPow (C (X ((q-1)*count q j))-Z) w := by
  induction w generalizing s with
  | zero =>
    change normalize q W j (mono s c) B=_
    rw [norm_mono,if_pos (by omega),Nat.add_zero,seriesPow,mul_one]
  | succ w ih =>
    change normalize q W j (fun i=>denRows w s c i-denRows w (s+1) c i) B=_
    have a : (q-1)*(s+(w+1))=(q-1)*(s+w)+(q-1) := by rw [←Nat.add_assoc,Nat.mul_succ]
    have b : s+1+w=s+(w+1) := by omega
    have z : q*W-(q-1)*(s+w)=(q-1)+(q*W-(q-1)*(s+(w+1))) := by omega
    rw [norm_sub,ih s (by omega) (by omega),ih (s+1) (by omega) (by rwa [b]),b,z,Nat.add_mul,
        X_add,show seriesPow (Z:Bi K) (s+1)=Z*seriesPow Z s from rfl,
        show seriesPow (C (X (K:=K) ((q-1)*count q j))-Z) (w+1)=_*seriesPow _ w from rfl]
    simp only [mul_assoc,Cmul]
    let H := C (X ((q*W-(q-1)*(s+(w+1)))*count q j)*c)*seriesPow Z s*
      seriesPow (C (X ((q-1)*count q j))-Z) w
    let T : Bi K := C (X ((q-1)*count q j))
    calc
      _ = T*H-Z*H := by dsimp [H,T]; simp only [Cmul]; congr 1 <;> ac_rfl
      _ = (T-Z)*H := (sub_mul ..).symm
      _ = _ := by dsimp [H,T]; simp only [Cmul]; ac_rfl

theorem normalized_generator {q w k j B : Nat} (hq : 1<q) (hs : (q-1)*k≤w) (hb : k+w≤B) (c : Series K) :
    normalize q w j (generator q w k c) B=residual q w j [(k,c)] := by
  have e (v : Nat) : q*v=(q-1)*v+v := by
    have h:=Nat.add_mul (q-1) 1 v
    rwa [show q-1+1=q by omega,Nat.one_mul] at h
  have hB : (q-1)*(k+w)≤q*w := by rw [Nat.mul_add,e w]; omega
  have tk : q*k≤B := by rw [e k]; omega
  have g : q*w-(q-1)*(k+w)=w-(q-1)*k := by rw [Nat.mul_add,e w]; omega
  have l : q*w-(q-1)*(q*k)=q*(w-(q-1)*k) := by rw [Nat.mul_sub]; congr 1; ac_rfl
  have exp : q*(w-(q-1)*k)*count q j+(w-(q-1)*k)=(w-(q-1)*k)*count q (j+1) := by rw [count,Nat.mul_add,Nat.mul_one]; ac_rfl
  change normalize q w j (fun i=>mono (q*k) (X (w-(q-1)*k)*c) i-denRows w k c i) B=_
  rw [norm_sub,norm_mono,if_pos tk,norm_den _ _ _ hb hB,g,l,←mul_assoc,←X_add,exp]
  simp only [residual,shiftTaylor,taylor,add_zero]
  congr 1
  unfold multiplier; ac_rfl

theorem norm_zero (q w j B : Nat) : normalize (K:=K) q w j (fun _=>0) B=0 := by
  induction B with
  | zero => rw [normalize,mul_zero,Czero]
  | succ B ih => rw [normalize,mul_zero,Czero,zero_mul,ih,zero_add]

theorem norm_congr {F G : Rows K} (q w j B : Nat) (h : ∀ i, i≤B → F i=G i) :
    normalize q w j F B=normalize q w j G B := by
  induction B with
  | zero => rw [normalize,normalize,h _ (by omega)]
  | succ B ih => rw [normalize,normalize,h _ (Nat.le_refl _),ih (fun i hi=>h i (by omega))]

theorem normalized_sum {q w j B : Nat} (hq : 1<q) (g : List (Nat×Series K))
    (hg : ∀ t∈g, (q-1)*t.1≤w ∧ t.1+w≤B) :
    normalize q w j (fun i=>sumGenerators q w i g) B=residual q w j g := by
  induction g with
  | nil =>
    change normalize q w j (fun _=>0) B=0-multiplier q w j*0
    rw [norm_zero,mul_zero,sub_eq_add_neg,add_neg]
  | cons t g ih =>
    obtain ⟨k,c⟩:=t
    obtain ⟨sub,le⟩:=hg (k,c) (List.mem_cons_self ..)
    change normalize q w j (fun i=>generator q w k c i+sumGenerators q w i g) B=_
    rw [norm_add,normalized_generator hq sub le,ih (fun t ht=>hg t (List.mem_cons_of_mem _ ht))]
    simp only [residual,shiftTaylor,taylor,add_zero,mul_add,mul_zero]
    apply add_cancel (c:=multiplier q w j*(C (X ((w-(q-1)*k)*count q j)*c)*seriesPow Z k)+multiplier q w j*taylor q w j g)
    rw [sub_plus]
    calc
      _ = ((C (X ((w-(q-1)*k)*count q (j+1))*c)*seriesPow Z (q*k)-multiplier q w j*(C (X ((w-(q-1)*k)*count q j)*c)*seriesPow Z k))+
          multiplier q w j*(C (X ((w-(q-1)*k)*count q j)*c)*seriesPow Z k))+
          ((shiftTaylor q w j g-multiplier q w j*taylor q w j g)+multiplier q w j*taylor q w j g) := by ac_rfl
      _ = _ := by rw [sub_plus,sub_plus]

/-- A weight-(q−1)k period identity produces a single polynomial gauge
whose normalized coboundary equals the given forcing at every Carlitz node. -/
theorem period_chart_lift {p q f k b m d a : Nat}
    (hp : 1<p) (hq : 1<q) (eq : q=p^f) (ch : HasCharacteristic p K)
    (hk : 0<k) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (D P : Series K) (hF : ∀ i, Bounded (F i) m)
    (hsupp : ∀ i, b<i → F i=0) (hD : Bounded D d) (hP : Bounded P a)
    (hb : b<q*k) (hrel : PeriodRelation q ((q-1)*k) b k F D P) :
    ∃ g : List (Nat×Series K), (∀ t∈g, (q-1)*t.1<(q-1)*k ∧ t.1+(q-1)*k<q*k ∧ ∃n, Bounded t.2 n) ∧
      ∀ j, normalize q ((q-1)*k) j (fun i=>D*F i) (q*k)=residual q ((q-1)*k) j ((k,P)::g) := by
  let w := (q-1)*k
  have fr:=Geometric.frobenius_of_characteristic hp ch hd
  obtain ⟨g,hg,eg⟩:=gauge_of_period_relation hq eq fr hk hOne hd F D P hF hsupp hD hP hb hrel
  have ew := Nat.add_mul 1 (q-1) k
  rw [Nat.one_mul,show 1+(q-1)=q by omega] at ew
  have ep : q*k=k+w := ew
  refine ⟨g,fun t ht=>?_,fun j=>?_⟩
  · obtain ⟨l,s,m⟩:=hg t ht
    exact ⟨s,by omega,m⟩
  · rw [←normalized_sum hq ((k,P)::g) (fun t ht=>by
      rcases List.mem_cons.mp ht with rfl|h
      · exact ⟨Nat.le_refl _,Nat.le_of_eq ep.symm⟩
      · exact ⟨Nat.le_of_lt (hg t h).2.1,Nat.le_trans (hg t h).1 (Nat.sub_le _ _)⟩)]
    apply norm_congr
    intro i hi
    change D*F i=generator q w k P i+sumGenerators q w i g
    by_cases e : i=q*k
    · subst i
      rw [hsupp _ hb,mul_zero,sum_support hq hg (by omega),add_zero,ep,critical_top hq eq fr]
    · have h:=eg i (by omega)
      change D*F i-generator q w k P i=sumGenerators q w i g at h
      rw [←h,add_comm,sub_plus]

/-- Root transport directly from a polynomial forcing and its analytic
period relation. The right-hand hypothesis concerns the explicit forcing
only; the proof constructs its gauge and works in both local coordinates. -/
theorem period_root_transport {p q f k b m d a depth : Nat}
    (hp : 1<p) (hq : 1<q) (eq : q=p^f) (ch : HasCharacteristic p K)
    (hk : 0<k) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (D P : Series K) (hF : ∀ i, Bounded (F i) m)
    (hsupp : ∀ i, b<i → F i=0) (hD : Bounded D d) (hP : Bounded P a)
    (hb : b<q*k) (hrel : PeriodRelation q ((q-1)*k) b k F D P) (pos : 0<depth)
    (hroot : ∀ j, j<depth → ∀r, q^j*r<(q-1)*k →
      (normalize q ((q-1)*k) j (fun i=>D*F i) (q*k)).coeff r=0) :
    ∃ g : List (Nat×Series K), (∀t∈g,(q-1)*t.1<(q-1)*k ∧ t.1+(q-1)*k<q*k ∧ ∃n, Bounded t.2 n) ∧
      (∀j,normalize q ((q-1)*k) j (fun i=>D*F i) (q*k)=residual q ((q-1)*k) j ((k,P)::g)) ∧
      ∀ r, q^depth*r<(q-1)*k → (taylor q ((q-1)*k) depth ((k,P)::g)).coeff r=0 := by
  obtain ⟨g,gs,all⟩:=period_chart_lift hp hq eq ch hk hOne hd F D P hF hsupp hD hP hb hrel
  exact ⟨g,gs,all,transport hp hq eq ch hd _ pos (fun j hj r hr => all j ▸ hroot j hj r hr)⟩

/-- The two-term polynomial forcing for an extension of a geometric
singleton, in the normalized coordinate Z=y/θ. -/
def binomialRows (M : Nat) : Rows K := fun i=>mono M (1:Series K) i-mono 0 1 i

theorem norm_scalar (q w j B : Nat) (F : Rows K) (D : Series K) :
    normalize q w j (fun i=>D*F i) B=C D*normalize q w j F B := by
  have e (n i : Nat) : C (X n*(D*F i))=C D*C (X n*F i) := by
    rw [←Cmul]; congr 1; ac_rfl
  induction B with
  | zero => exact e _ _
  | succ B ih => rw [normalize,e,ih,normalize,mul_add,mul_assoc]

theorem norm_binomial {q w j B M : Nat} (hb : M≤B) :
    normalize (K:=K) q w j (binomialRows M) B=
      C (X ((q*w-(q-1)*M)*count q j))*seriesPow Z M-C (X ((q*w)*count q j)) := by
  change normalize q w j (fun i=>mono M (1:Series K) i-mono 0 1 i) B=_
  rw [norm_sub,norm_mono,if_pos hb,mul_one,norm_mono,if_pos (Nat.zero_le _),
    Nat.mul_zero,Nat.sub_zero,mul_one,seriesPow,mul_one]

/-- An actual Eulerian double produces a gauge whose Taylor polynomial at
the first positive node vanishes in degrees r with q*r < total weight.
All predecessor root assumptions in transport are discharged. -/
theorem double_root_transport (A : Alphabet K) {p f a i : Nat} (hp : FieldMoments.PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (ha : 0<a)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (hE : Geometric.Eulerian K A.elems.length [a,(A.elems.length-1)*p^i]) :
    let q:=A.elems.length
    let h:=p^i
    let w:=a+(q-1)*h
    ∃ (k : Nat) (D P : Series K) (g : List (Nat×Series K)), w=(q-1)*k ∧ D.coeff 0=1 ∧
      (∀t∈g,(q-1)*t.1<w ∧ t.1+w<q*k ∧ ∃m, Bounded t.2 m) ∧
      (∀j, normalize q w j (fun s=>D*(binomialRows (q*h) s)) (q*k)=residual q w j ((k,P)::g)) ∧
      ∀r, q*r<w → (taylor q w 1 ((k,P)::g)).coeff r=0 := by
  intro q h w
  let c := (q-1)*h
  let M := q*h
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  have fr := Geometric.frobenius_of_characteristic hp.1 ch hd
  obtain ⟨k,wt⟩:=hE.1
  have ew : w=(q-1)*k := by simpa using wt
  have hp0 : 0<h := Nat.pow_pos (by have:=hp.1; omega)
  have e0 : 0<q-1 := by dsimp [q]; omega
  have kpos : 0<k := by
    by_cases z : k=0
    · rw [z,Nat.mul_zero] at ew; dsimp [w] at ew; omega
    · omega
  have small : M<q*k := by
    apply Nat.mul_lt_mul_of_pos_left _ (by dsimp [q]; omega)
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    dsimp only [w] at ew; omega
  have cf : 0<c := Nat.mul_pos e0 hp0
  have cB:=Jets.bin_bounds (K:=K) cf
  let F := binomialRows (K:=K) M
  have supp (n : Nat) (hn : M<n) : F n=0 := by
    change (if n=M then (1:Series K) else 0)-(if n=0 then 1 else 0)=0
    rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]
  have bound (n : Nat) : Bounded (F n) 0 := by
    have e (t : Nat) : Bounded (mono t (1:Series K) n) 0 := by
      by_cases et : n=t
      · rw [mono,if_pos et]; exact bounded_X 0
      · rw [mono,if_neg et]; intro _ _; rfl
    intro j hj
    change (mono M (1:Series K) n).coeff j-(mono 0 (1:Series K) n).coeff j=0
    rw [e M j hj,e 0 j hj,sub_eq_add_neg,add_neg]
  have step (n : Nat) : term q ((q-1)*k) M n F=(1-X c)*(degreeFactor q n a*cutoff (degreeFactor q) n [c]) := by
    rw [←ew]; exact Jets.two_row_term hq eq fr a i n
  obtain ⟨D,P,⟨d,bD⟩,⟨s,bP⟩,D0,_,rel⟩ := Jets.strict_period hq ha hOne hd F (1-X c) ⟨_,cB.1⟩ cB.2 wt step hE
  have a_le : a≤h := Jets.double_first_bound A hp hq eq ha hOne hd hE
  have le : w≤M := by
    have em:=Nat.add_mul (q-1) 1 h; rw [show q-1+1=q by dsimp [q]; omega,Nat.one_mul] at em
    dsimp [w,M]; omega
  have qh : M=p^(f+i) := by dsimp [M,h,q]; rw [Nat.pow_add,eq]
  have pred (j : Nat) (hj : j<1) (r : Nat) (hr : q^j*r<(q-1)*k) :
      (normalize q ((q-1)*k) j (fun s=>D*F s) (q*k)).coeff r=0 := by
    have e : j=0 := by omega
    subst j
    rw [norm_scalar,norm_binomial (Nat.le_of_lt small),count,Nat.mul_zero,Nat.mul_zero,
        show C (X (K:=K) 0)=(1:Bi K) from rfl,one_mulS,qh,
        FieldFrobenius.series_pow_add_prime_power hp.1 (char_series ch) (dom_series hd),pow_one,X_pow,Nat.mul_one]
    rw [show (1+X (K:=Series K) (p^(f+i)))-1=X (p^(f+i)) by
      rw [sub_eq_add_neg,add_comm (1:Bi K),add_assoc,add_neg,add_zero],←qh,mul_comm,Xcoeff,if_neg (by simp only [Nat.pow_zero,Nat.one_mul] at hr; omega)]
  obtain ⟨g,gs,all,root⟩:=period_root_transport hp.1 hq eq ch kpos hOne hd F D P bound supp bD bP small rel
      (by decide : 0<1) pred
  refine ⟨k,D,P,g,ew,D0,?_,?_,?_⟩
  · rwa [ew]
  · rwa [ew]
  · simpa only [ew,Nat.pow_one] using root

end MZV.Carlitz.Analytic.Multiplicity
