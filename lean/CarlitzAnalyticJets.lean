import CarlitzAnalyticKernel
import CarlitzSubspaceNorm
import ThakurTerminal

/-! The first chart of the polynomial Carlitz gauge, obtained by first
reducing the coefficients at x=0 and then substituting Z=1+Y. -/

namespace MZV.Carlitz.Analytic.Jets
open Thakur CutoffRing Kernel FiniteFieldAverage

variable {K : Type u} [CutoffRing K]

local instance : Std.Associative (fun a b : Series K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Series K => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a+b) := ⟨add_comm⟩

private abbrev Z : Series K := 1+X 1
private def ct (F : Series K) := CarlitzSubspace.constants.cast (F.coeff 0)
private theorem ct_zero : ct (0:Series K)=0 := CarlitzSubspace.constants.zero
private theorem ct_one : ct (1:Series K)=1 := CarlitzSubspace.constants.one
private theorem ct_add (F G : Series K) : ct (F+G)=ct F+ct G :=
  CarlitzSubspace.constants.add _ _
private theorem ct_sub (F G : Series K) : ct (F-G)=ct F-ct G := by
  change CarlitzSubspace.constants.cast (F.coeff 0-G.coeff 0)=_
  rw [sub_eq_add_neg,CarlitzSubspace.constants.add,CarlitzSubspace.constants.neg,sub_eq_add_neg]
  rfl

/-- Reduce coefficients at x=0 and evaluate at Z=1+Y. -/
def ev (F : Rows K) : Nat → Series K
  | 0 => ct (F 0)
  | b+1 => seriesPow Z (b+1)*ct (F (b+1))+ev F b

theorem ev_add (F G : Rows K) (b : Nat) : ev (fun i => F i+G i) b=ev F b+ev G b := by
  induction b with
  | zero => exact ct_add .. 
  | succ b ih => simp only [ev,ct_add,mul_add,ih]; ac_rfl

private theorem ev_sub (F G : Rows K) (b : Nat) : ev (fun i => F i-G i) b=ev F b-ev G b := by
  induction b with
  | zero => exact ct_sub .. 
  | succ b ih =>
    change (seriesPow Z (b+1)*ct (F (b+1)-G (b+1))+ev (fun i => F i-G i) b)=_
    rw [ct_sub,mul_sub,ih,ev,ev]
    simp only [sub_eq_add_neg]
    rw [show ∀ a b : Series K, -(a+b)= -a+ -b by
      intro a b; symm; apply neg_unique
      calc
        _ = (a+ -a)+(b+ -b) := by ac_rfl
        _ = _ := by rw [add_neg,add_neg,add_zero]]
    ac_rfl

private theorem ev_congr {F G : Rows K} (b : Nat) (h : ∀ i, i≤b → F i=G i) : ev F b=ev G b := by
  induction b with
  | zero => exact congrArg ct (h _ (by omega))
  | succ b ih => rw [ev,ev,h _ (Nat.le_refl _),ih (fun i h' => h i (by omega))]

private def mono (k : Nat) (c : Series K) : Rows K := fun i => if i=k then c else 0

private theorem ev_mono (b k : Nat) (c : Series K) :
    ev (mono k c) b=if k≤b then seriesPow Z k*ct c else 0 := by
  induction b with
  | zero =>
    by_cases h : k=0
    · subst k; simp only [ev,mono,if_pos rfl,Nat.le_refl,if_true,seriesPow,one_mulS]
    · simp only [ev,mono,if_neg (Ne.symm h),ct_zero,if_neg (by omega : ¬k≤0)]
  | succ b ih =>
    by_cases h : k=b+1
    · subst k; simp only [ev,mono,if_pos rfl,ih,if_neg (by omega : ¬b+1≤b),add_zero,Nat.le_refl,if_true]
    · rw [ev,show mono k c (b+1)=0 from if_neg (Ne.symm h),ct_zero,mul_zero,zero_add,ih]
      by_cases e : k≤b <;> simp [e,show (k≤b+1) ↔ k≤b by omega]

private theorem ev_den (w k b : Nat) (c : Series K) (hb : w+k≤b) :
    ev (denRows w k c) b=seriesPow (1-Z) w*(seriesPow Z k*ct c) := by
  induction w generalizing k with
  | zero =>
    change ev (mono k c) b=1*_
    rw [ev_mono,if_pos (by omega),one_mulS]
  | succ w ih =>
    change ev (fun i => denRows w k c i-denRows w (k+1) c i) b=_
    rw [ev_sub,ih k (by omega),ih (k+1) (by omega),seriesPow,seriesPow,sub_mul,one_mulS]
    change _ = (seriesPow (1-Z) w-Z*seriesPow (1-Z) w)*(seriesPow Z k*ct c)
    rw [sub_mul]
    congr 1
    ac_rfl

private theorem ev_gen {q w k b : Nat} (c : Series K) (hk : q*k≤b) (hb : w+k≤b) :
    ev (generator q w k c) b=
      seriesPow Z (q*k)*ct (X (w-(q-1)*k)*c) - seriesPow (1-Z) w*(seriesPow Z k*ct c) := by
  change ev (fun i => mono (q*k) (X (w-(q-1)*k)*c) i-denRows w k c i) b=_
  rw [ev_sub,ev_mono,if_pos hk,ev_den _ _ _ _ hb]

private theorem ct_shift {e : Nat} (he : 0<e) (c : Series K) : ct (X e*c)=0 := by
  unfold ct
  rw [Xcoeff,if_neg (by omega),CarlitzSubspace.constants.zero]

private theorem ev_all_zero (b : Nat) : ev (K:=K) (fun _ => 0) b=0 := by
  induction b with
  | zero => exact ct_zero
  | succ b ih => rw [ev,ct_zero,mul_zero,ih,add_zero]

/-- Specializing a subcritical gauge at x=0 gives a multiple of
(1−Z)^w after substituting Z=1+Y. -/
private theorem ev_subcritical {q w b B : Nat} (hq : 1<q) (bB : b≤B)
    (g : List (Nat×Series K))
    (hg : ∀ t∈g, t.1+w≤b ∧ (q-1)*t.1<w ∧ ∃m, Bounded t.2 m) :
    ∃ U : Series K, ev (fun i => sumGenerators q w i g) B=seriesPow (1-Z) w*U := by
  induction g with
  | nil => exact ⟨0,(ev_all_zero B).trans (mul_zero _).symm⟩
  | cons t gs ih =>
    obtain ⟨k,c⟩:=t
    obtain ⟨hb,hk,_⟩ := hg (k,c) (List.mem_cons_self ..)
    change k+w≤b at hb
    change (q-1)*k<w at hk
    obtain ⟨V,hV⟩:=ih (fun t ht =>hg t (List.mem_cons_of_mem _ ht))
    have eq := Nat.add_mul 1 (q-1) k
    rw [show 1+(q-1)=q by omega,Nat.one_mul] at eq
    refine ⟨-(seriesPow Z k*ct c)+V,?_⟩
    change ev (fun i => generator q w k c i+sumGenerators q w i gs) B=_
    rw [ev_add,ev_gen c (by omega) (by omega),ct_shift (by omega),mul_zero,
        hV,sub_eq_add_neg,zero_add,mul_add,mul_neg]

/-- The specialized critical monomial minus the reduced forcing is
divisible by Y^w on the first chart. -/
theorem first_chart {p q f k b m d a : Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (hk : 0<k) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (D P : Series K) (hF : ∀ i, Bounded (F i) m)
    (hsupp : ∀ i, b<i → F i=0) (hD : Bounded D d) (hP : Bounded P a)
    (hb : b<q*k) (hrel : PeriodRelation q ((q-1)*k) b k F D P) :
    ∃ V : Series K, seriesPow (1+X 1) (q*k)*monomial 0 (P.coeff 0)-
      ev (fun i => D*F i) (q*k)=X ((q-1)*k)*V := by
  let w := (q-1)*k
  let R : Rows K := fun i => D*F i-generator q w k P i
  obtain ⟨g,hg,he⟩ := gauge_of_period_relation hq eq fr hk hOne hd F D P hF hsupp hD hP hb hrel
  have ew := Nat.add_mul 1 (q-1) k
  rw [Nat.one_mul,show 1+(q-1)=q by omega] at ew
  have ew' : q*k=k+w := ew
  have top := critical_top (k:=k) hq eq fr P
  change generator q w k P (k+w)=0 at top
  have ee : ∀ i, i≤q*k → R i=sumGenerators q w i g := by
    intro i hi
    by_cases e : i=q*k
    · subst i
      rw [sum_support hq hg (by omega)]
      change D*F _-generator q w k P _=_
      rw [hsupp _ hb,mul_zero,ew',top,sub_eq_add_neg,add_neg]
    · exact he i (by omega)
  have ech := ev_congr (q*k) ee
  obtain ⟨V,hV⟩:=ev_subcritical hq (Nat.sub_le (q*k) 1) g hg
  change ev (fun i => D*F i-generator q w k P i) (q*k)=_ at ech
  rw [ev_sub,ev_gen P (Nat.le_refl _) (by omega),hV] at ech
  have ex : w-(q-1)*k=0 := Nat.sub_self _
  rw [ex,show X (K:=K) 0=1 from rfl,one_mulS] at ech
  have e1 := congrArg (fun s : Series K => s+(seriesPow Z (q*k)*ct P-seriesPow (1-Z) w*(seriesPow Z k*ct P))) ech
  dsimp only at e1
  rw [sub_plus] at e1
  change ∃ V : Series K, seriesPow Z (q*k)*ct P-ev (fun i => D*F i) (q*k)=X w*V
  let U := seriesPow Z k*ct P-V
  have e2 : seriesPow Z (q*k)*ct P-ev (fun i => D*F i) (q*k)=seriesPow (1-Z) w*U := by
    rw [e1]
    apply add_cancel (c:=seriesPow (1-Z) w*V+(seriesPow Z (q*k)*ct P-seriesPow (1-Z) w*(seriesPow Z k*ct P)))
    rw [sub_plus,show seriesPow (1-Z) w*U=seriesPow (1-Z) w*(seriesPow Z k*ct P)-seriesPow (1-Z) w*V by exact mul_sub ..]
    rw [←add_assoc,sub_plus,add_comm,sub_plus]
  have dz : (1-Z:Series K)= -X 1 := by
    apply add_cancel (c:=Z); rw [sub_plus]; unfold Z
    rw [add_comm (1:Series K),←add_assoc,left_neg,zero_add]
  have dx : (-1:Series K)*X 1= -X 1 := by rw [neg_mul,one_mulS]
  rw [dz,←dx,pow_product,show seriesPow (X (K:=K) 1) w=X w by rw [X_pow,Nat.mul_one]] at e2
  exact ⟨seriesPow (-1) w*U,e2.trans (by ac_rfl)⟩

private theorem pow_constant (U : Series K) (hU : U.coeff 0=1) (k : Nat) :
    (seriesPow U k).coeff 0=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seriesPow,mul_constant,hU,ih,mul_one]

theorem coefficient_mul_agree (D F G : Series K) (j : Nat)
    (h : ∀ i, i≤j → F.coeff i=G.coeff i) : (D*F).coeff j=(D*G).coeff j := by
  change sumBelow (K:=K) (j+1) (fun i => D.coeff i.val*F.coeff (j-i.val)) =
    sumBelow (j+1) (fun i => D.coeff i.val*G.coeff (j-i.val))
  apply congrArg (sumBelow (K:=K) (j+1)); funext i
  change D.coeff i.val*F.coeff (j-i.val)=D.coeff i.val*G.coeff (j-i.val)
  rw [h _ (by omega)]

private theorem single_term (q w n : Nat) :
    term q w 0 n (mono 0 (1:Series K))=degreeFactor q n w := by
  change seriesPow (unit q n) w*(X (w*ellDegree q n-0*(q^n-1))*1)=_
  rw [Nat.zero_mul,Nat.sub_zero,mul_one,degreeFactor_split,mul_comm]

private theorem singleton_constant (q w : Nat) : (li (K:=K) q [w]).coeff 0=1 := by
  change (0+degreeFactor (K:=K) q 0 w*1).coeff 0=1
  rw [zero_add,mul_one,degreeFactor,invEll,pow_one]
  rfl

theorem bin_bounds {e : Nat} (he : 0<e) :
    Bounded (1-X (K:=K) e) e ∧ ((1:Series K)-X e).coeff 0=1 := by
  constructor
  · intro n h
    change (if n=0 then (1:K) else 0)-(if n=e then 1 else 0)=0
    rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]
  · change 1-(if 0=e then (1:K) else 0)=1
    rw [if_neg (by omega),sub_eq_add_neg,neg_zero,add_zero]

theorem singleton_jet {p q f k : Nat} (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (hk : 0<k) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (hE : Geometric.Eulerian K q [(q-1)*k]) :
    ∃ V : Series K, seriesPow (1+X 1) (q*k)-1=X ((q-1)*k)*V := by
  let w := (q-1)*k
  let B : Series K := 1-X (q-1)
  obtain ⟨_,D,P,d,a,hD,hP,D0,hh⟩ := hE
  change D*li q [w]=P*seriesPow (li q [q-1]) (((q-1)*k)/(q-1)) at hh
  rw [Nat.mul_div_cancel_left k (by omega)] at hh
  have he : 0<q-1 := by omega
  have hw : 0<w := Nat.mul_pos he hk
  have hqp : 0<q*k := Nat.mul_pos (by omega) hk
  have pow0 := pow_constant _ (singleton_constant (K:=K) q (q-1)) k
  have hP0 := congrArg (fun s : Series K => s.coeff 0) hh
  dsimp only at hP0
  rw [mul_constant,D0,singleton_constant,mul_one,mul_constant,pow0,mul_one] at hP0
  have hbin:=bin_bounds (K:=K) he
  let D' := D*seriesPow B k
  have hD' : Bounded D' (d+k*(q-1)) := bounded_mul hD (bounded_pow hbin.1 k)
  have hD'0 : D'.coeff 0=1 := by rw [show D'=D*seriesPow B k from rfl,mul_constant,D0,
                      pow_constant _ hbin.2,mul_one]
  let F := mono 0 (1:Series K)
  have hF (i : Nat) : Bounded (F i) 0 := by
    by_cases e : i=0
    · subst i; exact bounded_X (K:=K) 0
    · change Bounded (if i=0 then (1:Series K) else 0) 0
      rw [if_neg e]; intro n hn; rfl
  have hs (i : Nat) (hi : 0<i) : F i=0 := if_neg (by omega)
  have hrel : PeriodRelation q w 0 k F D' P := by
    intro j; refine ⟨j+1,fun N hn => ?_⟩
    have e (n : Nat) : term q w 0 n F=degreeFactor q n w*cutoff (degreeFactor q) n [] := by
      rw [single_term,cutoff,mul_one]
    simp only [e]
    change (D'*cutoff (degreeFactor q) N [w]).coeff j=_
    rw [coefficient_mul_agree D' _ (li q [w]) j
        (fun i hi => li_coefficient_stable (by omega) hOne hd [] hw (by omega))]
    apply congrArg (fun s : Series K => s.coeff j)
    change (D*seriesPow B k)*li q [w]=seriesPow (B*li q [q-1]) k*P
    rw [pow_product]
    calc
      _ = (D*li q [w])*seriesPow B k := by ac_rfl
      _ = _ := by rw [hh]; ac_rfl
  obtain ⟨V,hV⟩:=first_chart hq eq fr hk hOne hd F D' P hF hs hD' hP hqp hrel
  have me (i : Nat) : D'*F i=mono 0 D' i := by
    by_cases h : i=0
    · subst i; exact mul_one D'
    · change D'*(if i=0 then (1:Series K) else 0)=(if i=0 then D' else 0)
      rw [if_neg h,if_neg h,mul_zero]
  simp only [me,ev_mono,if_pos (Nat.zero_le _),seriesPow,one_mulS] at hV
  have dct : ct D'=1 := by unfold ct; rw [hD'0,CarlitzSubspace.constants.one]
  rw [←hP0,show monomial 0 (1:K)=(1:Series K) from rfl,mul_one,dct] at hV
  exact ⟨V,hV⟩

open PacketCoefficients

private theorem exact_power {p s : Nat} (hp : 1<p) (hs : 0<s) :
    ∃ j u, 0<u ∧ ¬p∣u ∧ s=p^j*u := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : p∣s
    · obtain ⟨t,et⟩:=h
      have pt : 0<t := by
        by_cases z : t=0
        · simp_all
        · omega
      have lt : t<s := by rw [et]; simpa using Nat.mul_lt_mul_of_pos_right hp pt
      obtain ⟨j,u,hu,nd,e⟩ := ih t lt pt
      exact ⟨j+1,u,hu,nd,by rw [et,e,Nat.pow_succ',Nat.mul_assoc]⟩
    · exact ⟨0,s,hs,h,by simp⟩

private theorem nat_add (a b : Nat) : natScalar (K:=K) (a+b)=natScalar a+natScalar b := by
  induction b with
  | zero => simp [natScalar,add_zero]
  | succ b ih => rw [Nat.add_succ,natScalar,ih,natScalar,add_assoc]

theorem nat_mul (a b : Nat) : natScalar (K:=K) (a*b)=natScalar a*natScalar b := by
  induction b with
  | zero => simp [natScalar,mul_zero]
  | succ b ih => rw [Nat.mul_succ,nat_add,ih,natScalar,mul_add,mul_one]

theorem scalar_nz {p u : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (h : ¬p∣u) :
    natScalar (K:=K) u≠0 := by
  have nz : u%p≠0 := fun z => h (Nat.dvd_of_mod_eq_zero z)
  have e := congrArg (natScalar (K:=K)) (Nat.mod_add_div u p)
  rw [nat_add,nat_mul,ch.vanishes,zero_mul,add_zero] at e
  rw [←e]
  exact ch.lower _ (by omega) (Nat.mod_lt _ (by omega))

private theorem pow_iter (U : Series K) (a b : Nat) :
    seriesPow U (a*b)=seriesPow (seriesPow U a) b := by
  induction b with
  | zero => simp [seriesPow]
  | succ b ih => rw [Nat.mul_succ,pow_sum,ih,seriesPow,mul_comm]

private theorem first_binom {t : Nat} (ht : 0<t) (u : Nat) :
    (seriesPow (1+X (K:=K) t) u).coeff t=natScalar u := by
  have h0 : ((1:Series K)+X t).coeff 0=1 := by
    change 1+(if 0=t then (1:K) else 0)=1
    rw [if_neg (by omega),add_zero]
  induction u with
  | zero =>
    change (if t=0 then (1:K) else 0)=0; rw [if_neg (by omega)]
  | succ u ih =>
    rw [seriesPow,add_mul,one_mulS]
    change (seriesPow (1+X (K:=K) t) u).coeff t+(X t*seriesPow (1+X (K:=K) t) u).coeff t=_
    rw [ih,Xcoeff,if_pos (Nat.le_refl _),Nat.sub_self,pow_constant _ h0]
    rfl

/-- The multiplicity of (1+Y)^(p^n*u)−1 at Y=0 is at most p^n when
u is prime to p. This formulation extracts only the bound needed by the
Carlitz chart. -/
theorem root_bound {p n u w : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (hn : ¬p∣u)
    (h : ∃ V : Series K, seriesPow (1+X 1) ((p^n)*u)-1=X w*V) : w≤p^n := by
  obtain ⟨V,hV⟩:=h
  have ht : 0<p^n := Nat.pow_pos (by omega)
  rw [pow_iter,FieldFrobenius.series_pow_add_prime_power hp ch hd,pow_one,X_pow,Nat.mul_one] at hV
  by_cases le : w≤p^n
  · exact le
  · exfalso
    have e := congrArg (fun s : Series K => s.coeff (p^n)) hV
    change (seriesPow (1+X (p^n)) u).coeff (p^n)-(if p^n=0 then 1 else 0)=(X w*V).coeff (p^n) at e
    rw [first_binom ht,if_neg (by omega),sub_eq_add_neg,neg_zero,add_zero,Xcoeff,if_neg le] at e
    exact scalar_nz hp ch hn e

/-- Complete depth-one Eulerian classification for the actual strict unit
values over every finite field of prime-power order. -/
theorem singleton_eulerian_iff (A : Alphabet K) {p f s : Nat}
    (hp : FieldMoments.PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (hs : 0<s) :
    Geometric.Eulerian K A.elems.length [s] ↔ ∃ j, s=(A.elems.length-1)*p^j := by
  let q := A.elems.length
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  have fr := Geometric.frobenius_of_characteristic hp.1 ch hd
  constructor
  · intro H
    have dv : q-1∣s := by simpa using H.1
    obtain ⟨k,ek⟩ := dv
    have hk : 0<k := by
      by_cases z : k=0
      · simp_all
      · omega
    have more : Geometric.Eulerian K q [(q-1)*k] := ek ▸ H
    obtain ⟨j,u,hu,nu,ku⟩:=exact_power hp.1 hk
    have ej : q*k=(p^(f+j))*u := by rw [show q=p^f from eq,ku,Nat.pow_add,Nat.mul_assoc]
    have jet := singleton_jet hq eq fr hk hOne hd more
    change ∃ V : Series K, seriesPow (1+X 1) (q*k)-1=X ((q-1)*k)*V at jet
    rw [ej] at jet
    have limit := root_bound hp.1 ch hd nu jet
    rw [Nat.pow_add,←eq,ku] at limit
    have pj : 0<p^j := Nat.pow_pos (by have :=hp.1; omega)
    have hscale : (q-1)*u≤q := by
      apply Nat.le_of_mul_le_mul_left (c:=p^j) _ pj
      change (q-1)*(p^j*u)≤q*p^j at limit
      calc
        _ = (q-1)*(p^j*u) := by ac_rfl
        _ ≤ q*p^j := limit
        _ = _ := by ac_rfl
    have one : u=1 := by
      by_cases e : u=1
      · exact e
      · have z := Nat.mul_le_mul_left (q-1) (show 2≤u by omega)
        have q2 : q=2 := by omega
        rw [q2] at hscale; simp only [Nat.reduceSub,Nat.one_mul] at hscale
        have u2 : u=2 := by omega
        have dpq : p∣q := by
          cases f with
          | zero => simp_all [q]
          | succ f => rw [show q=p^(f+1) from eq,Nat.pow_succ]; exact Nat.dvd_mul_left .. 
        exact False.elim (nu (by rwa [u2,←q2]))
    exact ⟨j,by rw [ek,ku,one,Nat.mul_one]⟩
  · rintro ⟨j,rfl⟩
    exact Geometric.ordinary_euler hp.1 hq eq fr hOne hd j 0

/-- The depth-one numerical input, in the exact form used by the depth
induction for Eulerian word classification. -/
theorem singleton_degree_bound (A : Alphabet K) {p f s : Nat}
    (hp : FieldMoments.PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (hs : 0<s)
    (h : Geometric.Eulerian K A.elems.length [s]) :
    ∃ j, A.elems.length-1∣s ∧ p^j∣s ∧ ¬p^(j+1)∣s ∧ s≤A.elems.length*p^j := by
  obtain ⟨j,ej⟩ := (singleton_eulerian_iff A hp hq eq hOne hd hs).mp h
  let q := A.elems.length
  have dp : p∣q := by
    cases f with
    | zero => simp_all
    | succ f => rw [show q=p^(f+1) from eq,Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have nd : ¬p∣q-1 := by
    intro bad
    have d := Nat.dvd_sub dp bad
    have one : q-(q-1)=1 := by dsimp [q]; omega
    rw [one] at d
    have := Nat.dvd_one.mp d
    have := hp.1; omega
  have pj : 0<p^j := Nat.pow_pos (by have :=hp.1; omega)
  rw [ej]
  refine ⟨j,Nat.dvd_mul_right ..,Nat.dvd_mul_left ..,?_,Nat.mul_le_mul_right _ (by omega)⟩
  intro bad
  rw [Nat.pow_succ,Nat.mul_comm (A.elems.length-1) (p^j)] at bad
  exact nd (Nat.dvd_of_mul_dvd_mul_left pj bad)

private theorem ds_mul (C : Series K) (F : Nat → Series K) (n : Nat) :
    degreeSum (fun i => C*F i) n=C*degreeSum F n := by
  induction n with
  | zero => exact (mul_zero C).symm
  | succ n ih => rw [degreeSum,ih,degreeSum,mul_add]

private theorem ev_ct_congr {F G : Rows K} (b : Nat) (h : ∀ i, i≤b → ct (F i)=ct (G i)) :
    ev F b=ev G b := by
  induction b with
  | zero => exact h _ (by omega)
  | succ b ih => rw [ev,ev,h _ (Nat.le_refl _),ih (fun i hi => h i (by omega))]

/-- Strict extensions of positive depth have zero constant term. An actual
polynomial for the strict finite cutoff therefore specializes on the first
chart to a multiple of Y^w whenever the extension is Eulerian. -/
theorem strict_extension_chart {p q f k b m u a c : Nat} {E : List Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (hk : 0<k) (ha : 0<a) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (U : Series K) (hF : ∀ i, Bounded (F i) m)
    (hsupp : ∀ i, b<i → F i=0) (hU : Bounded U u) (hb : b<q*k)
    (wt : (a::c::E).sum=(q-1)*k)
    (hterm : ∀ n, term q ((q-1)*k) b n F=U*(degreeFactor q n a*cutoff (degreeFactor q) n (c::E)))
    (hE : Geometric.Eulerian K q (a::c::E)) :
    ∃ V : Series K, ev F (q*k)=X ((q-1)*k)*V := by
  obtain ⟨_,D,P,d,t,hdD,hP,D0,hh⟩:=hE
  change D*li q (a::c::E)=P*seriesPow (li q [q-1]) ((a::c::E).sum/(q-1)) at hh
  rw [wt,Nat.mul_div_cancel_left _ (by omega)] at hh
  have hzero : (li (K:=K) q (a::c::E)).coeff 0=0 := by
    change (cutoff (degreeFactor q) 1 (a::c::E)).coeff 0=0
    rw [cutoff_eq_zero_of_lt_length _ _ _ (by simp)]; rfl
  have hh0 := congrArg (fun s : Series K => s.coeff 0) hh
  dsimp only at hh0
  rw [mul_constant,hzero,mul_zero,mul_constant,pow_constant _ (singleton_constant q _) k,mul_one] at hh0
  let B : Series K := 1-X (q-1)
  let D' := D*seriesPow B k
  have hbin:=bin_bounds (K:=K) (show 0<q-1 by omega)
  have hD' : Bounded D' (d+k*(q-1)) := bounded_mul hdD (bounded_pow hbin.1 k)
  have hD0 : D'.coeff 0=1 := by change (D*seriesPow B k).coeff 0=_; rw [mul_constant,D0,pow_constant _ hbin.2,mul_one]
  have hrel : PeriodRelation q ((q-1)*k) b k F D' (U*P) := by
    intro j; refine ⟨j+1,fun N hn => ?_⟩
    simp only [hterm,ds_mul]
    change (D'*(U*cutoff (degreeFactor q) N (a::c::E))).coeff j=_
    rw [←mul_assoc,coefficient_mul_agree _ _ (li q (a::c::E)) j
        (fun i hi => li_coefficient_stable (by omega) hOne hd (c::E) ha (by omega))]
    apply congrArg (fun s : Series K => s.coeff j)
    change ((D*seriesPow B k)*U)*li q (a::c::E)=seriesPow (B*li q [q-1]) k*(U*P)
    rw [pow_product]
    calc
      _ = (D*li q (a::c::E))*(seriesPow B k*U) := by ac_rfl
      _ = _ := by rw [hh]; ac_rfl
  obtain ⟨V,h⟩:=first_chart hq eq fr hk hOne hd F D' (U*P) hF hsupp hD' (bounded_mul hU hP) hb hrel
  have ee : ev (fun i => D'*F i) (q*k)=ev F (q*k) := by
    apply ev_ct_congr
    intro i _; unfold ct
    rw [mul_constant,hD0,FiniteFieldAverage.one_mul]
  rw [mul_constant,←hh0,mul_zero,show monomial 0 (0:K)=0 from CarlitzSubspace.constants.zero,mul_zero,ee,
      sub_eq_add_neg,zero_add] at h
  exact ⟨-V,by rw [mul_neg,←h,negneg]⟩

private theorem single_cut {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (i n : Nat) : let h:=p^i
    (1-X ((q-1)*h))*cutoff (degreeFactor (K:=K) q) n [(q-1)*h]=
      (1-X (((q-1)*h)*ellDegree q n))*seriesPow (unit q n) ((q-1)*h) := by
  intro h
  have e := Geometric.geometric_cutoff hq eq fr i 1 n
  change ((1-X (q^1*h-h))*1)*cutoff (degreeFactor q) n [(q-1)*h]=
      (X (ellDegree q 0*((q-1)*h)+0)*((1-X (q^(n+1)*h-q^1*h))*1))*seriesPow (unit (K:=K) q n) (((q-1)*h)+0) at e
  have qq := Nat.add_mul (q-1) 1 h
  rw [show q-1+1=q by omega,Nat.one_mul] at qq
  have ex := congrArg (fun t : Nat => t*h) (ell_geom hq n)
  dsimp only at ex
  rw [Nat.add_mul,show (q-1)*ellDegree q n*h=(q-1)*h*ellDegree q n by ac_rfl] at ex
  simpa only [Nat.pow_one,ellDegree,Nat.zero_mul,Nat.zero_add,Nat.add_zero,
    show q*h-h=(q-1)*h by omega,show q^(n+1)*h-q*h=(q-1)*h*ellDegree q n by omega,
    mul_one,show X (K:=K) 0=1 from rfl,one_mulS] using e

theorem two_row_term {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (a i n : Nat) : let h:=p^i
    let c:=(q-1)*h
    let M:=q*h
    term q (a+c) M n (fun j => mono M (1:Series K) j-mono 0 1 j)=
    (1-X c)*(degreeFactor q n a *cutoff (degreeFactor q) n [c]) := by
  intro h c M
  have pos : 0<q^n := Nat.pow_pos (by omega)
  have n1:=ell_geom hq n
  rw [Nat.pow_succ,Nat.mul_comm (q^n) q] at n1
  have e:=Nat.mul_add q (q^n-1) 1
  rw [show q^n-1+1=q^n by omega,Nat.mul_one] at e
  have esc : M*(q^n-1)=c*ellDegree q n := calc
    _ = h*(q*(q^n-1)) := by dsimp [M]; ac_rfl
    _ = h*((q-1)*ellDegree q n) := by rw [show q*(q^n-1)=(q-1)*ellDegree q n by omega]
    _ = _ := by dsimp [c]; ac_rfl
  have low : (a+c)*ellDegree q n-M*(q^n-1)=a*ellDegree q n := by rw [esc,Nat.add_mul]; omega
  rw [term_sub,show mono M (1:Series K)=(fun i => if i=M then 1 else 0) from rfl,
    show mono 0 (1:Series K)=(fun i => if i=0 then 1 else 0) from rfl,
    term_monomial _ _ _ _ _ _ (Nat.le_refl _),term_monomial _ _ _ _ _ _ (Nat.zero_le _),
    low,Nat.zero_mul,Nat.sub_zero,mul_one,mul_one,Nat.add_mul,X_add,
    show (1-X (K:=K) c)*(degreeFactor q n a*cutoff (degreeFactor q) n [c])=
      degreeFactor q n a*((1-X (K:=K) c)*cutoff (degreeFactor q) n [c]) by ac_rfl,
    single_cut hq eq fr i n,degreeFactor_split,pow_sum]
  rw [show X (a*ellDegree q n)*seriesPow (unit (K:=K) q n) a*
         ((1-X (c*ellDegree q n))*seriesPow (unit q n) c)=
       ((seriesPow (unit q n) a*seriesPow (unit q n) c)*X (a*ellDegree q n))*(1-X (c*ellDegree q n)) by ac_rfl,
      mul_sub,mul_one]
  congr 1; ac_rfl

/-- For a two-letter Eulerian word with geometric last letter (q−1)p^i,
the first letter is at most p^i. This first-chart restriction uses only
the actual Eulerian relation and the finite cutoff for that last letter. -/
theorem double_first_bound (A : Alphabet K) {p f a i : Nat} (hp : FieldMoments.PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (ha : 0<a)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (hE : Geometric.Eulerian K A.elems.length [a,(A.elems.length-1)*p^i]) : a≤p^i := by
  let q := A.elems.length
  let h := p^i
  let c := (q-1)*h
  let M := q*h
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  have fr := Geometric.frobenius_of_characteristic hp.1 ch hd
  have eh : 0<h := Nat.pow_pos (by have:=hp.1; omega)
  have hc : 0<c := Nat.mul_pos (show 0<q-1 by dsimp [q]; omega) eh
  have eM := Nat.add_mul (q-1) 1 h
  rw [show q-1+1=q by dsimp [q]; omega,Nat.one_mul] at eM
  change M=c+h at eM
  have dv : q-1∣a+c := by simpa using hE.1
  obtain ⟨k,ek⟩:=dv
  have hk : 0<k := by
    by_cases e : k=0
    · simp_all
    · omega
  have small : M<q*k := by
    have qq := Nat.add_mul (q-1) 1 k
    rw [show q-1+1=q by dsimp [q]; omega,Nat.one_mul] at qq
    have hl : h<k := by
      apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
      change c<(q-1)*k
      omega
    dsimp [M]; exact Nat.mul_lt_mul_of_pos_left hl (by dsimp [q]; omega)
  let F : Rows K := fun j => mono M (1:Series K) j-mono 0 1 j
  have hm (n i : Nat) : Bounded (mono n (1:Series K) i) 0 := by
    by_cases e : i=n
    · rw [mono,if_pos e]; exact bounded_X (K:=K) 0
    · rw [mono,if_neg e]; intro j hj; rfl
  have hF (i : Nat) : Bounded (F i) 0 := by
    intro j hj
    change (mono M (1:Series K) i).coeff j-(mono 0 (1:Series K) i).coeff j=0
    rw [hm M i j hj,hm 0 i j hj,sub_eq_add_neg,add_neg]
  have hs (i : Nat) (hi : M<i) : F i=0 := by
    change (if i=M then (1:Series K) else 0)-(if i=0 then 1 else 0)=0
    rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]
  have hterm (n : Nat) : term q ((q-1)*k) M n F=
      (1-X c)*(degreeFactor q n a*cutoff (degreeFactor q) n [c]) := by
    rw [←ek]; exact two_row_term hq eq fr a i n
  have ewt : [a,c].sum=(q-1)*k := by simpa using ek
  obtain ⟨V,evV⟩ := strict_extension_chart hq eq fr hk ha hOne hd F (1-X c) hF hs (bin_bounds hc).1 small ewt hterm hE
  change ev (fun j => mono M (1:Series K) j-mono 0 1 j) (q*k)=_ at evV
  rw [ev_sub,ev_mono,if_pos (Nat.le_of_lt small),ct_one,mul_one,ev_mono,if_pos (Nat.zero_le _),
      seriesPow,ct_one,mul_one] at evV
  have eM' : M=p^(f+i) := by dsimp [M,q,h]; rw [Nat.pow_add,eq]
  rw [eM',FieldFrobenius.series_pow_add_prime_power hp.1 ch hd,pow_one,X_pow,Nat.mul_one] at evV
  have eclean : (1+X (K:=K) (p^(f+i)))-1=X (p^(f+i)) := by
    rw [sub_eq_add_neg,add_comm (1:Series K),add_assoc,add_neg,add_zero]
  rw [eclean,←eM'] at evV
  have bound : (q-1)*k≤M := by
    by_cases le : (q-1)*k≤M
    · exact le
    · have e := congrArg (fun s : Series K => s.coeff M) evV
      change (if M=M then (1:K) else 0)=(X ((q-1)*k)*V).coeff M at e
      rw [if_pos rfl,Xcoeff,if_neg le] at e
      exact False.elim (hOne e)
  change a≤h; omega

private theorem ev_subcritical_total {q w B : Nat} (hq : 1<q) (g : List (Nat×Series K))
    (hg : ∀ t∈g, t.1+w≤B ∧ (q-1)*t.1<w) :
    ev (fun i => sumGenerators q w i g) B + ev (fun i => sumDen w i g) B=0 := by
  induction g with
  | nil => rw [show (fun i => sumGenerators (K:=K) q w i [])=(fun _ => 0) from rfl,
                show (fun i => sumDen (K:=K) w i [])=(fun _ => 0) from rfl,ev_all_zero,add_zero]
  | cons t gs ih =>
    obtain ⟨k,c⟩:=t
    obtain ⟨hB,hk⟩:=hg (k,c) (List.mem_cons_self ..)
    change k+w≤B at hB
    change (q-1)*k<w at hk
    have e:=Nat.add_mul 1 (q-1) k
    rw [Nat.one_mul,show 1+(q-1)=q by omega] at e
    change ev (fun i => generator q w k c i+sumGenerators q w i gs) B+
      ev (fun i => denRows w k c i+sumDen w i gs) B=0
    rw [ev_add,ev_add,ev_gen c (by omega) (by omega),ct_shift (by omega),mul_zero,ev_den _ _ _ _ (by omega)]
    rw [show ∀ U V H : Series K, (0-U+V)+(U+H)=V+H by
       intro U V H; rw [sub_eq_add_neg,zero_add]
       calc
         _ = (-U+U)+(V+H) := by ac_rfl
         _ = _ := by rw [left_neg,zero_add]]
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))

/-- A critical period relation constructs the next strict cutoff numerator.
Both its value at every finite cutoff and its first-chart initial polynomial
are part of the conclusion. -/
theorem cutoff_numerator {p q f k b m d a : Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (hk : 0<k) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (D P : Series K) (hF : ∀ i, Bounded (F i) m)
    (hsupp : ∀ i, b<i → F i=0) (hD : Bounded D d) (hP : Bounded P a)
    (hb : b<q*k) (hrel : PeriodRelation q ((q-1)*k) b k F D P) :
    ∃ G : Rows K, (∃ m', ∀ i, Bounded (G i) m') ∧ (∀ i, q*k<i → G i=0) ∧
      (∀ n, term q ((q-1)*k) (q*k) n G =
        D*degreeSum (fun r => term q ((q-1)*k) b r F) n) ∧
      ev (fun i => D*F i) (q*k)+ev G (q*k)=seriesPow (1+X 1) (q*k)*monomial 0 (P.coeff 0) := by
  let w := (q-1)*k
  let B := q*k
  obtain ⟨g,hg,he⟩ := gauge_of_period_relation hq eq fr hk hOne hd F D P hF hsupp hD hP hb hrel
  let allg := (k,P)::g
  have ew := Nat.add_mul 1 (q-1) k
  rw [Nat.one_mul,show 1+(q-1)=q by omega] at ew
  have le : B=k+w := ew
  have gram (t : Nat×Series K) (ht : t∈g) : t.1+w≤B ∧ (q-1)*t.1<w := by
    obtain ⟨z,s,_⟩:=hg t ht
    exact ⟨Nat.le_trans z (Nat.sub_le _ _),s⟩
  have specs (t : Nat×Series K) (ht : t∈allg) : t.1+w≤B ∧ (q-1)*t.1≤w ∧ ∃ n, Bounded t.2 n := by
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨Nat.le_of_eq le.symm,Nat.le_refl _,a,hP⟩
    · exact ⟨(gram t ht).1,Nat.le_of_lt (gram t ht).2,(hg t ht).2.2⟩
  have row (i : Nat) (hi : i≤B) : D*F i=sumGenerators q w i allg := by
    change D*F i=generator q w k P i+sumGenerators q w i g
    by_cases e : i=B
    · subst i
      rw [hsupp _ hb,mul_zero,sum_support hq hg (by dsimp [B]; omega),add_zero,le,critical_top hq eq fr]
    · have h:=he i (by change i≤B-1; omega)
      change D*F i-generator q w k P i=sumGenerators q w i g at h
      rw [←h,add_comm,sub_plus]
  let G : Rows K := fun i => sumDen w i allg
  refine ⟨G,sumDen_bounded w allg (fun t ht => (specs t ht).2.2),
         sumDen_support allg (fun t ht => (specs t ht).1),?_,?_⟩
  · intro N
    have finite := finite_den hq (Nat.mul_pos (show 0<q-1 by omega) hk) allg
      (fun t ht => ⟨(specs t ht).1,(specs t ht).2.1⟩) N
    have hs (n : Nat) : term q w B n (fun i => sumGenerators q w i allg)=term q w b n (fun i => D*F i) :=
      (term_congr (fun i hi => (row i hi).symm)).trans
        (term_extend _ (Nat.le_of_lt hb) (fun i hi _ => by rw [hsupp i hi,mul_zero]))
    change term q w B N G=degreeSum (fun n => term q w B n (fun i => sumGenerators q w i allg)) N at finite
    simp only [hs] at finite
    exact finite.trans (finite_mul ..)
  · rw [ev_congr B row]
    change ev (fun i => generator q w k P i+sumGenerators q w i g) B+
      ev (fun i => denRows w k P i+sumDen w i g) B=seriesPow Z B*ct P
    rw [ev_add,ev_add,ev_gen P (Nat.le_refl _) (by omega),ev_den _ _ _ _ (by omega),
        show w-(q-1)*k=0 from Nat.sub_self _,show X (K:=K) 0=1 from rfl,one_mulS]
    calc
      _ = ((seriesPow Z B*ct P-seriesPow (1-Z) w*(seriesPow Z k*ct P))+seriesPow (1-Z) w*(seriesPow Z k*ct P))+
          (ev (fun i => sumGenerators q w i g) B+ev (fun i => sumDen w i g) B) := by ac_rfl
      _ = _ := by rw [sub_plus,ev_subcritical_total hq g gram,add_zero]

/-- Polynomial data for the actual finite cutoffs of a strict word. -/
structure StrictNumerator (K : Type u) [CutoffRing K] (q : Nat) (W : List Nat) where
  degree : Nat
  balance : (q-1)*degree=q*W.sum
  rows : Rows K
  bounded : ∃ m, ∀ i, Bounded (rows i) m
  support : ∀ i, degree<i → rows i=0
  denominator : Series K
  polynomial : ∃ m, Bounded denominator m
  unit : denominator.coeff 0=1
  values : ∀ n, term q W.sum degree n rows=denominator*cutoff (degreeFactor q) n W

def chart {q W} (G : StrictNumerator K q W) := ev G.rows G.degree

def emptyNumerator (q : Nat) : StrictNumerator K q [] where
  degree := 0
  balance := by simp
  rows := mono 0 1
  bounded := ⟨0,fun i => by
    by_cases e : i=0
    · subst i; exact bounded_X 0
    · rw [mono,if_neg e]; intro j _; rfl⟩
  support := fun i hi => if_neg (by omega)
  denominator := 1
  polynomial := ⟨0,bounded_X 0⟩
  unit := rfl
  values := by
    intro n
    change term q 0 0 n (mono 0 (1:Series K))=1*1
    rw [single_term,degreeFactor,seriesPow,mul_one]

theorem chart_empty (q : Nat) : chart (emptyNumerator (K:=K) q)=1 := ct_one

theorem ev_extend {b B : Nat} (F : Rows K) (hb : b≤B) (hs : ∀i, b<i → F i=0) :
    ev F B=ev F b := by
  induction B with
  | zero =>
    have e : b=0 := by omega
    rw [e]
  | succ B ih =>
    by_cases e : b=B+1
    · rw [e]
    · rw [ev,hs _ (by omega),ct_zero,mul_zero,zero_add,ih (by omega)]

theorem strict_period {q k b a : Nat} {E : List Nat} (hq : 1<q)
    (ha : 0<a) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (U : Series K) (hU : ∃m, Bounded U m) (hU0 : U.coeff 0=1)
    (wt : (a::E).sum=(q-1)*k)
    (hterm : ∀ n, term q ((q-1)*k) b n F=U*(degreeFactor q n a*cutoff (degreeFactor q) n E))
    (hE : Geometric.Eulerian K q (a::E)) :
    ∃ D P : Series K, (∃ d, Bounded D d) ∧ (∃ t, Bounded P t) ∧ D.coeff 0=1 ∧
      P.coeff 0=(li q (a::E)).coeff 0 ∧ PeriodRelation q ((q-1)*k) b k F D P := by
  obtain ⟨_,D,P,d,t,bD,bP,D0,hh⟩:=hE
  change D*li q (a::E)=P*seriesPow (li q [q-1]) ((a::E).sum/(q-1)) at hh
  rw [wt,Nat.mul_div_cancel_left _ (by omega)] at hh
  have R0 := congrArg (fun s : Series K => s.coeff 0) hh
  dsimp only at R0
  rw [mul_constant,D0,FiniteFieldAverage.one_mul,mul_constant,pow_constant _ (singleton_constant q _) k,mul_one] at R0
  let B : Series K := 1-X (q-1)
  let D' := D*seriesPow B k
  have hbin:=bin_bounds (K:=K) (show 0<q-1 by omega)
  obtain ⟨u,bu⟩:=hU
  refine ⟨D',U*P,⟨_,bounded_mul bD (bounded_pow hbin.1 k)⟩,⟨_,bounded_mul bu bP⟩,?_,?_,?_⟩
  · change (D*seriesPow B k).coeff 0=1
    rw [mul_constant,D0,pow_constant _ hbin.2,mul_one]
  · rw [mul_constant,hU0,FiniteFieldAverage.one_mul,R0]
  · intro j; refine ⟨j+1,fun N hn => ?_⟩
    simp only [hterm,ds_mul]
    change (D'*(U*cutoff (degreeFactor q) N (a::E))).coeff j=_
    rw [←mul_assoc,coefficient_mul_agree _ _ (li q (a::E)) j
        (fun i hi => li_coefficient_stable (by omega) hOne hd E ha (by omega))]
    apply congrArg (fun s : Series K => s.coeff j)
    change ((D*seriesPow B k)*U)*li q (a::E)=seriesPow (B*li q [q-1]) k*(U*P)
    rw [pow_product]
    calc
      _ = (D*li q (a::E))*(seriesPow B k*U) := by ac_rfl
      _ = _ := by rw [hh]; ac_rfl

/-- Construct a strict numerator for an Eulerian one-letter extension, and
identify its first-chart polynomial from the numerator of its suffix. -/
theorem strict_numerator_step {p q f a : Nat} {E : List Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p) (ha : 0<a) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (G : StrictNumerator K q E)
    (hE : Geometric.Eulerian K q (a::E)) :
    ∃ H : StrictNumerator K q (a::E), chart G+chart H=
      seriesPow (1+X 1) H.degree*monomial 0 ((li q (a::E)).coeff 0) := by
  obtain ⟨k,wt⟩ := hE.1
  have wt' : a+E.sum=(q-1)*k := wt
  have eg : 0<q-1 := by omega
  have hk : 0<k := by
    by_cases z : k=0
    · simp_all
    · omega
  have Bbal : (q-1)*(q*k)=q*(a::E).sum := by rw [wt]; ac_rfl
  have bB : G.degree<q*k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    rw [G.balance,Bbal]
    exact Nat.mul_lt_mul_of_pos_left (by simp; omega) (by omega)
  have ti (n : Nat) : term q ((q-1)*k) G.degree n G.rows =
      G.denominator*(degreeFactor q n a*cutoff (degreeFactor q) n E) := by
    rw [←wt',term_weight_add hq (Nat.le_of_eq G.balance),G.values]; ac_rfl
  obtain ⟨D,P,⟨d,bD⟩,⟨t,bP⟩,D0,P0,rel⟩ := strict_period hq ha hOne hd G.rows G.denominator G.polynomial G.unit wt ti hE
  obtain ⟨m,bm⟩:=G.bounded
  obtain ⟨F,fm,fs,fp,fch⟩:=cutoff_numerator hq eq fr hk hOne hd G.rows D P bm G.support bD bP bB rel
  obtain ⟨v,bv⟩:=G.polynomial
  let H : StrictNumerator K q (a::E) := {
    degree := q*k, balance := Bbal, rows := F, bounded := fm, support := fs,
    denominator := D*G.denominator, polynomial := ⟨_,bounded_mul bD bv⟩,
    unit := by rw [mul_constant,D0,G.unit,mul_one]
    values := by
      intro n
      rw [wt,fp]
      simp only [ti,ds_mul]; rw [mul_assoc]; rfl }
  refine ⟨H,?_⟩
  have e : ev (fun i => D*G.rows i) (q*k)=ev G.rows (q*k) := by
    apply ev_ct_congr
    intro i _; unfold ct; rw [mul_constant,D0,FiniteFieldAverage.one_mul]
  rw [e,ev_extend _ (Nat.le_of_lt bB) G.support,P0] at fch
  exact fch

/-- Eulerianity of the word and all its nonempty suffixes. -/
def EulerianSuffixes (K : Type u) [CutoffRing K] (q : Nat) : List Nat → Prop
  | [] => True
  | a::E => Geometric.Eulerian K q (a::E) ∧ EulerianSuffixes K q E

def signed (n : Nat) (F : Series K) : Series K :=
  match n with
  | 0 => F
  | m+1 => -signed m F

private theorem deep_constant (q a b : Nat) (E : List Nat) :
    (li (K:=K) q (a::b::E)).coeff 0=0 := by
  change (cutoff (degreeFactor q) 1 (a::b::E)).coeff 0=0
  rw [cutoff_eq_zero_of_lt_length _ _ _ (by simp)]; rfl

theorem strict_first_chart (A : Alphabet K) {p f i : Nat} (hp : FieldMoments.PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (U : List Nat)
    (positive : ∀ a∈U, 0<a)
    (allE : EulerianSuffixes K A.elems.length (U++[(A.elems.length-1)*p^i])) :
    ∃ G : StrictNumerator K A.elems.length (U++[(A.elems.length-1)*p^i]),
      chart G=signed U.length (X (A.elems.length*p^i)) := by
  let q := A.elems.length
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  have fr := Geometric.frobenius_of_characteristic hp.1 ch hd
  let t := (q-1)*p^i
  have ht : 0<t := Nat.mul_pos (by dsimp [q]; omega) (Nat.pow_pos (by have:=hp.1; omega))
  have et : q*p^i=p^(f+i) := by rw [Nat.pow_add,←eq]
  induction U with
  | nil =>
    obtain ⟨G,cG⟩ := strict_numerator_step hq eq fr ht hOne hd (emptyNumerator q) allE.1
    have e : G.degree=q*p^i := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<q-1 by dsimp [q]; omega)
      rw [G.balance]
      change q*(t+0)=(q-1)*(q*p^i); dsimp only [t]; rw [Nat.add_zero]; ac_rfl
    rw [chart_empty,e,et,FieldFrobenius.series_pow_add_prime_power hp.1 ch hd,pow_one,X_pow,Nat.mul_one,
           singleton_constant,show monomial 0 (1:K)=(1:Series K) from rfl,mul_one] at cG
    refine ⟨G,?_⟩
    change chart G=X (q*p^i)
    rw [et]
    exact add_cancel (c:=(1:Series K)) (by simpa only [add_comm (1:Series K)] using cG)
  | cons a U ih =>
    obtain ⟨G,cG⟩ := ih (fun t ht => positive t (List.mem_cons_of_mem _ ht)) allE.2
    obtain ⟨H,cH⟩ := strict_numerator_step hq eq fr (positive a (List.mem_cons_self ..)) hOne hd G allE.1
    have d : (li (K:=K) q (a::(U++[t]))).coeff 0=0 := by
      cases U with
      | nil => exact deep_constant .. 
      | cons z W => exact deep_constant ..
    rw [d,show monomial 0 (0:K)=0 from CarlitzSubspace.constants.zero,mul_zero] at cH
    refine ⟨H,?_⟩
    change chart H= -signed U.length (X (q*p^i))
    rw [←cG]
    exact neg_unique ((add_comm _ _).trans cH)

theorem signed_order (n m : Nat) (hOne : (1:K)≠0) : HasXOrder (signed n (X (K:=K) m)) m := by
  induction n with
  | zero =>
    refine ⟨fun i hi => if_neg (by omega),?_⟩
    change (if m=m then (1:K) else 0)≠0
    simpa using hOne
  | succ n ih =>
    refine ⟨fun i hi => ?_,?_⟩
    · change -((signed n (X (K:=K) m)).coeff i)=0
      rw [ih.1 i hi,neg_zero]
    · change -((signed n (X (K:=K) m)).coeff m)≠0
      intro e
      have h:=congrArg Neg.neg e
      rw [negneg,neg_zero] at h
      exact ih.2 h

/-- At every depth the first-chart degree bound is forced by actual
Eulerianity of the strict word and its suffixes. Only the terminal letter
enters the bound. -/
theorem strict_weight_bound (A : Alphabet K) {p f a i : Nat} (hp : FieldMoments.PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (ha : 0<a) (U : List Nat)
    (positive : ∀ z∈U, 0<z)
    (allE : EulerianSuffixes K A.elems.length (a::(U++[(A.elems.length-1)*p^i]))) :
    (a::(U++[(A.elems.length-1)*p^i])).sum≤A.elems.length*p^i := by
  let q := A.elems.length
  let t := (q-1)*p^i
  let E := U++[t]
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  have fr := Geometric.frobenius_of_characteristic hp.1 ch hd
  obtain ⟨G,gc⟩ := strict_first_chart A hp hq eq hOne hd U positive allE.2
  obtain ⟨k,wt⟩ := allE.1.1
  have wt' : a+E.sum=(q-1)*k := wt
  have hk : 0<k := by
    by_cases z : k=0
    · simp_all
    · omega
  have bB : G.degree<q*k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    rw [G.balance,show (q-1)*(q*k)=q*(a+E.sum) by rw [wt'];ac_rfl]
    change q*E.sum<q*(a+E.sum)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by change 0<A.elems.length; omega)
  have tF (n : Nat) : term q ((q-1)*k) G.degree n G.rows=
      G.denominator*(degreeFactor q n a*cutoff (degreeFactor q) n E) := by
    rw [←wt',term_weight_add hq (Nat.le_of_eq G.balance),G.values]
    change degreeFactor q n a*(G.denominator*cutoff (degreeFactor q) n E)=_
    ac_rfl
  obtain ⟨m,bF⟩:=G.bounded
  obtain ⟨u,bD⟩:=G.polynomial
  have prod : ∃ V : Series K, ev G.rows (q*k)=X ((q-1)*k)*V := by
    cases U with
    | nil => exact strict_extension_chart hq eq fr hk ha hOne hd G.rows G.denominator bF G.support bD bB wt tF allE.1
    | cons z W => exact strict_extension_chart hq eq fr hk ha hOne hd G.rows G.denominator bF G.support bD bB wt tF allE.1
  obtain ⟨V,v⟩:=prod
  rw [ev_extend _ (Nat.le_of_lt bB) G.support] at v
  change chart G=_ at v
  rw [gc] at v
  by_cases bound : (q-1)*k≤q*p^i
  · exact wt ▸ bound
  · have e := congrArg (fun s : Series K => s.coeff (q*p^i)) v
    dsimp only at e
    rw [Xcoeff,if_neg bound] at e
    exact False.elim ((signed_order U.length (q*p^i) hOne).2 e)

/-- The rational-period condition for a homogeneous weight, including zero
in weights not divisible by q−1. -/
def PeriodLine (q w : Nat) (delta : Series K) :=
  delta=0 ∨ q-1∣w ∧ Geometric.RationalMultiple delta (seriesPow (li q [q-1]) (w/(q-1)))

def Converges (q w b : Nat) (F : Rows K) (value : Series K) :=
  ∀ j, ∃ L, ∀ N, L≤N → ∀i, i≤j →
    (degreeSum (fun n => term q w b n F) N).coeff i=value.coeff i

theorem ev_scale (b : Nat) (F : Rows K) (D : Series K) :
    ev (fun i => D*F i) b=ct D*ev F b := by
  have h (i : Nat) : ct (D*F i)=ct D*ct (F i) := by
    unfold ct; rw [mul_constant,CarlitzSubspace.constants.mul]
  induction b with
  | zero => exact h 0
  | succ b ih =>
    rw [ev,h,ih,ev,mul_add]
    ac_rfl

private theorem sign_divisor (w : Nat) (U : Series K) :
    ∃ V : Series K, seriesPow (1-Z) w*U=X w*V := by
  have dz : (1-Z:Series K)= -X 1 := by
    apply add_cancel (c:=Z); rw [sub_plus]; unfold Z
    rw [add_comm (1:Series K),←add_assoc,left_neg,zero_add]
  have dx : (-1:Series K)*X 1= -X 1 := by rw [neg_mul,one_mulS]
  rw [dz,←dx,pow_product,show seriesPow (X (K:=K) 1) w=X w by rw [X_pow,Nat.mul_one]]
  exact ⟨seriesPow (-1) w*U,by ac_rfl⟩

/-- Positive-valuation period values, including zero, force divisibility by
Y^w of the actual first chart at every convergent forcing degree. -/
theorem chart_of_period_line {p q f w b m : Nat} (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (hw : 0<w) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (value : Series K) (hF : ∀ i, Bounded (F i) m) (hs : ∀ i, b<i → F i=0)
    (hb : (q-1)*b<q*w) (lim : Converges q w b F value)
    (zero : value.coeff 0=0) (line : PeriodLine q w value) :
    ∃ V : Series K, ev F b=X w*V := by
  rcases line with z|⟨⟨k,wt⟩,D,P,d,a,hD,hP,D0,he⟩
  · have hz : Vanishes q w b F := by
      intro j; obtain ⟨L,hL⟩:=lim j
      exact ⟨L,fun N hN => (hL N hN j (Nat.le_refl _)).trans (by rw [z]; rfl)⟩
    obtain ⟨g,hg,eg⟩:=gauge_of_vanishes hq hw hb F (fun i _ => hF i) hz
    obtain ⟨U,eu⟩:=ev_subcritical hq (Nat.le_refl b) g hg
    obtain ⟨V,ev'⟩:=sign_divisor w U
    exact ⟨V,(ev_congr b eg).trans (eu.trans ev')⟩
  · subst w
    have hk : 0<k := by
      by_cases e : k=0
      · simp_all
      · omega
    have bB : b<q*k := by
      apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm (q-1) q] using hb
    change D*value=P*seriesPow (li q [q-1]) (((q-1)*k)/(q-1)) at he
    rw [Nat.mul_div_cancel_left k (by omega)] at he
    have h0 := congrArg (fun s : Series K => s.coeff 0) he
    dsimp only at h0
    rw [mul_constant,zero,mul_zero,mul_constant,pow_constant _ (singleton_constant q _) k,mul_one] at h0
    let B : Series K := 1-X (q-1)
    let D' := D*seriesPow B k
    have hbin:=bin_bounds (K:=K) (show 0<q-1 by omega)
    have bD : Bounded D' (d+k*(q-1)) := bounded_mul hD (bounded_pow hbin.1 k)
    have D'0 : D'.coeff 0=1 := by change (D*seriesPow B k).coeff 0=_; rw [mul_constant,D0,pow_constant _ hbin.2,mul_one]
    have rel : PeriodRelation q ((q-1)*k) b k F D' P := by
      intro j; obtain ⟨L,hL⟩:=lim j
      refine ⟨L,fun N hN => ?_⟩
      rw [coefficient_mul_agree _ _ value j (hL N hN)]
      apply congrArg (fun s : Series K => s.coeff j)
      change (D*seriesPow B k)*value=seriesPow (B*li q [q-1]) k*P
      rw [pow_product]
      calc
        _ = (D*value)*seriesPow B k := by ac_rfl
        _ = _ := by rw [he]; ac_rfl
    obtain ⟨V,h⟩:=first_chart hq eq fr hk hOne hd F D' P hF hs bD hP bB rel
    have dct : ct D'=1 := by unfold ct; rw [D'0,CarlitzSubspace.constants.one]
    rw [←h0,show monomial 0 (0:K)=0 from CarlitzSubspace.constants.zero,mul_zero,ev_scale,dct,one_mulS,
        ev_extend _ (Nat.le_of_lt bB) hs,sub_eq_add_neg,zero_add] at h
    exact ⟨-V,by rw [mul_neg,←h,negneg]⟩

private theorem periodLine_mul {q w m : Nat} {V C : Series K} (bC : Bounded C m) (h : PeriodLine q w V) :
    PeriodLine q w (C*V) := by
  rcases h with v|⟨dv,D,P,d,s,bD,bP,D0,hD⟩
  · left; rw [v,mul_zero]
  · right
    refine ⟨dv,D,C*P,d,m+s,bD,bounded_mul bC bP,D0,?_⟩
    calc
      _ = C*(D*V) := by ac_rfl
      _ = _ := by rw [hD]; ac_rfl

/-- Two strict head-times-tail summands have congruent first charts through
weight w when their difference is on the weight-w period line. -/
theorem strict_difference_chart {p q f a b e z : Nat} {E F : List Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p) (ha : 0<a) (hb : 0<b)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (G : StrictNumerator K q (e::E)) (H : StrictNumerator K q (z::F)) (c : K)
    (wt : (a::e::E).sum=(b::z::F).sum)
    (line : PeriodLine q (a::e::E).sum (li q (a::e::E)-monomial 0 c*li q (b::z::F))) :
    ∃ V : Series K, chart G-monomial 0 c*chart H=X (a::e::E).sum*V := by
  let w := (a::e::E).sum
  let C := monomial 0 c
  let B := max G.degree H.degree
  let U := G.denominator
  let T := H.denominator
  let A := fun i => T*G.rows i
  let S := fun i => (C*U)*H.rows i
  let R := fun i => A i-S i
  have hw : 0<w := by change 0<a+(e::E).sum; omega
  have dG := G.balance
  have dH := H.balance
  have bG : (q-1)*G.degree<q*w := by rw [dG]; apply Nat.mul_lt_mul_of_pos_left _ (by omega); change (e::E).sum<a+(e::E).sum; omega
  have bH : (q-1)*H.degree<q*w := by rw [dH]; apply Nat.mul_lt_mul_of_pos_left _ (by omega); change (z::F).sum<(a::e::E).sum; rw [wt]; change _<b+(z::F).sum; omega
  have bB : (q-1)*B<q*w := by
    by_cases le : G.degree≤H.degree
    · simpa only [B,Nat.max_eq_right le] using bH
    · simpa only [B,Nat.max_eq_left (by omega : H.degree≤G.degree)] using bG
  have bC : Bounded C 0 := by intro i hi; exact if_neg (by omega)
  obtain ⟨u,bu⟩:=G.polynomial
  obtain ⟨v,bv⟩:=H.polynomial
  obtain ⟨m,bm⟩:=G.bounded
  obtain ⟨l,bl⟩:=H.bounded
  have bR (i : Nat) : Bounded (R i) (max (v+m) ((0+u)+l)) := by
    intro j hj
    change (T*G.rows i).coeff j-((C*U)*H.rows i).coeff j=0
    rw [bounded_mul bv (bm i) j (by omega),bounded_mul (bounded_mul bC bu) (bl i) j (by omega),sub_eq_add_neg,add_neg]
  have sR (i : Nat) (hi : B<i) : R i=0 := by
    change T*G.rows i-C*U*H.rows i=0
    rw [G.support i (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hi),H.support i (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hi),
       mul_zero,mul_zero,sub_eq_add_neg,add_neg]
  let L := fun N => cutoff (degreeFactor (K:=K) q) N (a::e::E)
  let L' := fun N => cutoff (degreeFactor (K:=K) q) N (b::z::F)
  have tG (n : Nat) : term q w B n A=(U*T)*(degreeFactor q n a*cutoff (degreeFactor q) n (e::E)) := by
    rw [show A=(fun i => T*G.rows i) from rfl,term_mul,term_extend G.rows (Nat.le_max_left ..) (fun i hi _=>G.support i hi)]
    change T*term q (a+(e::E).sum) G.degree n G.rows=_
    rw [term_weight_add hq (Nat.le_of_eq G.balance),G.values]; dsimp only [U,T]; ac_rfl
  have tH (n : Nat) : term q w B n S=(C*(U*T))*(degreeFactor q n b*cutoff (degreeFactor q) n (z::F)) := by
    rw [show S=(fun i => (C*U)*H.rows i) from rfl,term_mul,term_extend H.rows (Nat.le_max_right ..) (fun i hi _=>H.support i hi)]
    change (C*U)*term q (a::e::E).sum H.degree n H.rows=_
    rw [wt,show (b::z::F).sum=b+(z::F).sum from rfl,term_weight_add hq (Nat.le_of_eq H.balance),H.values]; ac_rfl
  have fin (N : Nat) : degreeSum (fun n => term q w B n R) N=(U*T)*L N-(C*(U*T))*L' N := by
    change degreeSum (fun n => term q w B n (fun i => A i-S i)) N=_
    simp only [term_sub,dsum_sub,tG,tH,ds_mul]; rfl
  let delta := li q (a::e::E)-C*li q (b::z::F)
  have v0 : ((U*T)*delta).coeff 0=0 := by
    rw [mul_constant]
    change _*((li (K:=K) q (a::e::E)).coeff 0-(C*li q (b::z::F)).coeff 0)=0
    rw [deep_constant,mul_constant C (li q (b::z::F)),deep_constant,mul_zero,sub_eq_add_neg,add_neg,mul_zero]
  have lim : Converges q w B R ((U*T)*delta) := by
    intro j; refine ⟨j+1,fun N hN i hi=>?_⟩
    rw [fin,show (U*T)*delta=(U*T)*li q (a::e::E)-(C*(U*T))*li q (b::z::F) by
      dsimp only [delta]; rw [mul_sub]; congr 1; ac_rfl]
    change ((U*T)*L N).coeff i-((C*(U*T))*L' N).coeff i=_ 
    rw [coefficient_mul_agree _ _ (li q (a::e::E)) i (fun t ht => li_coefficient_stable (by omega) hOne hd (e::E) ha (by omega)),
      coefficient_mul_agree _ _ (li q (b::z::F)) i (fun t ht => li_coefficient_stable (by omega) hOne hd (z::F) hb (by omega))]
    rfl
  obtain ⟨V,hV⟩:=chart_of_period_line hq eq fr hw hOne hd R ((U*T)*delta) bR sR bB lim v0
    (periodLine_mul (bounded_mul bu bv) line)
  change ev (fun i => T*G.rows i-(C*U)*H.rows i) B=_ at hV
  have ctT : ct T=1 := by unfold ct; rw [show T.coeff 0=1 from H.unit,CarlitzSubspace.constants.one]
  have ctC : ct (C*U)=C := by
    unfold ct; rw [mul_constant,show U.coeff 0=1 from G.unit,mul_one]; rfl
  rw [ev_sub,ev_scale,ev_scale,ctT,one_mulS,ctC,
     ev_extend _ (Nat.le_max_left ..) G.support,ev_extend _ (Nat.le_max_right ..) H.support] at hV
  exact ⟨V,hV⟩

private theorem strict_difference_nonempty {p q f a b : Nat} {E F : List Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p) (ha : 0<a) (hb : 0<b)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (G : StrictNumerator K q E) (H : StrictNumerator K q F) (c : K)
    (e : E≠[]) (f' : F≠[]) (wt : (a::E).sum=(b::F).sum)
    (line : PeriodLine q (a::E).sum (li q (a::E)-monomial 0 c*li q (b::F))) :
    ∃ V : Series K, chart G-monomial 0 c*chart H=X (a::E).sum*V := by
  cases E with
  | nil => exact False.elim (e rfl)
  | cons z E =>
    cases F with
    | nil => exact False.elim (f' rfl)
    | cons y F => exact strict_difference_chart hq eq fr ha hb hOne hd G H c wt line

private theorem terminal_le (s : Nat) (U : List Nat) : s≤(U++[s]).sum := by
  induction U with
  | nil => simp
  | cons a U ih => change s≤a+(U++[s]).sum; omega

/-- The residual period-line relation alone forces a shared last letter
once the two strict suffixes and their own suffixes are Eulerian with
prime-power terminal scales. The period-line hypothesis includes zero. -/
theorem terminal_eq_of_period_difference (A : Alphabet K) {p f a b i j : Nat}
    (hp : FieldMoments.PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (ha : 0<a) (hb : 0<b) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (c : K) (hc : c≠0) (U V : List Nat) (pu : ∀ z∈U, 0<z) (pv : ∀ z∈V, 0<z)
    (eu : EulerianSuffixes K A.elems.length (U++[(A.elems.length-1)*p^i]))
    (ev' : EulerianSuffixes K A.elems.length (V++[(A.elems.length-1)*p^j]))
    (wt : (a::(U++[(A.elems.length-1)*p^i])).sum=(b::(V++[(A.elems.length-1)*p^j])).sum)
    (line : PeriodLine A.elems.length (a::(U++[(A.elems.length-1)*p^i])).sum
       (li A.elems.length (a::(U++[(A.elems.length-1)*p^i]))-
        monomial 0 c*li A.elems.length (b::(V++[(A.elems.length-1)*p^j])))) : p^i=p^j := by
  let q := A.elems.length
  let E := U++[(q-1)*p^i]
  let F := V++[(q-1)*p^j]
  let w := (a::E).sum
  have dpq : p∣q := by
    cases f with
    | zero => simp_all
    | succ f => rw [show q=p^(f+1) from eq,Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  have fr := Geometric.frobenius_of_characteristic hp.1 ch hd
  obtain ⟨G,cG⟩:=strict_first_chart A hp hq eq hOne hd U pu eu
  obtain ⟨H,cH⟩:=strict_first_chart A hp hq eq hOne hd V pv ev'
  obtain ⟨D,hD⟩:=strict_difference_nonempty hq eq fr ha hb hOne hd G H c (by simp) (by simp) wt line
  have oi : HasXOrder (chart G) (q*p^i) := cG ▸ signed_order _ _ hOne
  have oj : HasXOrder (chart H) (q*p^j) := cH ▸ signed_order _ _ hOne
  have lti : (q-1)*p^i<w := by
    have e:=terminal_le ((q-1)*p^i) U
    change (q-1)*p^i<a+(U++[(q-1)*p^i]).sum; omega
  have ltj : (q-1)*p^j<w := by
    change (q-1)*p^j<(a::(U++[(A.elems.length-1)*p^i])).sum
    rw [wt]
    have e:=terminal_le ((q-1)*p^j) V
    change (q-1)*p^j<b+(V++[(q-1)*p^j]).sum; omega
  apply Terminal.power_scale_eq_of_jets hp.1 hq dpq lti ltj oi.1 oi.2 oj.1 oj.2
  intro n hn
  have h := congrArg (fun s : Series K => s.coeff n) hD
  change (chart G).coeff n-(monomial 0 c*chart H).coeff n=(X w*D).coeff n at h
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,Xcoeff,if_neg (by omega)] at h
  have e := congrArg (fun x : K => x+c*(chart H).coeff n) h
  dsimp only at e; rw [sub_plus,zero_add] at e
  rw [e]
  constructor
  · intro hcz
    exact Classical.byContradiction (fun nh => hd _ _ hc nh hcz)
  · intro hcz; rw [hcz,mul_zero]

/-- Exact root order of the translated binomial, for any nonzero exponent
with its maximal characteristic-power factor displayed. -/
theorem binomial_multiplicity {p j u : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (hn : ¬p∣u) :
    HasXOrder (seriesPow (1+X (K:=K) 1) (p^j*u)-1) (p^j) := by
  have ht : 0<p^j := Nat.pow_pos (by omega)
  rw [pow_iter,FieldFrobenius.series_pow_add_prime_power hp ch hd,pow_one,X_pow,Nat.mul_one]
  constructor
  · intro r hr
    have h (s : Nat) : (seriesPow ((1:Series K)+X (p^j)) s).coeff r=(1:Series K).coeff r := by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [seriesPow,add_mul,one_mulS]
        change (seriesPow ((1:Series K)+X (p^j)) s).coeff r+(X (p^j)*seriesPow ((1:Series K)+X (p^j)) s).coeff r=_
        rw [ih,Xcoeff,if_neg (by omega),add_zero]
    change (seriesPow ((1:Series K)+X (p^j)) u).coeff r-(1:Series K).coeff r=0
    rw [h,sub_eq_add_neg,add_neg]
  · change (seriesPow ((1:Series K)+X (p^j)) u).coeff (p^j)-(if p^j=0 then 1 else 0)≠0
    rw [first_binom ht,if_neg (by omega),sub_eq_add_neg,neg_zero,add_zero]
    exact scalar_nz hp ch hn

end MZV.Carlitz.Analytic.Jets
