import CarlitzAnalytic
import CarlitzComparison
import FieldFrobenius

/-! Explicit geometric Carlitz cutoff products over a coefficient domain in
characteristic p. The only characteristic-specific hypothesis below is the
Frobenius identity on two elements of the coefficient series ring. -/
namespace MZV.Carlitz.Analytic.Geometric
open Thakur CutoffRing

variable {K : Type u} [CutoffRing K]
local instance : Std.Associative (fun a b : Series K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Series K => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a+b) := ⟨add_comm⟩

def Frobenius (K : Type u) [CutoffRing K] (p : Nat) : Prop :=
  ∀ x y : Series K, seriesPow (x-y) p = seriesPow x p-seriesPow y p

private theorem cancel {x y z : Series K} (h : x+z=y+z) : x=y := by
  simpa only [add_assoc,add_neg,add_zero] using congrArg (fun v : Series K => v+-z) h

private theorem subadd (x y : Series K) : x-y+y=x := by
  rw [sub_eq_add_neg,add_assoc,add_comm (-y) y,add_neg,add_zero]

private theorem mulsub (x y z : Series K) : x*(y-z)=x*y-x*z := by
  apply cancel (z:=x*z)
  rw [←mul_add,subadd,subadd]

private theorem pow_mul (F : Series K) (a b : Nat) : seriesPow F (a*b)=seriesPow (seriesPow F a) b := by
  induction b with
  | zero => simp [seriesPow]
  | succ b ih => rw [Nat.mul_succ,pow_sum,ih,seriesPow,mul_comm]

private theorem frob_iter {p : Nat} (fr : Frobenius K p) (i : Nat) (A B : Series K) :
    seriesPow (A-B) (p^i)=seriesPow A (p^i)-seriesPow B (p^i) := by
  induction i with
  | zero => simp [seriesPow,mul_one]
  | succ i ih => rw [Nat.pow_succ,pow_mul,ih,fr,←pow_mul,←pow_mul]

def bin (n : Nat) : Series K := 1-X n

private theorem bin_zero : bin (K:=K) 0=0 := by
  change (1:Series K)-1=0; rw [sub_eq_add_neg,add_neg]

private theorem bin_pow {p : Nat} (fr : Frobenius K p) (i n : Nat) :
    seriesPow (bin (K:=K) n) (p^i)=bin (p^i*n) := by
  rw [bin,frob_iter fr,pow_one,X_pow]; rfl

private theorem bin_merge (i j : Nat) : bin (K:=K) i + X i*bin j=bin (i+j) := by
  rw [bin,bin,bin,mulsub,mul_one,←X_add,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  calc
    _ = (1:Series K)+((-X i+X i)+ -X (i+j)) := by ac_rfl
    _ = _ := by rw [add_comm (-X i) (X i),add_neg,zero_add]

private theorem node_bin {Q : Nat} (hQ : 2≤Q) : nodeUnit (K:=K) Q*bin (Q-1)= -1 := by
  have h : bin (K:=K) (Q-1)+nodePoly Q=0 := by
    rw [←atNode_eq hQ,atNode,bin,sub_eq_add_neg,sub_eq_add_neg]
    calc
      _ = ((1:Series K)+ -1)+(X (Q-1)+ -X (Q-1)) := by ac_rfl
      _ = _ := by rw [add_neg,add_neg,add_zero]
  apply cancel (z:=(1:Series K))
  calc
    _ = nodeUnit Q*(bin (Q-1)+nodePoly Q) := by
      rw [mul_add,mul_comm (nodeUnit Q) (nodePoly Q),node_cancel]
    _ = _ := by rw [h,mul_zero,add_comm (-1:Series K) 1,add_neg]

private theorem neg_period {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p) :
    seriesPow (-1 : Series K) (q-1)=1 := by
  have hz : seriesPow (0:Series K) q=0 := by
    cases q with
    | zero => omega
    | succ q => rw [seriesPow,zero_mul]
  have hf := frob_iter fr f 0 1
  rw [←eq,hz,pow_one,sub_eq_add_neg,zero_add] at hf
  have hnn : (-1:Series K)*(-1)=1 := by
    have h : (-1:Series K)*(-1)+(-1)=0 := by
      calc
        _ = (-1:Series K)*(-1)+(-1)*1 := by rw [mul_one]
        _ = _ := by rw [←mul_add,add_comm (-1:Series K) 1,add_neg,mul_zero]
    apply cancel (z:=(-1:Series K)); rw [h,add_neg]
  have e : seriesPow (-1:Series K) q=(-1)*seriesPow (-1:Series K) (q-1) := by
    conv => lhs; rhs; rw [show q=q-1+1 by omega]
    rfl
  rw [e] at hf
  have h := congrArg (fun v : Series K => (-1)*v) hf
  change (-1)*((-1)*seriesPow (-1:Series K) (q-1))=(-1)*(-1) at h
  simpa only [←mul_assoc,hnn,one_mulS] using h

def word (q h : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => ((q-1)*h)::word q (q*h) d

theorem word_length (q h d : Nat) : (word q h d).length=d := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => simp [word,ih]

theorem word_weight {q : Nat} (hq : 1<q) (h d : Nat) : (word q h d).sum+h=q^d*h := by
  induction d generalizing h with
  | zero => simp [word]
  | succ d ih =>
    have e := ih (q*h)
    have e' := Nat.add_mul (q-1) 1 h
    rw [show q-1+1=q by omega,Nat.one_mul] at e'
    rw [Nat.pow_succ,Nat.mul_assoc]
    simp only [word,List.sum_cons]; omega

theorem even_weight (q h d : Nat) : q-1 ∣ (word q h d).sum := by
  induction d generalizing h with
  | zero => exact Nat.dvd_zero _
  | succ d ih => exact Nat.dvd_add (Nat.dvd_mul_right _ _) (ih (q*h))

def valueOrder (q h : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => ellDegree q r*((q-1)*h)+valueOrder q (q*h) r

def fixed (q M h : Nat) : Nat → Series K
  | 0 => 1
  | r+1 => bin (M-h)*fixed q M (q*h) r

def window (q M h N : Nat) : Nat → Series K
  | 0 => 1
  | r+1 => bin (q^(N+1)*h-M)*window q M (q*h) N r
private theorem snoc_window (q M h N d : Nat) :
    window (K:=K) q M h N (d+1)=window (K:=K) q M h N d*bin (q^(N+1)*(q^d*h)-M) := by
  induction d generalizing h with
  | zero => simp [window,mul_one,one_mulS]
  | succ d ih =>
    change bin _*window (K:=K) q M (q*h) N (d+1) = (bin _*window (K:=K) q M (q*h) N d)*_
    rw [ih,Nat.pow_succ q d,Nat.mul_assoc (q^d) q h,mul_assoc]

private theorem shift_window (q M h N d : Nat) : window (K:=K) q M h (N+1) d=window (K:=K) q M (q*h) N d := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    simp only [window,ih,Nat.pow_succ q (N+1),Nat.mul_assoc]

private theorem shift_tail (q M h N d : Nat) : window (K:=K) q M h (N+1) (d+1) =
    window (K:=K) q M (q*h) N d*bin (q^(N+1)*(q^(d+1)*h)-M) := by
  rw [snoc_window,shift_window,Nat.pow_succ q (N+1),Nat.pow_succ q d]
  congr 3
  ac_rfl


private theorem cost {q : Nat} (hq : 1<q) (h d N : Nat) (hn : d≤N) :
    ellDegree q N*((q-1)*h)+valueOrder q (q*h) d=
      valueOrder q h (d+1)+(q^(N+1)*h-q^(d+1)*h) := by
  have major := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by omega : 0<q) (show d+1≤N+1 by omega))
  have e (k : Nat) : q*h+ellDegree q k*((q-1)*h)=q^(k+1)*h := by
    have ht := Nat.add_mul q ((q-1)*ellDegree q k) h
    rw [ell_geom hq k] at ht
    rw [ht]; ac_rfl
  rw [valueOrder]
  have e1:=e N
  have e2:=e d
  omega

private theorem early_window {q : Nat} (hq : 1<q) (h d N : Nat) (hn : N<d+1) :
    window (K:=K) q (q^(d+1)*h) h N (d+1)=0 := by
  have e := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by omega : 0<q) (show N+1≤d+1 by omega))
  rw [window,Nat.sub_eq_zero_of_le e,bin_zero,zero_mul]

private theorem transfer {p q f Q w i j : Nat} (hq : 1<q) (eq : q=p^f)
    (fr : Frobenius K p) (hQ : 2≤Q) (hw : w+p^i=p^j) (he : q-1∣w) :
    seriesPow (nodeUnit (K:=K) Q) w*bin (Q*(p^j)-p^j)=bin ((Q-1)*p^i) := by
  have e : Q*p^j-p^j=p^j*(Q-1) := by rw [Nat.mul_comm (p^j),Nat.sub_mul,Nat.one_mul]
  have neg : seriesPow (-1:Series K) w=1 := by
    obtain ⟨r,er⟩ := he
    rw [er,pow_mul,neg_period hq eq fr,pow_one]
  rw [e,←bin_pow fr,←hw,pow_sum,←mul_assoc,←pow_product,node_bin hQ,neg,one_mulS,
    bin_pow fr,Nat.mul_comm (p^i) (Q-1)]

private theorem update_series {p q f i d N : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p) (hd : d≤N) :
    let h := p^i
    let M := q^(d+1)*h
    let w := (word q h (d+1)).sum
    let v := valueOrder q h (d+1)
    let T := window q M (q*h) N d
    (X v*window q M h N (d+1))*seriesPow (unit q N) w +
      bin (M-h)*degreeFactor (K:=K) q N ((q-1)*h)*((X (valueOrder q (q*h) d)*T)*seriesPow (unit q N) (word q (q*h) d).sum) =
    (X v*window q M h (N+1) (d+1))*seriesPow (unit q (N+1)) w := by
  intro h M w v T
  let B := q^(N+1)*h-M
  let Z := X v*T*seriesPow (unit (K:=K) q N) w
  have hm : M=p^(f*(d+1)+i) := by rw [Nat.pow_add,Nat.pow_mul,←eq]
  have hM : h≤M := by
    dsimp [M]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (Nat.pow_pos (by omega : 0<q) : 1≤q^(d+1))
  have hN : M≤q^(N+1)*h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<q) (by omega))
  have hQ : h≤q^(N+1)*h := Nat.le_trans hM hN
  have be : B+(M-h)=(q^(N+1)-1)*h := by dsimp [B]; rw [Nat.sub_mul,Nat.one_mul]; omega
  have hv : ((q-1)*h)*ellDegree q N+valueOrder q (q*h) d=v+B := by simpa only [v,B,M,Nat.mul_comm ((q-1)*h) (ellDegree q N)] using cost hq h d N hd
  have hp : seriesPow (unit (K:=K) q N) ((q-1)*h)*seriesPow (unit q N) (word q (q*h) d).sum =
      seriesPow (unit q N) w := (pow_sum ..).symm
  have ht : seriesPow (nodeUnit (K:=K) (q^(N+1))) w*
        bin (q^(N+1)*M-M)=bin ((q^(N+1)-1)*h) := by
    rw [hm]; exact transfer hq eq fr (by have e := Nat.pow_le_pow_right (by omega : 0<q) (show 1≤N+1 by omega); rw [Nat.pow_one] at e; omega)
      ((word_weight hq h (d+1)).trans hm) (even_weight q h (d+1))
  have inc : bin (M-h)*degreeFactor (K:=K) q N ((q-1)*h)*((X (valueOrder q (q*h) d)*T)*seriesPow (unit q N) (word q (q*h) d).sum)=
      Z*(X B*bin (M-h)) := by
    rw [degreeFactor_split]
    calc
      _ = (X (((q-1)*h)*ellDegree q N)*X (valueOrder q (q*h) d))*
        (seriesPow (unit q N) ((q-1)*h)*seriesPow (unit q N) (word q (q*h) d).sum)*T*bin (M-h) := by ac_rfl
      _ = _ := by rw [←X_add,hv,X_add,hp]; unfold Z; ac_rfl
  have old : (X v*window q M h N (d+1))*seriesPow (unit q N) w=Z*bin B := by
    change (X v*(bin B*T))*seriesPow (unit q N) w=_
    unfold Z; ac_rfl
  rw [old,inc,←mul_add,bin_merge,be,←ht,shift_tail,unit,pow_product]
  unfold Z T M
  ac_rfl

/-- Closed finite-cutoff product for every geometric word, including
the vanishing cutoffs shorter than its depth. -/
theorem geometric_cutoff {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p) (i d N : Nat) :
    let h := p^i
    let M := q^d*h
    fixed (K:=K) q M h d*cutoff (degreeFactor (K:=K) q) N (word q h d)=
      (X (valueOrder q h d)*window q M h N d)*seriesPow (unit q N) (word q h d).sum := by
  induction d generalizing i N with
  | zero =>
    dsimp only [fixed,word,cutoff,valueOrder,window,List.sum_nil,seriesPow]
    rw [mul_one,mul_one,mul_one]; rfl
  | succ d ih =>
    intro h M
    have hx : p^(f+i)=q*h := by rw [Nat.pow_add,←eq]
    have hM : q^d*(q*h)=M := by dsimp [M]; rw [Nat.pow_succ,Nat.mul_assoc]
    have early (D : Nat) (hl : D<d+1) :
        fixed q M h (d+1)*cutoff (degreeFactor (K:=K) q) D (word q h (d+1))=
        (X (valueOrder q h (d+1))*window q M h D (d+1))*seriesPow (unit q D) (word q h (d+1)).sum := by
      rw [cutoff_eq_zero_of_lt_length _ _ _ (by simpa [word_length] using hl),
        early_window hq h d D hl,mul_zero,mul_zero,zero_mul]
    induction N with
    | zero => exact early 0 (by omega)
    | succ N prev =>
      by_cases e : N+1<d+1
      · exact early _ e
      · have tail := ih (f+i) N
        dsimp only at tail
        rw [hx,hM] at tail
        change fixed q M h (d+1)*(cutoff _ N (word q h (d+1))+degreeFactor q N ((q-1)*h)*
          cutoff _ N (word q (q*h) d))=_
        rw [mul_add,prev]
        have group (F : Series K) : fixed q M h (d+1)*(degreeFactor q N ((q-1)*h)*F)=
            bin (M-h)*degreeFactor (K:=K) q N ((q-1)*h)*(fixed q M (q*h) d*F) := by
          change (bin (M-h)*fixed q M (q*h) d)*(degreeFactor q N ((q-1)*h)*F)=_
          ac_rfl
        rw [group,tail]
        exact update_series (i:=i) hq eq fr (by omega : d≤N)



private def Agree (j : Nat) (F G : (Series K)) := ∀ n, n≤j → F.coeff n=G.coeff n

omit [CutoffRing K] in
private theorem agree_refl (j : Nat) (F : (Series K)) : Agree j F F := fun _ _ => rfl
private theorem agree_mul {j : Nat} {A B C D : Series K} (h : Agree j A B) (g : Agree j C D) :
    Agree j (A*C) (B*D) := by
  intro n hn
  change sumBelow (K:=K) (n+1) (fun i => A.coeff i.val*C.coeff (n-i.val)) =
    sumBelow (n+1) (fun i => B.coeff i.val*D.coeff (n-i.val))
  apply congrArg (sumBelow (K:=K) (n+1)); funext i
  change A.coeff i.val*C.coeff (n-i.val)=B.coeff i.val*D.coeff (n-i.val)
  rw [h _ (by omega),g _ (by omega)]

private theorem agree_pow {j : Nat} {F G : Series K} (h : Agree j F G) (n : Nat) :
    Agree j (seriesPow F n) (seriesPow G n) := by
  induction n with
  | zero => exact agree_refl _ _
  | succ n ih => exact agree_mul h ih

private theorem agree_bin {j e : Nat} (h : j<e) : Agree j (bin (K:=K) e) 1 := by
  intro n hn
  change (1:Series K).coeff n-(if n=e then (1:K) else 0)=(1:Series K).coeff n
  rw [if_neg (by omega),sub_eq_add_neg]
  have hz := add_neg (0:K)
  rw [zero_add] at hz
  rw [hz,add_zero]

private theorem growth {q : Nat} (hq : 1<q) (n : Nat) : n<q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := Nat.mul_le_mul_left (q^n) (show 2≤q by omega)
    rw [Nat.pow_succ]; omega

private theorem window_one {q : Nat} (hq : 1<q) (M h N d j : Nat) (hh : 0<h) (hN : j+M<N) : Agree j (window (K:=K) q M h N d) 1 := by
  induction d generalizing h with
  | zero => exact agree_refl _ _
  | succ d ih =>
    have lo := Nat.le_mul_of_pos_right (q^(N+1)) hh
    have gr := growth hq (N+1)
    have hb : j<q^(N+1)*h-M := by omega
    simpa only [window,mul_one] using agree_mul (agree_bin hb) (ih (q*h) (Nat.mul_pos (by omega) hh))

private abbrev C (q N : Nat) (I : List Nat) := cutoff (degreeFactor (K:=K) q) N I
private abbrev L (q : Nat) (I : List Nat) := li (K:=K) q I

private theorem stable_word {q : Nat} (hq : 1<q) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (I : List Nat) (hpos : ∀ a∈I, 0<a) (N j : Nat) (hl : j<N) :
    Agree j (C (K:=K) q N I) (L q I) := by
  cases I with
  | nil => intro n hn; rfl
  | cons a I =>
    intro n hn
    exact li_coefficient_stable (q:=q) (K:=K) (by omega) hOne hd I
      (hpos a (List.mem_cons_self ..)) (by omega)

theorem word_positive {q h : Nat} (hq : 1<q) (hh : 0<h) (d : Nat) : ∀ a∈word q h d, 0<a := by
  induction d generalizing h with
  | zero => simp [word]
  | succ d ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact Nat.mul_pos (by omega) hh
    · exact ih (Nat.mul_pos (by omega) hh : 0<q*h) a mem


private theorem single_finite {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p) (N : Nat) :
    bin (q-1)*C q N [q-1]=bin (q^(N+1)-q)*seriesPow (unit (K:=K) q N) (q-1) := by
  have h := geometric_cutoff hq eq fr 0 1 N
  simpa only [Nat.pow_zero,Nat.pow_one,Nat.mul_one,fixed,word,valueOrder,ellDegree,Nat.zero_mul,
    Nat.zero_add,window,List.sum_cons,List.sum_nil,Nat.add_zero,
    show X (K:=K) 0=1 from rfl,mul_one,one_mulS] using h

private theorem unit_limit {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (N j : Nat) (hl : j+q<N) :
    Agree j (seriesPow (unit q N) (q-1)) (bin (q-1)*L (K:=K) q [q-1]) := by
  have big := growth hq (N+1)
  have u : Agree j (bin (q^(N+1)-q)*seriesPow (unit (K:=K) q N) (q-1)) (seriesPow (unit q N) (q-1)) := by
    simpa [one_mulS] using agree_mul (agree_bin (K:=K) (by omega : j<q^(N+1)-q)) (agree_refl j (seriesPow (unit q N) (q-1)))
  have ps : ∀ a ∈ [q-1], 0<a := by intro a ha; rw [List.mem_singleton.mp ha]; omega
  have ff := agree_mul (agree_refl j (bin (K:=K) (q-1))) (stable_word hq hOne hd [q-1] ps N j (by omega))
  intro n hn
  exact (u n hn).symm.trans ((congrArg (fun A : Series K => A.coeff n) (single_finite hq eq fr N).symm).trans (ff n hn))

theorem geometric_evaluation {p q f : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (i d : Nat) :
    let h := p^i
    let M := q^d*h
    fixed (K:=K) q M h d*L q (word q h d)=
      X (valueOrder q h d)*seriesPow (bin (q-1)*L q [q-1]) ((word q h d).sum/(q-1)) := by
  intro h M
  apply Series.ext; funext j
  let N := j+M+q+1
  have hh : 0<h := Nat.pow_pos (by omega)
  have li' := stable_word hq hOne hd (word q h d) (word_positive hq hh d) N j (by dsimp [N]; omega)
  have lhs := agree_mul (agree_refl j (fixed q M h d)) li'
  have u := unit_limit hq eq fr hOne hd N j (by dsimp [N]; omega)
  have v := window_one (K:=K) hq M h N d j hh (by dsimp [N]; omega)
  have wdiv := even_weight q h d
  have wp := Nat.mul_div_cancel' wdiv
  have hu := agree_pow u ((word q h d).sum/(q-1))
  rw [←pow_mul, wp] at hu
  have rhs := agree_mul (agree_mul (agree_refl j (X (valueOrder q h d))) v) hu
  rw [mul_one] at rhs
  exact (lhs j (Nat.le_refl _)).symm.trans
    ((congrArg (fun A : Series K => A.coeff j) (geometric_cutoff hq eq fr i d N)).trans (rhs j (Nat.le_refl _)))


/-- Rational proportionality, with finite polynomial representatives and a
denominator whose constant coefficient is one. -/
def RationalMultiple (F G : Series K) : Prop :=
  ∃ D P : Series K, ∃ d p : Nat, Bounded D d ∧ Bounded P p ∧ D.coeff 0=1 ∧ D*F=P*G

/-- An explicit period-power formulation, using Li(q−1) in weight q−1. -/
def Eulerian (K : Type u) [CutoffRing K] (q : Nat) (I : List Nat) :=
  q-1∣I.sum ∧ RationalMultiple (L (K:=K) q I) (seriesPow (L q [q-1]) (I.sum/(q-1)))

private theorem neg_zeroK : -(0:K)=0 := by
  have h := add_neg (0:K)
  simpa only [zero_add] using h

private theorem bin_constant {n : Nat} (hn : 0<n) : (bin (K:=K) n).coeff 0=1 := by
  change (1:K)-(if 0=n then 1 else 0)=1
  rw [if_neg (by omega),sub_eq_add_neg,neg_zeroK,add_zero]

private theorem bin_bounded (n : Nat) : Bounded (bin (K:=K) n) n := by
  intro j hj
  change (if j=0 then 1 else 0)-(if j=n then 1 else 0)=(0:K)
  rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]

theorem fixed_polynomial (q M h d : Nat) : Bounded (fixed (K:=K) q M h d) (d*M) := by
  induction d generalizing h with
  | zero => simpa only [Nat.zero_mul] using bounded_X (K:=K) 0
  | succ d ih =>
    rw [fixed,Nat.succ_mul d M,Nat.add_comm (d*M) M]
    apply bounded_mul _ (ih (q*h))
    exact fun n hn => bin_bounded (M-h) n (by omega)

theorem fixed_constant {q h : Nat} (hq : 1<q) (hh : 0<h) (d : Nat) :
    (fixed (K:=K) q (q^d*h) h d).coeff 0=1 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    have gt : h<q^(d+1)*h := by
      have h' := growth hq (d+1)
      simpa using Nat.mul_lt_mul_of_pos_right (show 1<q^(d+1) by omega) hh
    rw [fixed,mul_constant,bin_constant (by omega),Nat.pow_succ,Nat.mul_assoc,
      ih (Nat.mul_pos (by omega) hh),mul_one]

theorem word_geom (q h n : Nat) : geometric q ((q-1)*h) n=word q h (n+1) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change ((q-1)*h)::geometric q (q*((q-1)*h)) n=((q-1)*h)::word q (q*h) (n+1)
    rw [show q*((q-1)*h)=(q-1)*(q*h) by ac_rfl,ih]

/-- Every ordinary geometric family is Eulerian on the actual unit values.
For q>2 the inductive classification has only this one family. -/
theorem ordinary_euler {p q f : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (i n : Nat) :
    Eulerian K q (geometric q ((q-1)*p^i) n) := by
  rw [word_geom]
  let w := (word q (p^i) (n+1)).sum/(q-1)
  have hp' : 0<p^i := Nat.pow_pos (by omega)
  refine ⟨even_weight .., fixed q (q^(n+1)*p^i) (p^i) (n+1),
    X (valueOrder q (p^i) (n+1))*seriesPow (bin (q-1)) w,_,_,
    fixed_polynomial _ _ _ _,bounded_mul (bounded_X _) (bounded_pow (bin_bounded _) _),
    fixed_constant hq hp' _,?_⟩
  rw [geometric_evaluation hp hq eq fr hOne hd i (n+1),pow_product,mul_assoc]

theorem family_euler_of_frobenius {p q f i n : Nat} {E : List Nat} (hp : 1<p) (hq : 2<q)
    (eq : q=p^f) (fr : Frobenius K p) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (h : Family p q i n E) : Eulerian K q E := by
  cases h with
  | ordinary => exact ordinary_euler hp (by omega) eq fr hOne hd i n
  | binary e => omega


theorem frobenius_of_characteristic {p : Nat} (hp : 1<p) (ch : PacketCoefficients.HasCharacteristic p K)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) : Frobenius K p := by
  intro x y
  have h := FieldFrobenius.series_pow_add_prime_power hp ch hd 1 (x-y) y
  rw [Nat.pow_one,subadd] at h
  apply cancel (z:=seriesPow y p)
  rw [←h,subadd]

/-- Over a finite coefficient field, Frobenius and exact characteristic
follow from its prime-power cardinality. -/
theorem family_euler_of_two_lt (A : Alphabet K) {p f i n : Nat} {E : List Nat}
    (hp : FieldMoments.PrimeBase p) (hq : 2<A.elems.length)
    (size : A.elems.length=p^f) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (h : Family p A.elems.length i n E) :
    Eulerian K A.elems.length E := by
  have ch := FieldMoments.characteristic_of_prime_power A hOne hd hp size
  exact family_euler_of_frobenius hp.1 hq size (frobenius_of_characteristic hp.1 ch hd) hOne hd h

/-- Finite Carlitz units converge coefficientwise to the normalized period
in every weight divisible by q−1, after multiplication by an arbitrary series. -/
theorem unit_limit_weight {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (k N j : Nat) (c : Series K) (hN : j+q<N) :
    (seriesPow (unit q N) ((q-1)*k)*c).coeff j =
      (seriesPow ((1-X (q-1))*L (K:=K) q [q-1]) k*c).coeff j := by
  rw [pow_mul]
  exact agree_mul (agree_pow (unit_limit hq eq fr hOne hd N j hN) k) (agree_refl j c) j (Nat.le_refl _)

/-- The sign in the leading critical coboundary coefficient is +1. -/
theorem critical_sign {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p) (k : Nat) :
    seriesPow (-1:Series K) ((q-1)*k)=1 := by rw [pow_mul,neg_period hq eq fr,pow_one]

end MZV.Carlitz.Analytic.Geometric


