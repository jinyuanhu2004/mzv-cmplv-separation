import CarlitzAnalytic
import CarlitzComparison
import BinaryFrobenius

/-! Geometric binary Eulerian indices, by explicit finite Carlitz cutoffs.
All polynomial products below are expressed in x=1/θ. -/
namespace MZV.Carlitz.Analytic.BinaryFamilies
open Thakur CutoffRing MZV.Thakur.Binary
abbrev S := Series (Fin 2)
local instance : Std.Associative (fun a b : S => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : S => a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : S => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : S => a+b) := ⟨add_comm⟩

def bin (k : Nat) : S := 1+X k

private theorem double_zero (F : S) : F+F=0 := by
  apply Series.ext; funext n
  exact (by decide : ∀ a : Fin 2, a+a=0) (F.coeff n)

private theorem bin_zero : bin 0=0 := double_zero 1

private theorem bin_pow (j k : Nat) : seriesPow (bin k) (2^j)=bin (2^j*k) := by
  induction j with
  | zero => simp [seriesPow,mul_one]
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_two,pow_sum,ih]
    unfold bin
    have sq (T : S) : (1+T)*(1+T)=1+T*T := by
      rw [add_mul,mul_add,mul_add,mul_one,one_mulS,mul_one,
        show (1+T)+(T+T*T)=(1+(T+T))+(T*T) by ac_rfl,double_zero,add_zero]
    rw [sq,←X_add, Nat.add_mul]

private theorem node_bin {Q : Nat} (hQ : 2≤Q) :
    nodeUnit (K:=Fin 2) Q*bin (Q-1)=1 := by
  have h : bin (Q-1)=nodePoly (K:=Fin 2) Q := by
    rw [←atNode_eq hQ,atNode,bin,sub_eq_add_neg,add_comm]
    rfl
  rw [h,mul_comm,node_cancel]

private theorem bin_merge (i j : Nat) : bin i + X i*bin j=bin (i+j) := by
  rw [bin,bin,bin,mul_add,mul_one,←X_add]
  calc
    _ = (1+(X (K:=Fin 2) i+X i))+X (i+j) := by ac_rfl
    _ = _ := by rw [double_zero,add_zero]

/-- The d-letter word (h,2h,…,2^(d−1)h). -/
def word (h : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => h::word (2*h) d

private theorem word_length (h d : Nat) : (word h d).length=d := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih => simp [word,ih]

private theorem word_weight (h d : Nat) : (word h d).sum+h=2^d*h := by
  induction d generalizing h with
  | zero => simp [word]
  | succ d ih =>
    have w := ih (2*h)
    rw [Nat.pow_succ,Nat.mul_assoc]
    simp only [word,List.sum_cons]
    omega

/-- Ord at the infinity place, computed on the staircase degree chain. -/
def valueOrder (h : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => ellDegree 2 r*h+valueOrder (2*h) r

/-- The polynomial denominator obtained by successively removing heads. -/
def fixed (M h : Nat) : Nat → S
  | 0 => 1
  | r+1 => bin (M-h)*fixed M (2*h) r

/-- Node-dependent factors in the normalized strict-cutoff formula. -/
def window (M h N : Nat) : Nat → S
  | 0 => 1
  | r+1 => bin (2^(N+1)*h-M)*window M (2*h) N r

private theorem snoc_window (M h N d : Nat) :
    window M h N (d+1)=window M h N d*bin (2^(N+1)*(2^d*h)-M) := by
  induction d generalizing h with
  | zero => simp [window,mul_one,one_mulS]
  | succ d ih =>
    change bin _*window M (2*h) N (d+1) = (bin _*window M (2*h) N d)*_
    rw [ih,Nat.pow_succ 2 d,Nat.mul_assoc (2^d) 2 h,mul_assoc]

private theorem shift_window (M h N d : Nat) : window M h (N+1) d=window M (2*h) N d := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    simp only [window,ih,Nat.pow_succ 2 (N+1),Nat.mul_assoc]

private theorem shift_tail (M h N d : Nat) : window M h (N+1) (d+1) =
    window M (2*h) N d*bin (2^(N+1)*(2^(d+1)*h)-M) := by
  rw [snoc_window,shift_window,Nat.pow_succ 2 (N+1),Nat.pow_succ 2 d]
  congr 3
  ac_rfl

private theorem cost (h d N : Nat) (hn : d≤N) :
    ellDegree 2 N*h+valueOrder (2*h) d=
      valueOrder h (d+1)+(2^(N+1)*h-2^(d+1)*h) := by
  have major := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide : 0<2)
    (show d+1≤N+1 by omega))
  have e (k : Nat) : 2*h+ellDegree 2 k*h=2^(k+1)*h := by
    rw [←Nat.add_mul,←ell_geom (by decide : 1<2) k]; simp
  rw [valueOrder]
  have e1:=e N
  have e2:=e d
  omega

private theorem early_window (h d N : Nat) (hn : N<d+1) :
    window (2^(d+1)*h) h N (d+1)=0 := by
  have e := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide : 0<2) (show N+1≤d+1 by omega))
  rw [window,Nat.sub_eq_zero_of_le e,bin_zero,zero_mul]


private theorem transfer {Q w i j : Nat} (hq : 2≤Q) (hw : w+2^i=2^j) :
    seriesPow (nodeUnit (K:=Fin 2) Q) w*bin (Q*(2^j)-2^j)=bin ((Q-1)*2^i) := by
  have e : Q*2^j-2^j=2^j*(Q-1) := by rw [Nat.mul_comm (2^j),Nat.sub_mul,Nat.one_mul]
  rw [e,←bin_pow,←hw,pow_sum,←mul_assoc,←pow_product,node_bin hq,pow_one,one_mulS,
    bin_pow,Nat.mul_comm (2^i) (Q-1)]

private theorem update_series {i d N : Nat} (hd : d≤N) :
    let h := 2^i
    let M := 2^(d+1)*h
    let w := (word h (d+1)).sum
    let v := valueOrder h (d+1)
    let T := window M (2*h) N d
    (X v*window M h N (d+1))*seriesPow (unit 2 N) w +
      bin (M-h)*degreeFactor 2 N h*((X (valueOrder (2*h) d)*T)*seriesPow (unit 2 N) (word (2*h) d).sum) =
    (X v*window M h (N+1) (d+1))*seriesPow (unit 2 (N+1)) w := by
  intro h M w v T
  let B := 2^(N+1)*h-M
  let Z := X v*T*seriesPow (unit (K:=Fin 2) 2 N) w
  have hm : M=2^((d+1)+i) := (Nat.pow_add ..).symm
  have hM : h≤M := by
    dsimp [M]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (Nat.pow_pos (by decide : 0<2) : 1≤2^(d+1))
  have hN : M≤2^(N+1)*h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hQ : h≤2^(N+1)*h := Nat.le_trans hM hN
  have be : B+(M-h)=(2^(N+1)-1)*h := by dsimp [B]; rw [Nat.sub_mul,Nat.one_mul]; omega
  have hv : h*ellDegree 2 N+valueOrder (2*h) d=v+B := by simpa [h,M,v,B,Nat.mul_comm h] using cost h d N hd
  have hp : seriesPow (unit (K:=Fin 2) 2 N) h*seriesPow (unit 2 N) (word (2*h) d).sum =
      seriesPow (unit 2 N) w := (pow_sum ..).symm
  have ht : seriesPow (nodeUnit (K:=Fin 2) (2^(N+1))) w*
        bin (2^(N+1)*M-M)=bin ((2^(N+1)-1)*h) := by
    rw [hm]; exact transfer (by have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤N+1 by omega); simpa using this)
      ((word_weight h (d+1)).trans hm)
  have inc : bin (M-h)*degreeFactor 2 N h*((X (valueOrder (2*h) d)*T)*seriesPow (unit 2 N) (word (2*h) d).sum)=
      Z*(X B*bin (M-h)) := by
    rw [degreeFactor_split]
    calc
      _ = (X (h*ellDegree 2 N)*X (valueOrder (2*h) d))*
        (seriesPow (unit 2 N) h*seriesPow (unit 2 N) (word (2*h) d).sum)*T*bin (M-h) := by ac_rfl
      _ = _ := by rw [←X_add,hv,X_add,hp]; unfold Z; ac_rfl
  have old : (X v*window M h N (d+1))*seriesPow (unit 2 N) w=Z*bin B := by
    change (X v*(bin B*T))*seriesPow (unit 2 N) w=_
    unfold Z; ac_rfl
  rw [old,inc,←mul_add,bin_merge,be,←ht,shift_tail,unit,pow_product]
  unfold Z T M
  ac_rfl

/-- Closed finite-cutoff product for every binary geometric word, including
the vanishing cutoffs shorter than its depth. -/
theorem geometric_cutoff (i d N : Nat) :
    let h := 2^i
    let M := 2^d*h
    fixed M h d*cutoff (degreeFactor (K:=Fin 2) 2) N (word h d)=
      (X (valueOrder h d)*window M h N d)*seriesPow (unit 2 N) (word h d).sum := by
  induction d generalizing i N with
  | zero =>
    dsimp only [fixed,word,cutoff,valueOrder,window,List.sum_nil,seriesPow]
    rw [mul_one,mul_one,mul_one]; rfl
  | succ d ih =>
    intro h M
    have hx : 2^(i+1)=2*h := by rw [Nat.pow_succ,Nat.mul_comm]
    have hM : 2^d*(2*h)=M := by dsimp [M]; rw [Nat.pow_succ,Nat.mul_assoc]
    have early (D : Nat) (hl : D<d+1) :
        fixed M h (d+1)*cutoff (degreeFactor (K:=Fin 2) 2) D (word h (d+1))=
        (X (valueOrder h (d+1))*window M h D (d+1))*seriesPow (unit 2 D) (word h (d+1)).sum := by
      rw [cutoff_eq_zero_of_lt_length _ _ _ (by simpa [word_length] using hl),
        early_window h d D hl,mul_zero,mul_zero,zero_mul]
    induction N with
    | zero => exact early 0 (by omega)
    | succ N prev =>
      by_cases e : N+1<d+1
      · exact early _ e
      · have tail := ih (i+1) N
        dsimp only at tail
        rw [hx,hM] at tail
        change fixed M h (d+1)*(cutoff _ N (word h (d+1))+degreeFactor 2 N h*
          cutoff _ N (word (2*h) d))=_
        rw [mul_add,prev]
        have group (F : S) : fixed M h (d+1)*(degreeFactor 2 N h*F)=
            bin (M-h)*degreeFactor 2 N h*(fixed M (2*h) d*F) := by
          change (bin (M-h)*fixed M (2*h) d)*(degreeFactor 2 N h*F)=_
          ac_rfl
        rw [group,tail]
        exact update_series (i:=i) (by omega : d≤N)


private def Agree (j : Nat) (F G : S) := ∀ n, n≤j → F.coeff n=G.coeff n

private theorem agree_refl (j : Nat) (F : S) : Agree j F F := fun _ _ => rfl
private theorem agree_mul {j : Nat} {A B C D : S} (h : Agree j A B) (g : Agree j C D) :
    Agree j (A*C) (B*D) := by
  intro n hn
  change sumBelow (K:=Fin 2) (n+1) (fun i => A.coeff i.val*C.coeff (n-i.val)) =
    sumBelow (n+1) (fun i => B.coeff i.val*D.coeff (n-i.val))
  apply congrArg (sumBelow (K:=Fin 2) (n+1)); funext i
  change A.coeff i.val*C.coeff (n-i.val)=B.coeff i.val*D.coeff (n-i.val)
  rw [h _ (by omega),g _ (by omega)]

private theorem agree_pow {j : Nat} {F G : S} (h : Agree j F G) (n : Nat) :
    Agree j (seriesPow F n) (seriesPow G n) := by
  induction n with
  | zero => exact agree_refl _ _
  | succ n ih => exact agree_mul h ih

private theorem agree_bin {j e : Nat} (h : j<e) : Agree j (bin e) 1 := by
  intro n hn
  change (1:S).coeff n+(if n=e then (1:Fin 2) else 0)=(1:S).coeff n
  rw [if_neg (by omega),add_zero]

private theorem growth (n : Nat) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem window_one (M h N d j : Nat) (hh : 0<h) (hN : j+M<N) : Agree j (window M h N d) 1 := by
  induction d generalizing h with
  | zero => exact agree_refl _ _
  | succ d ih =>
    have lo := Nat.le_mul_of_pos_right (2^(N+1)) hh
    have gr := growth (N+1)
    have hb : j<2^(N+1)*h-M := by omega
    simpa only [window,mul_one] using agree_mul (agree_bin hb) (ih (2*h) (by omega))

private abbrev C (N : Nat) (I : List Nat) := cutoff (degreeFactor (K:=Fin 2) 2) N I
private abbrev L (I : List Nat) := li (K:=Fin 2) 2 I

private theorem stable_word (I : List Nat) (hpos : ∀ a∈I, 0<a) (N j : Nat) (hl : j<N) :
    Agree j (C N I) (L I) := by
  cases I with
  | nil => intro n hn; rfl
  | cons a I =>
    intro n hn
    exact li_coefficient_stable (q:=2) (K:=Fin 2) (by decide) (by decide) (by decide) I
      (hpos a (List.mem_cons_self ..)) (by omega)

private theorem word_positive {h : Nat} (hh : 0<h) (d : Nat) : ∀ a∈word h d, 0<a := by
  induction d generalizing h with
  | zero => simp [word]
  | succ d ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact hh
    · exact ih (by omega : 0<2*h) a mem

private theorem single_finite (N : Nat) :
    bin 1*C N [1]=bin (2^(N+1)-2)*unit 2 N := by
  have h := geometric_cutoff 0 1 N
  simpa only [Nat.pow_zero,Nat.pow_one,Nat.mul_one,fixed,bin,word,valueOrder,ellDegree,
    Nat.zero_add,Nat.reduceSub,window,List.sum_cons,List.sum_nil,Nat.add_zero,seriesPow,
    show X (K:=Fin 2) 0=1 from rfl,mul_one,one_mulS] using h

/-- The normalized denominator units tend coefficientwise to
(1+x)Li(1). No independent period element needs to be adjoined. -/
private theorem unit_limit (N j : Nat) (hl : j+2<N) :
    Agree j (unit 2 N) (bin 1*L [1]) := by
  have big := growth (N+1)
  have u : Agree j (bin (2^(N+1)-2)*unit 2 N) (unit 2 N) := by
    simpa [one_mulS] using agree_mul (agree_bin (by omega : j<2^(N+1)-2)) (agree_refl j (unit 2 N))
  have f := agree_mul (agree_refl j (bin 1))
    (stable_word [1] (by intro a ha; simp [List.mem_singleton.mp ha]) N j (by omega))
  intro n hn
  exact (u n hn).symm.trans ((congrArg (fun A : S => A.coeff n) (single_finite N).symm).trans (f n hn))

/-- Exact limit formula for every binary geometric family member. In
particular its ratio to Li(1)^weight is a rational function in x. -/
theorem geometric_evaluation (i d : Nat) :
    let h := 2^i
    let M := 2^d*h
    fixed M h d*L (word h d)=X (valueOrder h d)*seriesPow (bin 1*L [1]) (word h d).sum := by
  intro h M
  apply Series.ext; funext j
  let N := j+M+3
  have li' := stable_word (word h d) (word_positive (Nat.pow_pos (by decide)) d) N j (by dsimp [N]; omega)
  have lhs := agree_mul (agree_refl j (fixed M h d)) li'
  have u := unit_limit N j (by dsimp [N]; omega)
  have v := window_one M h N d j (Nat.pow_pos (by decide)) (by dsimp [N]; omega)
  have rhs := agree_mul (agree_mul (agree_refl j (X (valueOrder h d))) v) (agree_pow u (word h d).sum)
  rw [mul_one] at rhs
  exact (lhs j (Nat.le_refl _)).symm.trans
    ((congrArg (fun A : S => A.coeff j) (geometric_cutoff i d N)).trans (rhs j (Nat.le_refl _)))


private theorem repeated_update {i r N : Nat} (hn : r+1≤N) :
    let h := 2^i
    let M := 2^(r+1)*h
    let v := valueOrder h (r+1)
    let V := v+(2*M-2*h)
    let E := word h (r+1)
    let B := 2^(N+1)*h-2*M
    (X V*window M h N (r+1)*bin B)*seriesPow (unit 2 N) M +
      bin M*degreeFactor 2 N h*((X v*window M h N (r+1))*seriesPow (unit 2 N) E.sum) =
      (X V*window M h (N+1) (r+1)*bin (2^(N+1+1)*h-2*M))*seriesPow (unit 2 (N+1)) M := by
  intro h M v V E B
  let t := 2^(N+1)*h-M
  let Z := X V*window M h N (r+1)*seriesPow (unit (K:=Fin 2) 2 N) M
  have hm : M=2^((r+1)+i) := (Nat.pow_add ..).symm
  have hm' : h≤M := by
    dsimp [M]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (Nat.pow_pos (by decide : 0<2) : 1≤2^(r+1))
  have hQ : 2*M≤2^(N+1)*h := by
    have hle := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide : 0<2) (show r+1+1≤N+1 by omega))
    simpa only [M,Nat.pow_succ 2 (r+1),Nat.mul_comm (2^(r+1)) 2, Nat.mul_assoc] using hle
  have cst : h*ellDegree 2 N+v=V+B := by
    have e := congrArg (fun a => a*h) (ell_geom (by decide : 1<2) N)
    change (2+(2-1)*ellDegree 2 N)*h=2^(N+1)*h at e
    simp only [Nat.reduceSub,Nat.one_mul,Nat.add_mul] at e
    rw [Nat.mul_comm h]
    dsimp [V,B]; omega
  have weight : h+E.sum=M := (Nat.add_comm ..).trans (word_weight h (r+1))
  have pw : seriesPow (unit (K:=Fin 2) 2 N) h*seriesPow (unit 2 N) E.sum=seriesPow (unit 2 N) M := by
    rw [←pow_sum,weight]
  have src : bin M*degreeFactor 2 N h*((X v*window M h N (r+1))*seriesPow (unit 2 N) E.sum)=
        Z*(X B*bin M) := by
    rw [degreeFactor_split]
    calc
      _ = (X (h*ellDegree 2 N)*X v)*(seriesPow (unit 2 N) h*seriesPow (unit 2 N) E.sum)*
          window M h N (r+1)*bin M := by ac_rfl
      _ = _ := by rw [←X_add,cst,X_add,pw]; unfold Z; ac_rfl
  have hb : B+M=t := by dsimp [B,t]; omega
  have scr : bin (2^(N+1+1)*h-2*M)=bin t*bin t := by
    have be : 2^(N+1+1)*h-2*M=2^1*t := by
      rw [Nat.pow_succ 2 (N+1),Nat.pow_one,Nat.mul_comm (2^(N+1)) 2,Nat.mul_assoc]
      dsimp [t]; omega
    rw [be,←bin_pow]; simp [seriesPow,mul_one]
  have transfer' : bin (2^(N+1)*M-M)*seriesPow (nodeUnit (K:=Fin 2) (2^(N+1))) M=1 := by
    have be : 2^(N+1)*M-M=M*(2^(N+1)-1) := by rw [Nat.mul_comm M,Nat.sub_mul,Nat.one_mul]
    rw [be,hm,←bin_pow,mul_comm,←pow_product,node_bin (by have := growth (N+1); omega),pow_one]
  have old : (X V*window M h N (r+1)*bin B)*seriesPow (unit 2 N) M=Z*bin B := by
    unfold Z; ac_rfl
  rw [old,src,←mul_add,bin_merge,hb,scr,shift_tail,unit,pow_product]
  have win : window M h N (r+1)=bin t*window M (2*h) N r := rfl
  unfold Z
  rw [win]
  calc
    _ = (X V*window M (2*h) N r*(bin t*bin t)*seriesPow (unit 2 N) M)*1 := by rw [mul_one]; ac_rfl
    _ = _ := by rw [←transfer']; unfold M; ac_rfl

/-- Strict cutoffs of the repeated-head family have one additional factor
relative to the ordinary geometric product. -/
theorem repeated_cutoff (i r N : Nat) :
    let h := 2^i
    let M := 2^(r+1)*h
    let E := word h (r+1)
    let V := valueOrder h (r+1)+(2*M-2*h)
    (bin M*fixed M h (r+1))*C N (h::E) =
    (X V*window M h N (r+1)*bin (2^(N+1)*h-2*M))*seriesPow (unit 2 N) M := by
  intro h M E V
  have early (n : Nat) (hl : n<r+2) :
      (bin M*fixed M h (r+1))*C n (h::E) =
        (X V*window M h n (r+1)*bin (2^(n+1)*h-2*M))*seriesPow (unit 2 n) M := by
    have hle := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide : 0<2) (show n+1≤r+1+1 by omega))
    rw [Nat.pow_succ 2 (r+1),Nat.mul_comm (2^(r+1)) 2,Nat.mul_assoc] at hle
    have hh : 2^(n+1)*h-2*M=0 := Nat.sub_eq_zero_of_le hle
    rw [show C n (h::E)=0 from cutoff_eq_zero_of_lt_length _ _ _ (by simpa [E,word_length] using hl),
      hh,bin_zero,mul_zero,mul_zero,zero_mul]
  induction N with
  | zero => exact early 0 (by omega)
  | succ N ih =>
    by_cases hN : N+1<r+2
    · exact early _ hN
    · change (bin M*fixed M h (r+1))*(C N (h::E)+degreeFactor 2 N h*C N E)=_
      rw [mul_add,ih]
      have inc (F : S) : (bin M*fixed M h (r+1))*(degreeFactor 2 N h*F)=
        bin M*degreeFactor 2 N h*(fixed M h (r+1)*F) := by ac_rfl
      rw [inc,show fixed M h (r+1)*C N E=_ from geometric_cutoff i (r+1) N]
      exact repeated_update (i:=i) (by omega : r+1≤N)

/-- Period-power evaluation of every repeated-head binary word. -/
theorem repeated_evaluation (i r : Nat) :
    let h := 2^i
    let M := 2^(r+1)*h
    let E := word h (r+1)
    let V := valueOrder h (r+1)+(2*M-2*h)
    (bin M*fixed M h (r+1))*L (h::E) = X V*seriesPow (bin 1*L [1]) M := by
  intro h M E V
  apply Series.ext; funext j
  let N := j+2*M+3
  have hh : 0<h := Nat.pow_pos (by decide)
  have ep : ∀ t∈h::E, 0<t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | e
    · exact hh
    · exact word_positive hh _ t e
  have lhs := agree_mul (agree_refl j (bin M*fixed M h (r+1))) (stable_word _ ep N j (by dsimp [N]; omega))
  have u := unit_limit N j (by dsimp [N]; omega)
  have v := window_one M h N (r+1) j hh (by dsimp [N]; omega)
  have l := Nat.le_mul_of_pos_right (2^(N+1)) hh
  have hh' := growth (N+1)
  have b := agree_bin (show j<2^(N+1)*h-2*M by dsimp [N] at *; omega)
  have rhs := agree_mul (agree_mul (agree_mul (agree_refl j (X V)) v) b) (agree_pow u M)
  simp only [mul_one] at rhs
  exact (lhs j (Nat.le_refl _)).symm.trans
    ((congrArg (fun A : S => A.coeff j) (repeated_cutoff i r N)).trans (rhs j (Nat.le_refl _)))


/-- Rationality of F/G in the binary completed field, witnessed by a
polynomial identity in x and a denominator that is a unit at x=0. -/
def RationalMultiple (F G : S) : Prop :=
  ∃ D P : S, ∃ d p : Nat, Bounded D d ∧ Bounded P p ∧ D.coeff 0=1 ∧ D*F=P*G

/-- Rational multiple of Li(1) to the weight. Li(1) is the usual binary
weight-one Carlitz value. -/
def Eulerian (I : List Nat) := RationalMultiple (L I) (seriesPow (L [1]) I.sum)

private theorem bin_constant {n : Nat} (hn : 0<n) : (bin n).coeff 0=1 := by
  change (1:Fin 2)+(if 0=n then 1 else 0)=1
  rw [if_neg (by omega),add_zero]

private theorem bin_bounded (n : Nat) : Bounded (bin n) n := by
  apply bounded_add _ (bounded_X _)
  intro k hk; exact if_neg (by omega)

private theorem fixed_polynomial (M h d : Nat) : Bounded (fixed M h d) (d*M) := by
  induction d generalizing h with
  | zero => simpa only [Nat.zero_mul] using bounded_X (K:=Fin 2) 0
  | succ d ih =>
    rw [fixed,Nat.succ_mul d M,Nat.add_comm (d*M) M]
    apply bounded_mul _ (ih (2*h))
    exact fun n hn => bin_bounded (M-h) n (by omega)

private theorem fixed_constant {h : Nat} (hh : 0<h) (d : Nat) : (fixed (2^d*h) h d).coeff 0=1 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    have gt : h<2^(d+1)*h := by
      have h' := growth (d+1)
      simpa using Nat.mul_lt_mul_of_pos_right (show 1<2^(d+1) by omega) hh
    rw [fixed,mul_constant,bin_constant (by omega),Nat.pow_succ,Nat.mul_assoc,ih (by omega)]
    rfl

private theorem eval_rational {D F : S} {v w d : Nat} (bd : Bounded D d) (hc : D.coeff 0=1)
    (eq : D*F=X v*seriesPow (bin 1*L [1]) w) : RationalMultiple F (seriesPow (L [1]) w) := by
  refine ⟨D,X v*seriesPow (bin 1) w,d,v+w,bd,?_,hc,?_⟩
  · simpa only [Nat.mul_one] using bounded_mul (bounded_X v) (bounded_pow (bin_bounded 1) w)
  · rw [eq,pow_product,mul_assoc]

private theorem word_geom (h n : Nat) : geometric 2 h n = word h (n+1) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons h) (ih (2*h))

/-- Both families in the binary classification are Eulerian for the concrete
strict Li series. This theorem receives no period relation or family
evaluation hypothesis. -/
theorem binary_family_euler {i n : Nat} {E : List Nat} (hE : Family 2 2 i n E) : Eulerian E := by
  have hh : 0<2^i := Nat.pow_pos (by decide)
  cases hE with
  | ordinary =>
    simp only [Nat.reduceSub,Nat.one_mul,word_geom,Eulerian]
    exact eval_rational (fixed_polynomial _ _ _) (fixed_constant hh (n+1)) (geometric_evaluation i (n+1))
  | binary _ =>
    simp only [word_geom,Eulerian]
    have w : (2^i::word (2^i) (n+1)).sum=2^(n+1)*2^i := by
      simpa [Nat.add_comm] using word_weight (2^i) (n+1)
    rw [w]
    have Mpos : 0<2^(n+1)*2^i := Nat.mul_pos (Nat.pow_pos (by decide)) hh
    exact eval_rational (bounded_mul (bin_bounded _) (fixed_polynomial _ _ _))
      (by rw [mul_constant,bin_constant Mpos,fixed_constant hh,mul_one])
      (repeated_evaluation i n)

end MZV.Carlitz.Analytic.BinaryFamilies


