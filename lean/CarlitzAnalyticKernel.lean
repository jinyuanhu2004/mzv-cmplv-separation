import CarlitzAnalyticGeometric

/-! Exact polynomial reduction for the single Carlitz gauge sum. In the
normalized variable Z=y/θ, the k-th coboundary is
x^(w−(q−1)k) Z^(qk) − (1−Z)^w Z^k. -/

namespace MZV.Carlitz.Analytic.Kernel
open Thakur CutoffRing

variable {K : Type u} [CutoffRing K]
local instance : Std.Associative (fun a b : Series K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Series K => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a+b) := ⟨add_comm⟩

/-- Ascending coefficient rows, with only the first b+1 included. -/
abbrev Rows (K : Type u) := Nat → Series K

private def shift (q w i n : Nat) := w*ellDegree q n-i*(q^n-1)

private theorem offset_as_shift {q w b : Nat} (hq : 1<q) (hb : b<w) (n : Nat) :
    offset q w b n=shift q w b n := by
  have e:=offset_eq hq hb n
  have hpos := Nat.pow_pos (by omega : 0<q) (n:=n)
  have h := Nat.mul_add b (q^n-1) 1
  rw [show q^n-1+1=q^n by omega,Nat.mul_one] at h
  unfold shift; omega

private theorem shift_exact {q w i : Nat} (hq : 1<q) (hi : (q-1)*i≤q*w) (n : Nat) :
    shift q w i n + i*(q^n-1)=w*ellDegree q n := by
  unfold shift
  have ex : (q-1)*ellDegree q n=q*(q^n-1) := by
    have hh:=ell_geom hq n
    have pp : 0<q^n := Nat.pow_pos (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (q^n) q] at hh
    have e:=Nat.mul_add q (q^n-1) 1
    rw [show q^n-1+1=q^n by omega,Nat.mul_one] at e
    omega
  apply Nat.sub_add_cancel
  apply Nat.le_of_mul_le_mul_left (c:=q-1) _ (by omega)
  calc
    _ = ((q-1)*i)*(q^n-1) := (Nat.mul_assoc ..).symm
    _ ≤ (q*w)*(q^n-1) := Nat.mul_le_mul_right _ hi
    _ = w*((q-1)*ellDegree q n) := by rw [ex]; ac_rfl
    _ = _ := by ac_rfl

def raw (q w n : Nat) (F : Rows K) : Nat → Series K
  | 0 => X (shift q w 0 n)*F 0
  | b+1 => X (shift q w (b+1) n)*F (b+1) + raw q w n F b

def term (q w b n : Nat) (F : Rows K) : Series K :=
  seriesPow (unit q n) w*raw q w n F b

private def oldRows (b : Nat) (F : Rows K) (j : Nat) := X (b-j)*F (b-j)

private theorem scale_raw {q w : Nat} (hq : 1<q) (n : Nat) (F : Rows K) (b : Nat) (hb : b<w) :
    numerator q w b n (oldRows b F)=X b*raw q w n F b := by
  induction b with
  | zero =>
    change X _*(X (0-0)*F (0-0))=X 0*(X _*F 0)
    rw [offset_as_shift hq hb,Nat.sub_zero]; ac_rfl
  | succ b ih =>
    have ih' := ih (by omega)
    have bq (i : Nat) (hi : i<w) : (q-1)*i≤q*w :=
      Nat.mul_le_mul (by omega) (by omega)
    have es := shift_exact hq (bq b (by omega)) n
    have et := shift_exact hq (bq (b+1) hb) n
    have pQ : 0<q^n := Nat.pow_pos (by omega)
    rw [Nat.succ_mul] at et
    have add : shift q w (b+1) n+q^n=1+shift q w b n := by omega
    have fEq : (fun j => oldRows (b+1) F (j+1))=oldRows b F := by
      funext j
      simp only [oldRows,Nat.add_sub_add_right]
    change X (offset _ _ (b+1) n)*(oldRows (b+1) F 0+ X (q^n)*horner (q^n) b (fun j => oldRows (b+1) F (j+1))) =
      X (b+1)*(X (shift q w (b+1) n)*F (b+1)+raw q w n F b)
    rw [fEq,offset_as_shift hq hb,mul_add,mul_add]
    congr 1
    · change X _*(X _*F (b+1))=X _*(X _*F (b+1))
      ac_rfl
    · rw [←mul_assoc,←X_add,add,X_add,mul_assoc]
      change X 1*(X (shift q w b n)*horner (q^n) b (oldRows b F))=_
      rw [←offset_as_shift hq (by omega : b<w)]
      change X 1*numerator q w b n (oldRows b F)=_
      rw [ih',←mul_assoc,←X_add,Nat.add_comm 1 b]

private theorem scale_term {q w b : Nat} (hq : 1<q) (hb : b<w) (n : Nat) (F : Rows K) :
    summand q w b n (oldRows b F) = X b*term q w b n F := by
  unfold summand term
  rw [scale_raw hq n F b hb]; ac_rfl

/-- Vanishing of the normalized analytic sum, stated coefficientwise so its
meaning is independent of the truncation chosen for the limit. -/
def Vanishes (q w b : Nat) (F : Rows K) : Prop :=
  ∀ j, ∃ L, ∀ N, L≤N → (degreeSum (fun n => term q w b n F) N).coeff j=0

theorem mul_dsum (G : Series K) (f : Nat → Series K) (D : Nat) :
    G*degreeSum f D=degreeSum (fun n => G*f n) D := by
  induction D with
  | zero => exact mul_zero _
  | succ D ih => rw [degreeSum,mul_add,ih,degreeSum]

private theorem scale_finite {q w b : Nat} (hq : 1<q) (hb : b<w) (D : Nat) (F : Rows K) :
    finiteSum q w b D (oldRows b F)=X b*degreeSum (fun n => term q w b n F) (D+1) := by
  rw [mul_dsum]
  unfold finiteSum
  congr 1; funext n
  exact scale_term hq hb n F

theorem reduced_vanishes {q w b m : Nat} (hq : 1<q) (hb : b<w) (F : Rows K)
    (hc : ∀ i, i≤b → Bounded (F i) m) (hz : Vanishes q w b F) :
    ∀ i, i≤b → F i=0 := by
  have bounds (i : Nat) (hi : i≤b) : Bounded (oldRows b F i) (b+m) := by
    have h := bounded_mul (bounded_X (b-i)) (hc (b-i) (by omega))
    exact fun n hn => h n (by omega)
  have hzero : gaugeSum q w b (oldRows b F)=0 := by
    apply Series.ext; funext j
    obtain ⟨L,hl⟩ := hz (j-b)
    let D := max L j
    have eq := extend_sum q w b (oldRows b F) (j:=j) (N:=j) (T:=D) (Nat.le_max_right ..) (by
      intro t ht
      have hh := offset_gap (b:=b) (w:=w) hq hb (m:=j) (N:=j) (by omega) ht
      exact summand_low (by omega) _)
    change (finiteSum q w b j (oldRows b F)).coeff j=0
    rw [←eq,scale_finite hq hb,Xcoeff]
    split
    · exact hl (D+1) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_succ D))
    · rfl
  have hh := reduced_gauge_injective hq hb _ bounds hzero
  intro i hi
  have h:=hh (b-i) (by omega)
  rw [oldRows,show b-(b-i)=i by omega] at h
  exact X_injective _ h


private def basis (k : Nat) (c : Series K) : Rows K := fun i => if i=k then c else 0

/-- Coefficients of Z^k(1−Z)^w c. -/
def denRows : Nat → Nat → Series K → Rows K
  | 0,k,c => basis k c
  | w+1,k,c => fun i => denRows w k c i - denRows w (k+1) c i

/-- A single normalized coboundary. Its action on the nodes is proved
below from the concrete Carlitz inverse factors. -/
def generator (q w k : Nat) (c : Series K) : Rows K := fun i =>
  basis (q*k) (X (w-(q-1)*k)*c) i - denRows w k c i

private def hom (r : Nat) (F : Rows K) : Nat → Series K
  | 0 => F 0
  | b+1 => F (b+1)+X r*hom r F b

private theorem ring_subzero (x : Series K) : x-0=x := by
  have hh := add_neg (0:Series K)
  rw [zero_add] at hh
  rw [sub_eq_add_neg,hh,add_zero]

private theorem ring_zerosub (x : Series K) : 0-x= -x := by rw [sub_eq_add_neg,zero_add]
private theorem ring_subself (x : Series K) : x-x=0 := by rw [sub_eq_add_neg,add_neg]

private theorem diffadd (a b c d : Series K) : (a-b)+(c-d)=(a+c)-(b+d) := by
  apply (fun {x y : Series K} (e : x+(b+d)=y+(b+d)) => show x=y by
    simpa only [add_assoc,add_neg,add_zero] using congrArg (fun t : Series K => t+ -(b+d)) e)
  have ca (x y : Series K) : (x-y)+y=x := by
    rw [sub_eq_add_neg,add_assoc,add_comm (-y) y,add_neg,add_zero]
  rw [ca (a+c)]
  calc
    _ = ((a-b)+b)+((c-d)+d) := by ac_rfl
    _ = _ := by rw [ca,ca]

private theorem hom_sub (F G : Rows K) (r b : Nat) :
    hom r (fun i => F i-G i) b=hom r F b-hom r G b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [hom,ih,sub_commute,diffadd]

private theorem hom_congr (F G : Rows K) (r b : Nat) (h : ∀ i, i≤b → F i=G i) :
    hom r F b=hom r G b := by
  induction b with
  | zero => exact h 0 (by omega)
  | succ b ih => simp only [hom,h _ (Nat.le_refl _),ih (fun i hi => h i (by omega))]

private theorem hom_zero (r b : Nat) : hom (K:=K) r (fun _ => 0) b=0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [hom,ih,mul_zero,add_zero]

private theorem hom_basis (r b k : Nat) (c : Series K) :
    hom r (basis k c) b=if k≤b then X ((b-k)*r)*c else 0 := by
  induction b with
  | zero =>
    change (if 0=k then c else 0)=_
    by_cases e : k=0
    · subst k
      simp only [if_pos rfl,Nat.le_refl,if_true,Nat.sub_self,Nat.zero_mul]
      exact (one_mulS _).symm
    · rw [if_neg (Ne.symm e),if_neg (by omega)]
  | succ b ih =>
    rw [hom,ih]
    by_cases e : k=b+1
    · subst k
      simp only [basis,if_pos rfl,Nat.not_succ_le_self,if_false,mul_zero,add_zero,
        Nat.le_refl,if_true,Nat.sub_self,Nat.zero_mul]
      exact (one_mulS _).symm
    · rw [basis,if_neg (Ne.symm e)]
      by_cases lo : k≤b
      · rw [if_pos lo,if_pos (by omega),zero_add,←mul_assoc,←X_add]
        rw [show b+1-k=(b-k)+1 by omega,Nat.succ_mul,Nat.add_comm r]
      · rw [if_neg lo,if_neg (by omega),mul_zero,add_zero]

theorem den_support (w k : Nat) (c : Series K) (n : Nat) (hn : k+w<n) :
    denRows w k c n=0 := by
  induction w generalizing k with
  | zero => exact if_neg (by omega)
  | succ w ih =>
    change denRows w k c n-denRows w (k+1) c n=0
    rw [ih k (by omega),ih (k+1) (by omega),ring_subself]

private theorem hom_den (r w k : Nat) (c : Series K) :
    hom r (denRows w k c) (k+w)=seriesPow (X r-1) w*c := by
  induction w generalizing k with
  | zero =>
    simp only [Nat.add_zero,denRows,hom_basis,if_pos (Nat.le_refl k),Nat.sub_self,Nat.zero_mul,seriesPow]
    rfl
  | succ w ih =>
    change hom r (fun i => denRows w k c i-denRows w (k+1) c i) (k+(w+1))=_
    rw [hom_sub,show k+(w+1)=(k+w)+1 by omega,hom,
      den_support w k c (k+w+1) (by omega),zero_add,ih k,
      show k+w+1=(k+1)+w by omega,ih (k+1),seriesPow]
    have hh (z : Series K) : X r*z-z=(X r-1)*z := by
      rw [mul_comm (X r-1) z, sub_commute,mul_one,mul_comm (X r)]
    rw [hh,mul_assoc]

private theorem raw_hom {q w : Nat} (hq : 1<q) (n b : Nat) (F : Rows K)
    (hb : (q-1)*b≤q*w) : raw q w n F b=X (shift q w b n)*hom (q^n-1) F b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hb' : (q-1)*b≤q*w := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hb
    have s0:=shift_exact hq hb' n
    have s1:=shift_exact hq hb n
    rw [Nat.succ_mul] at s1
    rw [raw,hom,mul_add,ih hb',←mul_assoc,←X_add,show shift q w (b+1) n+(q^n-1)=shift q w b n by omega]


def potential (q w k : Nat) (c : Series K) : Nat → Series K
  | 0 => 0
  | n+1 => X ((w-(q-1)*k)*(ellDegree q n+1))*(seriesPow (unit q n) w*c)

private theorem generator_admissible {q w k : Nat} (hq : 1<q) (hk : (q-1)*k<w) :
    (q-1)*(k+w)≤q*w ∧ q*k<k+w := by
  have eq (t : Nat) : (q-1)*t+t=q*t := by
    have e := Nat.add_mul (q-1) 1 t
    rw [show q-1+1=q by omega,Nat.one_mul] at e
    exact e.symm
  rw [Nat.mul_add]
  have H:=eq w
  have L:=eq k
  omega

private theorem generator_admissible_le {q w k : Nat} (hq : 1<q) (hk : (q-1)*k≤w) :
    (q-1)*(k+w)≤q*w ∧ q*k≤k+w := by
  have eq (t : Nat) : (q-1)*t+t=q*t := by
    have e := Nat.add_mul (q-1) 1 t
    rw [show q-1+1=q by omega,Nat.one_mul] at e
    exact e.symm
  rw [Nat.mul_add]
  have H:=eq w
  have L:=eq k
  omega

private theorem top_shift {q w k : Nat} (hq : 1<q) (hk : (q-1)*k≤w) (n : Nat) :
    shift q w (q*k) n=(w-(q-1)*k)*ellDegree q n := by
  have hA:=generator_admissible_le hq hk
  have hb : (q-1)*(q*k)≤q*w := Nat.le_trans (Nat.mul_le_mul_left _ hA.2) hA.1
  have e:=shift_exact hq hb n
  have H := ell_geom hq n
  rw [Nat.pow_succ,Nat.mul_comm (q^n) q] at H
  have pQ : 0<q^n := Nat.pow_pos (by omega)
  have h1 := Nat.mul_add q (q^n-1) 1
  rw [show q^n-1+1=q^n by omega,Nat.mul_one] at h1
  have h2 : (q-1)*ellDegree q n=q*(q^n-1) := by omega
  have h3 : ((q-1)*k)*ellDegree q n=(q*k)*(q^n-1) := calc
    _ = k*((q-1)*ellDegree q n) := by ac_rfl
    _ = _ := by rw [h2]; ac_rfl
  rw [Nat.sub_mul,h3]
  omega

private theorem before_shift {q w k : Nat} (hq : 1<q) (hk : (q-1)*k≤w) (n : Nat) :
    shift q w (k+w) (n+1)=(w-(q-1)*k)*(ellDegree q n+1) := by
  have hA := generator_admissible_le hq hk
  have e:=shift_exact hq hA.1 (n+1)
  have Q := ell_geom hq n
  have he : q^(n+1)-1=(q-1)*(ellDegree q n+1) := by rw [Nat.mul_succ]; omega
  have hpos : 0<q^(n+1) := Nat.pow_pos (by omega)
  have eq := Nat.mul_add w (q^(n+1)-1) 1
  rw [show q^(n+1)-1+1=q^(n+1) by omega,Nat.mul_one] at eq
  rw [Nat.add_mul,ellDegree,Nat.mul_add] at e
  have hk' : ((q-1)*k)*(ellDegree q n+1)=k*(q^(n+1)-1) := by rw [he]; ac_rfl
  rw [Nat.sub_mul,hk',Nat.mul_succ]
  omega

private theorem denominator_cancel {q : Nat} (hq : 1<q) (n w : Nat) :
    seriesPow (unit (K:=K) q (n+1)) w*seriesPow (atNode (q^(n+1))) w=seriesPow (unit q n) w := by
  have qq := Nat.pow_le_pow_right (by omega : 0<q) (show 1≤n+1 by omega)
  rw [Nat.pow_one] at qq
  rw [←pow_product,unit,atNode_eq (by omega)]
  have h : (nodeUnit (q^(n+1))*unit (K:=K) q n)*nodePoly (q^(n+1))=unit q n := by
    calc
      _ = (nodePoly (q^(n+1))*nodeUnit (q^(n+1)))*unit q n := by ac_rfl
      _ = _ := by rw [node_cancel,one_mulS]
  rw [h]

private theorem generator_term {q w k : Nat} (hq : 1<q) (hw : 0<w) (hk : (q-1)*k≤w)
    (c : Series K) (n : Nat) :
    term q w (k+w) n (generator q w k c)=potential q w k c (n+1)-potential q w k c n := by
  let b := k+w
  let r := q^n-1
  let a := w-(q-1)*k
  let U := seriesPow (unit (K:=K) q n) w
  have hA := generator_admissible_le hq hk
  have he := shift_exact hq hA.1 n
  have hl := shift_exact hq (Nat.le_trans (Nat.mul_le_mul_left (q-1) hA.2) hA.1) n
  have hgap : shift q w b n+(b-q*k)*r=shift q w (q*k) n := by
    have e:=Nat.add_mul (b-q*k) (q*k) r
    rw [Nat.sub_add_cancel hA.2] at e
    dsimp only [b,r] at *
    omega
  rw [term,raw_hom hq _ _ _ hA.1]
  change U*(X (shift q w b n)*hom r (fun i => basis (q*k) (X a*c) i-denRows w k c i) b)=_
  rw [hom_sub,hom_basis,if_pos hA.2,hom_den,sub_commute,sub_commute]
  congr 1
  · calc
      _ = X ((shift q w b n+(b-q*k)*r)+a)*(U*c) := by rw [X_add,X_add]; ac_rfl
      _ = _ := by rw [hgap,top_shift hq hk,potential,Nat.mul_succ]
  · change U*(X (shift q w b n)*(seriesPow (atNode (q^n)) w*c))=potential q w k c n
    cases n with
    | zero =>
      have h0 : atNode (K:=K) 1=0 := ring_subself 1
      have hZ : seriesPow (0:Series K) w=0 := by
        cases w with
        | zero => omega
        | succ s => exact zero_mul _
      rw [Nat.pow_zero,h0,hZ,zero_mul,mul_zero,mul_zero,potential]
    | succ n =>
      calc
        _ = X (shift q w b (n+1))*((seriesPow (unit q (n+1)) w*seriesPow (atNode (q^(n+1))) w)*c) := by
          unfold U; ac_rfl
        _ = _ := by rw [denominator_cancel hq,before_shift hq hk]; rfl

theorem generator_telescopes {q w k : Nat} (hq : 1<q) (hw : 0<w) (hk : (q-1)*k≤w)
    (c : Series K) (N : Nat) : degreeSum (fun n => term q w (k+w) n (generator q w k c)) N =
      potential q w k c N := by
    induction N with
    | zero => rfl
    | succ N ih => rw [degreeSum,ih,generator_term hq hw hk,sub_eq_add_neg,add_comm (potential _ _ _ _ N),
                        add_assoc,add_comm (-potential _ _ _ _ N),add_neg,add_zero]

theorem generator_vanishes {q w k : Nat} (hq : 1<q) (hk : (q-1)*k<w) (c : Series K) :
    Vanishes q w (k+w) (generator q w k c) := by
  intro j
  refine ⟨j+2,?_⟩
  intro N hN
  rw [generator_telescopes hq (by omega) (Nat.le_of_lt hk)]
  cases N with
  | zero => omega
  | succ n =>
    have e:=degree_le_ellDegree (by omega : 0<q) n
    have h:=Nat.le_mul_of_pos_left (ellDegree q n+1) (show 0<w-(q-1)*k by omega)
    rw [potential,Xcoeff,if_neg (by omega)]


private theorem negnegS (x : Series K) : -(-x)=x := by
  calc
    _ = (x+ -x)+ -(-x) := by rw [add_neg,zero_add]
    _ = _ := by rw [add_assoc,add_neg,add_zero]

private theorem negzeroK : -(0:K)=0 := by
  have h:=add_neg (0:K)
  simpa only [zero_add] using h

private theorem bounded_neg {F : Series K} {m : Nat} (h : Bounded F m) : Bounded (-F) m := by
  intro n hn
  change -F.coeff n=0
  rw [h _ hn,negzeroK]

private theorem bounded_sub {F G : Series K} {m : Nat} (h : Bounded F m) (g : Bounded G m) :
    Bounded (F-G) m := by rw [sub_eq_add_neg]; exact bounded_add h (bounded_neg g)

theorem den_bounded {c : Series K} {m : Nat} (hc : Bounded c m) (w k i : Nat) :
    Bounded (denRows w k c i) m := by
  induction w generalizing k with
  | zero => by_cases e : i=k <;> simp [denRows,basis,e]; all_goals first | exact hc | intro n hn; rfl
  | succ w ih => exact bounded_sub (ih k) (ih (k+1))

private theorem gen_bounded {c : Series K} {m : Nat} (hc : Bounded c m) (q w k i : Nat) :
    Bounded (generator q w k c i) ((w-(q-1)*k)+m) := by
  apply bounded_sub
  · by_cases e : i=q*k
    · simpa [basis,e] using bounded_mul (bounded_X (w-(q-1)*k)) hc
    · simp [basis,e]; intro n hn; rfl
  · exact fun n hn => den_bounded hc w k i n (by omega)

private def flip : Nat → Series K → Series K
  | 0,c => c
  | w+1,c => -flip w c

private theorem flip_neg (w : Nat) (c : Series K) : flip w (-c)= -flip w c := by
  induction w with
  | zero => rfl
  | succ w ih => exact congrArg Neg.neg ih

private theorem flip_invol (w : Nat) (c : Series K) : flip w (flip w c)=c := by
  induction w with
  | zero => rfl
  | succ w ih => change -flip w (-flip w c)=c; rw [flip_neg,negnegS,ih]

private theorem flip_bounded {m : Nat} {c : Series K} (hc : Bounded c m) (w : Nat) :
    Bounded (flip w c) m := by
  induction w with
  | zero => exact hc
  | succ w ih => exact bounded_neg ih

private theorem den_lead (w k : Nat) (c : Series K) : denRows w k c (k+w)=flip w c := by
  induction w generalizing k with
  | zero => simp [denRows,basis,flip]
  | succ w ih =>
    change denRows w k c (k+(w+1))-denRows w (k+1) c (k+(w+1))= -flip w c
    rw [den_support w k c _ (by omega),ring_zerosub,show k+(w+1)=k+1+w by omega,ih]

private theorem gen_leading {q w k : Nat} (hq : 1<q) (hk : (q-1)*k<w) (c : Series K) :
    generator q w k (flip w (-c)) (k+w)=c := by
  have h:=generator_admissible hq hk
  rw [generator,basis,if_neg (by omega),ring_zerosub,den_lead,flip_invol,negnegS]

theorem generator_support {q w k : Nat} (hq : 1<q) (hk : (q-1)*k<w)
    (c : Series K) {i : Nat} (hi : k+w<i) : generator q w k c i=0 := by
  have h:=generator_admissible hq hk
  rw [generator,basis,if_neg (by omega),den_support w k c i hi,ring_subself]

private theorem raw_sub (q w n b : Nat) (F G : Rows K) :
    raw q w n (fun i => F i-G i) b=raw q w n F b-raw q w n G b := by
  induction b with
  | zero => exact sub_commute .. 
  | succ b ih => simp only [raw,sub_commute,ih,diffadd]

theorem dsum_sub (F G : Nat → Series K) (D : Nat) :
    degreeSum (fun n => F n-G n) D=degreeSum F D-degreeSum G D := by
  induction D with
  | zero => exact (ring_subself 0).symm
  | succ D ih => rw [degreeSum,ih,diffadd]; rfl

private theorem vanishes_sub {q w b : Nat} {F G : Rows K} (h : Vanishes q w b F) (g : Vanishes q w b G) :
    Vanishes q w b (fun i => F i-G i) := by
  intro j
  obtain ⟨u,hu⟩:=h j
  obtain ⟨v,hv⟩:=g j
  refine ⟨max u v,fun N hn => ?_⟩
  have e : (fun n => term q w b n (fun i => F i-G i))=(fun n => term q w b n F-term q w b n G) := by
    funext n
    rw [term,raw_sub,sub_commute]; rfl
  rw [e,dsum_sub]
  change (degreeSum _ N : Series K).coeff j - (degreeSum _ N : Series K).coeff j=0
  rw [hu _ (by omega),hv _ (by omega),sub_eq_add_neg,add_neg]

/-- Sum of the coefficient rows of finitely many monomial coboundaries.
A pair (k,c) represents the coefficient c of Z^k in the gauge polynomial. -/
def sumGenerators (q w : Nat) (i : Nat) : List (Nat × Series K) → Series K
  | [] => 0
  | (k,c)::gs => generator q w k c i+sumGenerators q w i gs

def HasGauge (q w b : Nat) (F : Rows K) : Prop :=
  ∃ g : List (Nat × Series K),
    (∀ t∈g, t.1+w≤b ∧ (q-1)*t.1<w ∧ ∃ m, Bounded t.2 m) ∧
    ∀ i, i≤b → F i=sumGenerators q w i g

theorem sum_support {q w b : Nat} (hq : 1<q) {g : List (Nat × Series K)}
    (hg : ∀ t∈g, t.1+w≤b ∧ (q-1)*t.1<w ∧ ∃ m, Bounded t.2 m) {i : Nat} (hi : b<i) :
    sumGenerators q w i g=0 := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    obtain ⟨k,c⟩:=t
    obtain ⟨hb,hk,_⟩:=hg (k,c) (List.mem_cons_self ..)
    change generator q w k c i+sumGenerators q w i g=0
    rw [generator_support hq hk c (by exact Nat.lt_of_le_of_lt hb hi),
      ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)),add_zero]

/-- Every polynomial in the kernel of the actual degree-convergent Carlitz
sum is a finite sum of explicit polynomial coboundaries, each with gauge
exponent k strictly below w/(q−1). -/
theorem gauge_of_vanishes {q w b m : Nat} (hq : 1<q) (hw : 0<w) (hconv : (q-1)*b<q*w)
    (F : Rows K) (hc : ∀ i, i≤b → Bounded (F i) m) (hz : Vanishes q w b F) :
    HasGauge q w b F := by
  induction b generalizing m F with
  | zero => exact ⟨[],by simp,reduced_vanishes hq hw F hc hz⟩
  | succ b ih =>
    by_cases low : b+1<w
    · exact ⟨[],by simp,reduced_vanishes hq low F hc hz⟩
    let k := b+1-w
    have ek : k+w=b+1 := Nat.sub_add_cancel (by omega)
    have e := Nat.add_mul (q-1) 1 w
    rw [show q-1+1=q by omega,Nat.one_mul] at e
    have hk : (q-1)*k<w := by
      have h := hconv
      rw [←ek,Nat.mul_add] at h
      omega
    let c := flip w (-(F (b+1)))
    let G := generator q w k c
    let R : Rows K := fun i => F i-G i
    have hc' : Bounded c m := flip_bounded (bounded_neg (hc _ (by omega))) w
    have gEq : G (b+1)=F (b+1) := by
      have h := gen_leading hq hk (F (b+1))
      rwa [ek] at h
    have rEq : R (b+1)=0 := by change F _-G _=0; rw [gEq,ring_subself]
    have hG : Vanishes q w (b+1) G := by
      have h:=generator_vanishes hq hk c
      rwa [ek] at h
    have hR := vanishes_sub hz hG
    have drop (n : Nat) : term q w (b+1) n R=term q w b n R := by
      rw [term,raw,rEq,mul_zero,zero_add]; rfl
    have hv : Vanishes q w b R := by
      change Vanishes q w (b+1) R at hR
      unfold Vanishes at *
      simpa only [drop] using hR
    have rb (i : Nat) (hi : i≤b) : Bounded (R i) ((w-(q-1)*k)+m) :=
      bounded_sub (fun n hn => hc i (by omega) n (by omega)) (gen_bounded hc' q w k i)
    have hc0 : (q-1)*b<q*w := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ b)) hconv
    obtain ⟨gs,hs,rs⟩:=ih hc0 R rb hv
    refine ⟨(k,c)::gs,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨Nat.le_of_eq ek,hk,m,hc'⟩
      · obtain ⟨h1,h2,h3⟩:=hs t ht
        exact ⟨Nat.le_trans h1 (Nat.le_succ _),h2,h3⟩
    · intro i hi
      by_cases e : i=b+1
      · subst i
        rw [sumGenerators,sum_support hq hs (by omega),add_zero]
        exact gEq.symm
      · have rr := rs i (by omega)
        change F i-G i=sumGenerators q w i gs at rr
        change F i=G i+sumGenerators q w i gs
        rw [←rr,sub_eq_add_neg]
        calc
          _ = (G i+ -(G i))+F i := by rw [add_neg,zero_add]
          _ = _ := by ac_rfl

/-- If the gauge degree k reaches w/(q−1), its boundary is exactly the
normalized Carlitz period to the k-th power times the gauge coefficient. -/
theorem critical_generator_limit {p q f k : Nat} (hq : 1<q) (eq : q=p^f)
    (fr : Geometric.Frobenius K p) (hk : 0<k) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (c : Series K) (j N : Nat) (hN : j+q+1<N) :
    let w := (q-1)*k
    (degreeSum (fun n => term q w (k+w) n (generator q w k c)) N).coeff j =
      (seriesPow ((1-X (q-1))*li (K:=K) q [q-1]) k*c).coeff j := by
  have hw : 0<(q-1)*k := Nat.mul_pos (by omega) hk
  dsimp only
  rw [generator_telescopes hq hw (Nat.le_refl _)]
  cases N with
  | zero => omega
  | succ n =>
    rw [potential,Nat.sub_self,Nat.zero_mul,show X (K:=K) 0=1 from rfl,one_mulS]
    exact Geometric.unit_limit_weight hq eq fr hOne hd k n j c (by omega)

private theorem neg_one_mul (x : Series K) : (-1:Series K)*x= -x := by
  have hx : (-1:Series K)*x+x=0 := by
    calc
      _ = ((-1:Series K)+1)*x := by rw [add_mul,one_mulS]
      _ = _ := by rw [add_comm (-1:Series K) 1,add_neg,zero_mul]
  calc
    _ = ((-1:Series K)*x+x)+ -x := by rw [add_assoc,add_neg,add_zero]
    _ = _ := by rw [hx,zero_add]

private theorem flip_pow (w : Nat) (c : Series K) :
    flip w c=seriesPow (-1:Series K) w*c := by
  induction w with
  | zero => exact (one_mulS c).symm
  | succ w ih => rw [flip,seriesPow,mul_assoc,neg_one_mul,ih]

theorem critical_top {p q k f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (c : Series K) :
    generator q ((q-1)*k) k c (k+(q-1)*k)=0 := by
  have e := Nat.add_mul 1 (q-1) k
  rw [Nat.one_mul,show 1+(q-1)=q by omega] at e
  rw [generator,basis,if_pos e.symm,Nat.sub_self,show X (K:=K) 0=1 from rfl,one_mulS,
      den_lead,flip_pow,Geometric.critical_sign hq eq fr,one_mulS,ring_subself]

private theorem raw_extend {q w n b B : Nat} (F : Rows K) (hb : b≤B)
    (hF : ∀ i, b<i → i≤B → F i=0) : raw q w n F B=raw q w n F b := by
  induction B with
  | zero =>
    have e : b=0 := by omega
    rw [e]
  | succ B ih =>
    by_cases e : b=B+1
    · rw [e]
    · rw [raw,hF _ (by omega) (by omega),mul_zero,zero_add]
      exact ih (by omega) (fun i h h' => hF i h (by omega))

theorem term_extend {q w n b B : Nat} (F : Rows K) (hb : b≤B)
    (hF : ∀ i, b<i → i≤B → F i=0) : term q w B n F=term q w b n F := by
  unfold term
  rw [raw_extend F hb hF]

private theorem raw_mul (q w n b : Nat) (F : Rows K) (D : Series K) :
    raw q w n (fun i => D*F i) b=D*raw q w n F b := by
  induction b with
  | zero => unfold raw; ac_rfl
  | succ b ih => rw [raw,ih,raw,mul_add]; ac_rfl

theorem finite_mul (q w b N : Nat) (F : Rows K) (D : Series K) :
    degreeSum (fun n => term q w b n (fun i => D*F i)) N =
      D*degreeSum (fun n => term q w b n F) N := by
  rw [mul_dsum]
  congr 1; funext n
  unfold term
  rw [raw_mul]; ac_rfl

/-- A rational period relation for an actual convergent Carlitz row sum.
The denominator D and numerator P are represented in the local coordinate
x=1/θ. The limit is evaluated one coefficient at a time. -/
def PeriodRelation (q w b k : Nat) (F : Rows K) (D P : Series K) : Prop :=
  ∀ j, ∃ L, ∀ N, L≤N →
    (D*degreeSum (fun n => term q w b n F) N).coeff j =
      (seriesPow ((1-X (q-1))*li (K:=K) q [q-1]) k*P).coeff j

/-- In critical weight, every rational-multiple-of-period relation lifts to
a polynomial gauge identity. Its degree-k coefficient is the specified
numerator P. All the remaining monomials have strictly subcritical degree. -/
theorem gauge_of_period_relation {p q f k b m d a : Nat}
    (hq : 1<q) (eq : q=p^f) (fr : Geometric.Frobenius K p)
    (hk : 0<k) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (F : Rows K) (D P : Series K) (hF : ∀ i, Bounded (F i) m)
    (hsupp : ∀ i, b<i → F i=0) (hD : Bounded D d) (hP : Bounded P a)
    (hb : b<q*k) (hrel : PeriodRelation q ((q-1)*k) b k F D P) :
    HasGauge q ((q-1)*k) (q*k-1)
      (fun i => D*F i-generator q ((q-1)*k) k P i) := by
  let w := (q-1)*k
  let B := q*k-1
  let G := generator q w k P
  let V : Rows K := fun i => D*F i
  have ew := Nat.add_mul 1 (q-1) k
  rw [Nat.one_mul,show 1+(q-1)=q by omega] at ew
  have ew' : k+w=q*k := ew.symm
  have hw : 0<w := Nat.mul_pos (by omega) hk
  have ht : B+1=k+w := by dsimp only [B]; omega
  have hconv : (q-1)*B<q*w := calc
    _ < (q-1)*(q*k) := Nat.mul_lt_mul_of_pos_left (by dsimp [B]; omega) (by omega)
    _ = _ := by dsimp only [w]; ac_rfl
  have hg : G (B+1)=0 := by rw [ht]; exact critical_top hq eq fr P
  have drop (n : Nat) : term q w (k+w) n G=term q w B n G := by
    rw [←ht,term,raw,hg,mul_zero,zero_add]; rfl
  have extn (n : Nat) : term q w B n F=term q w b n F :=
    term_extend F (by dsimp [B]; omega) (fun i hi _ => hsupp i hi)
  have hz : Vanishes q w B (fun i => V i-G i) := by
    intro j
    obtain ⟨L,hL⟩:=hrel j
    refine ⟨max L (j+q+2),fun N hn => ?_⟩
    have neg := critical_generator_limit hq eq fr hk hOne hd P j N (by omega)
    change (degreeSum (fun n => term q w (k+w) n G) N).coeff j=_ at neg
    simp only [drop] at neg
    have pos := hL N (by omega)
    have lin : (fun n => term q w B n (fun i => V i-G i)) =
        (fun n => term q w B n V-term q w B n G) := by
      funext n; rw [term,raw_sub,sub_commute]; rfl
    rw [lin,dsum_sub]
    change (degreeSum (fun n => term q w B n V) N).coeff j-(degreeSum (fun n => term q w B n G) N).coeff j=0
    rw [neg,show degreeSum (fun n => term q w B n V) N=D*degreeSum (fun n => term q w B n F) N from finite_mul ..]
    simp only [extn]
    rw [pos,sub_eq_add_neg,add_neg]
  apply gauge_of_vanishes hq hw hconv _ (m:=max (d+m) a) _ hz
  intro i hi
  apply bounded_sub
  · exact fun j hj => bounded_mul hD (hF i) j (by omega)
  · have h := gen_bounded hP q w k i
    dsimp [w] at h
    rw [Nat.sub_self,Nat.zero_add] at h
    exact fun j hj => h j (by omega)

theorem term_sub (q w b n : Nat) (F G : Rows K) :
    term q w b n (fun i => F i-G i)=term q w b n F-term q w b n G := by
  rw [term,raw_sub,sub_commute]; rfl

theorem term_monomial (q w b n k : Nat) (c : Series K) (hk : k≤b) :
    term q w b n (fun i => if i=k then c else 0)=
      seriesPow (unit q n) w*(X (w*ellDegree q n-k*(q^n-1))*c) := by
  have h (B : Nat) : raw q w n (fun i => if i=k then c else 0) B =
      if k≤B then X (w*ellDegree q n-k*(q^n-1))*c else 0 := by
    induction B with
    | zero =>
      by_cases e : k=0
      · subst k; rw [raw,if_pos rfl,if_pos (Nat.le_refl _)]; rfl
      · rw [raw,if_neg (Ne.symm e),mul_zero,if_neg (by omega)]
    | succ B ih =>
      by_cases e : k=B+1
      · subst k
        rw [raw,if_pos rfl,ih,if_neg (by omega),add_zero,if_pos (Nat.le_refl _)]; rfl
      · rw [raw,if_neg (Ne.symm e),mul_zero,zero_add,ih]
        by_cases e' : k≤B <;> simp [e',show (k≤B+1) ↔ k≤B by omega]
  rw [term,h,if_pos hk]

/-- The denominator part of a monomial coboundary, evaluated at cutoff n,
is the telescoping boundary at n. -/
theorem den_term {q w k : Nat} (hq : 1<q) (hw : 0<w) (hk : (q-1)*k≤w) (c : Series K) (n : Nat) :
    term q w (k+w) n (denRows w k c)=potential q w k c n := by
  have hA := generator_admissible_le hq hk
  rw [term,raw_hom hq _ _ _ hA.1,hom_den]
  change seriesPow (unit q n) w*(X (shift q w (k+w) n)*(seriesPow (atNode (q^n)) w*c))=_
  cases n with
  | zero =>
    have h0 : atNode (K:=K) 1=0 := ring_subself 1
    have hZ : seriesPow (0:Series K) w=0 := by
      cases w with
      | zero => omega
      | succ s => exact zero_mul _
    rw [Nat.pow_zero,h0,hZ,zero_mul,mul_zero,mul_zero,potential]
  | succ n =>
    calc
      _ = X (shift q w (k+w) (n+1))*((seriesPow (unit q (n+1)) w*seriesPow (atNode (q^(n+1))) w)*c) := by ac_rfl
      _ = _ := by rw [denominator_cancel hq,before_shift hq hk]; rfl

theorem term_add (q w b n : Nat) (F G : Rows K) :
    term q w b n (fun i => F i+G i)=term q w b n F+term q w b n G := by
  have h (B : Nat) : raw q w n (fun i => F i+G i) B=raw q w n F B+raw q w n G B := by
    induction B with
    | zero => exact mul_add ..
    | succ B ih => simp only [raw,mul_add,ih]; ac_rfl
  rw [term,h,mul_add]; rfl

theorem term_congr {q w b n : Nat} {F G : Rows K} (h : ∀ i, i≤b → F i=G i) :
    term q w b n F=term q w b n G := by
  have e (B : Nat) (eB : B≤b) : raw q w n F B=raw q w n G B := by
    induction B with
    | zero => rw [raw,raw,h _ (by omega)]
    | succ B ih => rw [raw,raw,h _ eB,ih (by omega)]
  rw [term,term,e b (by omega)]

theorem term_zero (q w b n : Nat) : term (K:=K) q w b n (fun _ => 0)=0 := by
  have h (B : Nat) : raw (K:=K) q w n (fun _ => 0) B=0 := by
    induction B with
    | zero => exact mul_zero _
    | succ B ih => rw [raw,ih,mul_zero,add_zero]
  rw [term,h,mul_zero]

theorem term_weight_add {q w b : Nat} (hq : 1<q) (hconv : (q-1)*b≤q*w)
    (F : Rows K) (a n : Nat) :
    term q (a+w) b n F=degreeFactor q n a*term q w b n F := by
  have h (B : Nat) (hB : B≤b) : raw q (a+w) n F B=X (a*ellDegree q n)*raw q w n F B := by
    have shift_add (i : Nat) (hi : i≤b) : shift q (a+w) i n=a*ellDegree q n+shift q w i n := by
      have m:=shift_exact hq (Nat.le_trans (Nat.mul_le_mul_left (q-1) hi) hconv) n
      dsimp only [shift] at *
      rw [Nat.add_mul]
      omega
    induction B with
    | zero => rw [raw,raw,shift_add _ (by omega),X_add,mul_assoc]
    | succ B ih => rw [raw,raw,shift_add _ hB,X_add,mul_assoc,ih (by omega),mul_add]
  rw [term,h b (Nat.le_refl _),degreeFactor_split,pow_sum,term]; ac_rfl

theorem generator_support_le {q w k : Nat} (hq : 1<q) (hk : (q-1)*k≤w)
    (c : Series K) {i : Nat} (hi : k+w<i) : generator q w k c i=0 := by
  have h:=generator_admissible_le hq hk
  rw [generator,basis,if_neg (by omega),den_support w k c i hi,ring_subself]

def sumDen (w i : Nat) : List (Nat×Series K) → Series K
  | [] => 0
  | (k,c)::g => denRows w k c i+sumDen w i g

theorem finite_den {q w B : Nat} (hq : 1<q) (hw : 0<w) (g : List (Nat×Series K))
    (hg : ∀ t∈g, t.1+w≤B ∧ (q-1)*t.1≤w) (N : Nat) :
    term q w B N (fun i => sumDen w i g)=
      degreeSum (fun n => term q w B n (fun i => sumGenerators q w i g)) N := by
  induction g with
  | nil =>
    rw [show (fun i => sumDen (K:=K) w i [])=(fun _ => 0) from rfl,term_zero]
    have h (M : Nat) : degreeSum (fun n => term q w B n (fun i => sumGenerators (K:=K) q w i [])) M=0 := by
      induction M with
      | zero => rfl
      | succ M h => rw [degreeSum,h,show (fun i => sumGenerators (K:=K) q w i [])=(fun _ => 0) from rfl,term_zero,add_zero]
    exact (h N).symm
  | cons t g ih =>
    obtain ⟨k,c⟩:=t
    obtain ⟨hB,hk⟩:=hg (k,c) (List.mem_cons_self ..)
    change k+w≤B at hB
    change (q-1)*k≤w at hk
    have hden (n : Nat) : term q w B n (denRows w k c)=potential q w k c n :=
      (term_extend _ hB (fun i hi _ => den_support w k c i hi)).trans (den_term hq hw hk c n)
    have hgen (n : Nat) : term q w B n (generator q w k c)=term q w (k+w) n (generator q w k c) :=
      term_extend _ hB (fun i hi _ => generator_support_le hq hk c hi)
    have sum (A H : Nat→Series K) (M : Nat) : degreeSum (fun i => A i+H i) M=degreeSum A M+degreeSum H M := by
      induction M with
      | zero => exact (add_zero _).symm
      | succ M h => simp only [degreeSum,h]; ac_rfl
    change term q w B N (fun i => denRows w k c i+sumDen w i g)=
      degreeSum (fun n => term q w B n (fun i => generator q w k c i+sumGenerators q w i g)) N
    simp only [term_add,hden,hgen,sum,generator_telescopes hq hw hk]
    rw [ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))]

theorem sumDen_support {w B : Nat} (g : List (Nat×Series K))
    (hg : ∀ t∈g, t.1+w≤B) (i : Nat) (hi : B<i) : sumDen w i g=0 := by
  induction g with
  | nil => rfl
  | cons t gs ih =>
    obtain ⟨k,c⟩:=t
    have hb : k+w≤B := hg (k,c) (List.mem_cons_self ..)
    rw [sumDen,den_support _ _ _ _ (by omega),ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)),zero_add]

theorem sumDen_bounded (w : Nat) (g : List (Nat×Series K)) (hg : ∀ t∈g, ∃m, Bounded t.2 m) :
    ∃ M, ∀ i, Bounded (sumDen w i g) M := by
  induction g with
  | nil => exact ⟨0,fun _ _ _ => rfl⟩
  | cons t gs ih =>
    obtain ⟨k,c⟩:=t
    obtain ⟨m,hm⟩:=hg (k,c) (List.mem_cons_self ..)
    obtain ⟨M,hM⟩:=ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    refine ⟨max m M,fun i => bounded_add ?_ ?_⟩
    · exact fun n hn => den_bounded hm w k i n (by omega)
    · exact fun n hn => hM i n (by omega)

theorem term_mul (q w b n : Nat) (F : Rows K) (D : Series K) :
    term q w b n (fun i => D*F i)=D*term q w b n F := by
  rw [term,raw_mul,term]; ac_rfl

end MZV.Carlitz.Analytic.Kernel


