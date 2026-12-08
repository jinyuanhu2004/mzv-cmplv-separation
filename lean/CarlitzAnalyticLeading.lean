import CarlitzAnalyticMultiplicity

/-! Leading coefficients on the positive Carlitz charts. The variable of
the outer series is the Taylor parameter Y, and slice n extracts [x^n]
from each Taylor coefficient. -/
namespace MZV.Carlitz.Analytic.Leading
open Thakur CutoffRing Kernel FiniteFieldAverage PacketCoefficients Multiplicity

variable {K : Type u} [CutoffRing K]
private abbrev C (c : K) : Series K := monomial 0 c
private abbrev B (c : Series K) : Bi K := monomial 0 c
private abbrev Z (K : Type u) [CutoffRing K] : Series K := 1+X 1

local instance : Std.Associative (fun a b : Series K => a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Series K => a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Series K => a+b) := ⟨add_comm⟩

def slice (n : Nat) (F : Bi K) : Series K := ⟨fun r=>(F.coeff r).coeff n⟩

theorem slice_zero (n : Nat) : slice n (0:Bi K)=0 := rfl
private theorem slice_add (n : Nat) (F G : Bi K) : slice n (F+G)=slice n F+slice n G := rfl
private theorem slice_sub (n : Nat) (F G : Bi K) : slice n (F-G)=slice n F-slice n G := rfl
private theorem const_mul (a : K) (F : Series K) (r : Nat) : (C a*F).coeff r=a*F.coeff r := by
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
private theorem B_mul (c : Series K) (F : Bi K) (r : Nat) : (B c*F).coeff r=c*F.coeff r := by
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
private theorem unit_coeff (F : Series K) (r : Nat) :
    (Z K*F).coeff r=F.coeff r+(if 1≤r then F.coeff (r-1) else 0) := by
  rw [Z,add_mul,one_mulS]
  change _+(X 1*F).coeff r=_
  rw [Xcoeff]

private theorem pos_lift (s r : Nat) : (seriesPow (Z (Series K)) s).coeff r=C (positiveBinom (K:=K) s r) := by
  induction s generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => exact CarlitzSubspace.constants.zero.symm
  | succ s ih =>
    rw [seriesPow,unit_coeff]
    cases r with
    | zero => rw [if_neg (by decide),add_zero,ih,pos_zero,pos_zero]
    | succ r =>
      rw [if_pos (by omega),Nat.add_sub_cancel,ih,ih,pos_pascal]
      exact (CarlitzSubspace.constants.add ..).symm

theorem slice_mono (c : Series K) (s n : Nat) :
    slice n (B c*seriesPow (Z (Series K)) s)=C (c.coeff n)*seriesPow (Z K) s := by
  apply Series.ext; funext r
  change ((B c*seriesPow (Z (Series K)) s).coeff r).coeff n=_
  rw [B_mul,pos_lift,mul_comm c,const_mul,const_mul,mul_comm]; rfl

private theorem slice_Z (F : Bi K) (n : Nat) : slice n (Z (Series K)*F)=Z K*slice n F := by
  apply Series.ext; funext r
  change ((Z (Series K)*F).coeff r).coeff n=_
  rw [unit_coeff,unit_coeff]
  by_cases h : 1≤r
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h,add_zero,add_zero]; rfl

theorem slice_x (e n : Nat) (F : Bi K) :
    slice n (B (X e)*F)=if e≤n then slice (n-e) F else 0 := by
  apply Series.ext; funext r
  change ((B (X e)*F).coeff r).coeff n=_
  rw [B_mul,Xcoeff]
  by_cases h : e≤n <;> simp only [h,if_true,if_false] <;> rfl

private theorem slice_multiplier {q j n : Nat} (e : 0<(q-1)*count q j) (F : Bi K)
    (low : ∀ t, t<n → slice t F=0) (w : Nat) :
    slice n (multiplier q w j*F)=seriesPow (-(Z K)) w*slice n F := by
  induction w generalizing n with
  | zero => change slice n ((1:Bi K)*F)=1*_; rw [one_mulS,one_mulS]
  | succ w ih =>
    let r := (q-1)*count q j
    let G := multiplier q w j*F
    change slice n (((B (X r)-Z (Series K))*multiplier q w j)*F)=_
    rw [mul_assoc,sub_mul,slice_sub,slice_x,slice_Z]
    change (if r≤n then slice (n-r) G else 0)-Z K*slice n G=_
    have hz : (if r≤n then slice (n-r) G else 0)=0 := by
      by_cases h : r≤n
      · rw [if_pos h]
        have lt : n-r<n := by dsimp [r] at *; omega
        change slice (n-r) (multiplier q w j*F)=_
        rw [ih (fun t ht=>low t (by omega)),low _ lt,mul_zero]
      · rw [if_neg h]
    rw [hz,show slice n G=seriesPow (-(Z K)) w*slice n F from ih low,
        sub_eq_add_neg,zero_add,seriesPow,mul_assoc,neg_mul]

private def vector (g : List (Nat×Series K)) (s : Nat) : Series K :=
  match g with
  | [] => 0
  | (t,c)::gs => (if t=s then c else 0)+vector gs s

private def repr (I : Nat→K) (h : Nat → Nat) : Nat → Series K
  | 0 => C (I 0)*seriesPow (Z K) (h 0)
  | b+1 => C (I (b+1))*seriesPow (Z K) (h (b+1))+repr I h b

private theorem repr_add (I J : Nat→K) (h : Nat→Nat) (b : Nat) :
    repr (fun i=>I i+J i) h b=repr I h b+repr J h b := by
  have c (a b : K) : C (a+b)=C a+C b := CarlitzSubspace.constants.add ..
  induction b with
  | zero => rw [repr,c,add_mul]; rfl
  | succ b ih => simp only [repr,c,add_mul,ih]; ac_rfl

private theorem repr_congr {I J : Nat→K} (h : Nat→Nat) (b : Nat) (e : ∀i,i≤b → I i=J i) :
    repr I h b=repr J h b := by
  induction b with
  | zero => rw [repr,repr,e _ (by omega)]
  | succ b ih => rw [repr,repr,e _ (Nat.le_refl _),ih (fun i hi=>e i (by omega))]

private theorem repr_zero (h : Nat→Nat) (b : Nat) : repr (K:=K) (fun _=>0) h b=0 := by
  induction b with
  | zero => rw [repr,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul]
  | succ b ih => rw [repr,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,ih,zero_add]

private theorem repr_mono (h : Nat→Nat) (t b : Nat) (a : K) :
    repr (fun i=>if t=i then a else 0) h b=if t≤b then C a*seriesPow (Z K) (h t) else 0 := by
  induction b with
  | zero =>
    by_cases e : t=0
    · subst t; rw [repr,if_pos rfl,if_pos (Nat.le_refl _)]
    · rw [repr,if_neg e,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,if_neg (by omega)]
  | succ b ih =>
    by_cases e : t=b+1
    · subst t; rw [repr,if_pos rfl,ih,if_neg (by omega),add_zero,if_pos (Nat.le_refl _)]
    · rw [repr,if_neg e,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,zero_add,ih]
      by_cases l : t≤b <;> simp [l,show (t≤b+1)↔t≤b by omega]

private theorem repr_above (I : Nat→K) (b n : Nat) (hb : b<n) :
    (repr I id b).coeff n=0 := by
  induction b with
  | zero =>
    rw [repr,const_mul,show (seriesPow (Z K) (id 0)).coeff n=0 from (pos_top 0).2 n hb,mul_zero]
  | succ b ih =>
    change (C (I (b+1))*seriesPow (Z K) (b+1)).coeff n+(repr I id b).coeff n=0
    rw [const_mul,show (seriesPow (Z K) (b+1)).coeff n=0 from (pos_top (b+1)).2 n hb,
      mul_zero,ih (by omega),zero_add]

private theorem repr_injective (I : Nat→K) (b : Nat) (e : repr I id b=0) :
    ∀ i, i≤b → I i=0 := by
  induction b with
  | zero =>
    intro i hi
    have z : i=0 := by omega
    subst i
    have h := congrArg (fun f : Series K => f.coeff 0) e
    change (C (I 0)*seriesPow (Z K) 0).coeff 0=0 at h
    rw [const_mul,show (seriesPow (Z K) 0).coeff 0=1 from rfl,mul_one] at h; exact h
  | succ b ih =>
    have h:=congrArg (fun f : Series K=> f.coeff (b+1)) e
    change (C (I (b+1))*seriesPow (Z K) (b+1)).coeff (b+1)+(repr I id b).coeff (b+1)=0 at h
    rw [const_mul,show (seriesPow (Z K) (b+1)).coeff (b+1)=1 from (pos_top (b+1)).1,
        mul_one,repr_above _ _ _ (by omega),add_zero] at h
    change C (I (b+1))*seriesPow (Z K) (b+1)+repr I id b=0 at e
    rw [h,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,zero_add] at e
    intro i hi
    by_cases z : i=b+1
    · rwa [z]
    · exact ih e i (by omega)

private def evalList (d h : Nat→Nat) : List (Nat×Series K) → Bi K
  | [] => 0
  | (t,c)::g => B (X (d t)*c)*seriesPow (Z (Series K)) (h t)+evalList d h g

private theorem slice_vector (d h : Nat→Nat) (g : List (Nat×Series K)) (n k : Nat)
    (le : ∀ t∈g, t.1≤k) :
    slice n (evalList d h g)=repr (fun i=>(X (d i)*vector g i).coeff n) h k := by
  induction g with
  | nil =>
    rw [evalList,slice_zero]
    apply Eq.symm
    calc
      _ = repr (K:=K) (fun _=>0) h k := repr_congr h k (fun i _=>by rw [vector,mul_zero];rfl)
      _ = _ := repr_zero h k
  | cons t gs ih =>
    obtain ⟨j,c⟩:=t
    have ej : j≤k := le (j,c) (List.mem_cons_self ..)
    rw [evalList,slice_add,slice_mono,ih (fun t ht=>le t (List.mem_cons_of_mem _ ht))]
    have mon:=repr_mono h j k ((X (d j)*c).coeff n)
    rw [if_pos ej] at mon
    rw [←mon,←repr_add]
    apply repr_congr
    intro i hi
    rw [vector,mul_add]
    by_cases e : j=i
    · subst j; rw [if_pos rfl,if_pos rfl]; rfl
    · rw [if_neg e,if_neg e,mul_zero]; rfl

private theorem taylor_list (q w j : Nat) (g : List (Nat×Series K)) :
    taylor q w j g=evalList (fun i=>(w-(q-1)*i)*count q j) id g := by
  induction g with
  | nil => rfl
  | cons t gs ih => cases t; rw [taylor,evalList,ih]; rfl

private theorem shift_list (q w j : Nat) (g : List (Nat×Series K)) :
    shiftTaylor q w j g=evalList (fun i=>(w-(q-1)*i)*count q (j+1)) (fun i=>q*i) g := by
  induction g with
  | nil => rfl
  | cons t gs ih => cases t; rw [shiftTaylor,evalList,ih]

private theorem shift_low {q w j k n : Nat} (hq : 1<q) (g : List (Nat×Series K))
    (hg : ∀t∈g,(q-1)*t.1<w ∧ t.1≤k)
    (low : ∀t, t<n → slice t (taylor q w j g)=0) :
    slice n (shiftTaylor q w j g)=0 := by
  have bound := fun t ht=>(hg t ht).2
  have c_lt : count q j<count q (j+1) := by
    have l := Nat.le_mul_of_pos_left (count q j) (show 0<q by omega)
    rw [count]; omega
  have l (t : Nat) (ht : t<n) (i : Nat) (hi : i≤k) :
      (X ((w-(q-1)*i)*count q j)*vector g i).coeff t=0 := by
    have h:=low t ht
    rw [taylor_list,slice_vector _ _ _ _ k bound] at h
    exact repr_injective _ k h i hi
  have absent (i : Nat) (hskip : ¬(q-1)*i<w) : vector g i=0 := by
    clear low bound l
    induction g with
    | nil => rfl
    | cons t gs ih =>
      obtain ⟨s,c⟩:=t
      have hs : (q-1)*s<w := (hg (s,c) (List.mem_cons_self ..)).1
      rw [vector,if_neg (by intro e; subst s; exact hskip hs),
          ih (fun t ht=>hg t (List.mem_cons_of_mem _ ht)),zero_add]
  rw [shift_list,slice_vector _ _ _ _ k bound]
  calc
    _ = repr (K:=K) (fun _=>0) (fun i=>q*i) k := by
      apply repr_congr
      intro i hi
      by_cases sub : (q-1)*i<w
      · let a := (w-(q-1)*i)*count q j
        let b := (w-(q-1)*i)*count q (j+1)
        have lt : a<b := Nat.mul_lt_mul_of_pos_left c_lt (by omega)
        change (X b*vector g i).coeff n=0
        rw [Xcoeff]
        by_cases hn : b≤n
        · rw [if_pos hn]
          have hv:=l (n-b+a) (by omega) i hi
          change (X a*vector g i).coeff (n-b+a)=0 at hv
          rw [Xcoeff,if_pos (by omega),Nat.add_sub_cancel] at hv
          exact hv
        · rw [if_neg hn]
      · rw [absent i sub,mul_zero]; rfl
    _ = _ := repr_zero _ _

private theorem crit_taylor (q j k n : Nat) (P : Series K) (g : List (Nat×Series K)) :
    slice n (taylor q ((q-1)*k) j ((k,P)::g))=
      C (P.coeff n)*seriesPow (Z K) k+slice n (taylor q ((q-1)*k) j g) := by
  rw [taylor,Nat.sub_self,Nat.zero_mul,show X (K:=K) 0=1 from rfl,one_mulS,slice_add,slice_mono]

private theorem crit_shift (q j k n : Nat) (P : Series K) (g : List (Nat×Series K)) :
    slice n (shiftTaylor q ((q-1)*k) j ((k,P)::g))=
      C (P.coeff n)*seriesPow (Z K) (q*k)+slice n (shiftTaylor q ((q-1)*k) j g) := by
  rw [shiftTaylor,Nat.sub_self,Nat.zero_mul,show X (K:=K) 0=1 from rfl,one_mulS,slice_add,slice_mono]

private theorem sign_nz (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (w : Nat) :
    seriesPow (-(Z K)) w≠0 := by
  have mulnz {F G : Series K} (f : F≠0) (g : G≠0) : F*G≠0 := by
    obtain ⟨a,fa⟩:=exists_hasXOrder f; obtain ⟨b,gb⟩:=exists_hasXOrder g
    intro e; exact (hasXOrder_mul hd fa gb).2 (congrArg (fun s : Series K=>s.coeff (a+b)) e)
  have zn : -(Z K)≠0 := by
    intro e
    have h:=congrArg (fun s : Series K=>s.coeff 0) e
    change -((1:K)+0)=0 at h
    rw [add_zero] at h
    have h':=congrArg Neg.neg h; rw [negneg,neg_zero] at h'; exact hOne h'
  induction w with
  | zero => intro e; exact hOne (congrArg (fun s : Series K=>s.coeff 0) e)
  | succ w ih => exact mulnz zn ih

private theorem sub_to {a b c : Series K} (h : a-b=c) : a=c+b := by
  have e:=congrArg (fun s : Series K=>s+b) h
  dsimp only at e; rwa [sub_plus] at e

/-- On every positive chart, before the first coefficient of the forcing,
both the critical coefficient and the gauge vanish. At the first possible
nonzero coefficient only the critical monomial and the gauge survive. -/
theorem leading_identity {q w j k v : Nat} (hq : 1<q) (hw : w=(q-1)*k)
    (hj : 0<(q-1)*count q j) (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (P : Series K) (g : List (Nat×Series K)) (hg : ∀t∈g,(q-1)*t.1<w ∧ t.1≤k)
    (rt : (taylor q w j ((k,P)::g)).coeff 0=0)
    (low : ∀ n, n<v → slice n (residual q w j ((k,P)::g))=0) :
    (∀ n, n<v → P.coeff n=0 ∧ slice n (taylor q w j ((k,P)::g))=0) ∧
    slice v (residual q w j ((k,P)::g)) =
      C (P.coeff v)*seriesPow (Z K) (q*k)-seriesPow (-(Z K)) w*slice v (taylor q w j ((k,P)::g)) := by
  subst w
  let w := (q-1)*k
  let A := taylor q w j ((k,P)::g)
  let R := residual q w j ((k,P)::g)
  have self (n : Nat) (prev : ∀ t, t<n → P.coeff t=0 ∧ slice t A=0) :
      slice n R=C (P.coeff n)*seriesPow (Z K) (q*k)-seriesPow (-(Z K)) w*slice n A := by
    have sub (t : Nat) (hn : t<n) : slice t (taylor q w j g)=0 := by
      obtain ⟨z,a⟩:=prev t hn
      change slice t (taylor q ((q-1)*k) j ((k,P)::g))=0 at a
      rw [crit_taylor,z,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,zero_add] at a
      exact a
    change slice n (shiftTaylor q ((q-1)*k) j ((k,P)::g)-multiplier q w j*A)=_
    rw [slice_sub,crit_shift,shift_low hq g hg sub,add_zero,slice_multiplier hj A (fun t ht=>(prev t ht).2)]
  have base (n : Nat) (hn : n<v) : P.coeff n=0 ∧ slice n A=0 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have h:=self n (fun t ht=>ih t ht (by omega))
      rw [show slice n R=0 from low n hn] at h
      have e:=sub_to h.symm
      rw [zero_add] at e
      have at0 := congrArg (fun s : Series K=>s.coeff 0) e
      change (C (P.coeff n)*seriesPow (Z K) (q*k)).coeff 0=(_*slice n A).coeff 0 at at0
      rw [const_mul,show (seriesPow (Z K) (q*k)).coeff 0=1 from pos_zero _,mul_one,mul_constant,
          show (slice n A).coeff 0=0 from congrArg (fun s : Series K=>s.coeff n) rt,mul_zero] at at0
      refine ⟨at0,?_⟩
      rw [at0,show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul] at e
      apply Classical.byContradiction
      intro nz
      obtain ⟨i,oi⟩:=exists_hasXOrder (sign_nz hOne hd w)
      obtain ⟨b,ob⟩:=exists_hasXOrder nz
      exact (hasXOrder_mul hd oi ob).2 (congrArg (fun s : Series K=>s.coeff (i+b)) e.symm)
  exact ⟨base,self v base⟩

/-- If the first nonzero normalized coefficient of the forcing on the
d-th chart is a monomial Z^M and the shifted top term has degree qk, the
root order of their difference bounds the total weight. -/
theorem terminal_chart_bound {p q w d k v M i u : Nat}
    (hp : 1<p) (hq : 1<q) (ch : HasCharacteristic p K)
    (hw : w=(q-1)*k) (pos : 0<w) (hj : 0<(q-1)*count q d)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (P : Series K)
    (g : List (Nat×Series K)) (hg : ∀t∈g,(q-1)*t.1<w ∧ t.1≤k)
    (root : ∀r, q^d*r<w → (taylor q w d ((k,P)::g)).coeff r=0)
    (low : ∀ n, n<v → slice n (residual q w d ((k,P)::g))=0)
    (b : K) (bn : b≠0) (top : slice v (residual q w d ((k,P)::g))=C b*seriesPow (Z K) M)
    (diff : q*k=M+p^i*u) (nu : ¬p∣u) : w≤q^d*p^i := by
  let A := taylor q w d ((k,P)::g)
  have a0 : A.coeff 0=0 := root 0 (by simpa using pos)
  have e:=(leading_identity hq hw hj hOne hd P g hg a0 low).2
  rw [top] at e
  have eq' := sub_to e.symm
  have cg := congrArg (fun s : Series K=>s.coeff 0) eq'
  change (C (P.coeff v)*seriesPow (Z K) (q*k)).coeff 0=(C b*seriesPow (Z K) M).coeff 0+
    (seriesPow (-(Z K)) w*slice v A).coeff 0 at cg
  rw [const_mul,show (seriesPow (Z K) (q*k)).coeff 0=1 from pos_zero _,mul_one,const_mul,
    show (seriesPow (Z K) M).coeff 0=1 from pos_zero _,mul_one,mul_constant,
    show (slice v A).coeff 0=0 from congrArg (fun s : Series K=>s.coeff v) a0,mul_zero,add_zero] at cg
  have tie : (C b*seriesPow (Z K) M)*(seriesPow (Z K) (p^i*u)-1)=seriesPow (-(Z K)) w*slice v A := by
    apply add_cancel (c:=C b*seriesPow (Z K) M)
    rw [mul_sub,mul_one,sub_plus,add_comm (seriesPow (-(Z K)) w*slice v A),
      show (C b*seriesPow (Z K) M)*seriesPow (Z K) (p^i*u)=C b*seriesPow (Z K) (q*k) by rw [mul_assoc,←pow_sum,←diff],←cg]
    rw [cg] at eq' ⊢
    exact eq'
  have hcoef : HasXOrder (C b*seriesPow (Z K) M) 0 := by
    refine ⟨by omega,?_⟩
    rw [const_mul,show (seriesPow (Z K) M).coeff 0=1 from pos_zero _,mul_one]
    exact bn
  have ht := hasXOrder_mul hd hcoef (Jets.binomial_multiplicity hp ch hd nu (j:=i))
  rw [Nat.zero_add,tie] at ht
  by_cases bound : w≤q^d*p^i
  · exact bound
  · exfalso
    apply ht.2
    rw [mul_comm]
    apply mul_coeff_zero_of_left
    intro t h
    have a:=root t (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (by omega))
    exact congrArg (fun s : Series K=>s.coeff v) a

theorem prime_part {p s : Nat} (hp : 1<p) (hs : 0<s) :
    ∃ j u, ¬p∣u ∧ s=p^j*u := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : p∣s
    · obtain ⟨t,e⟩:=h
      have ht : 0<t := by
        by_cases z : t=0
        · simp_all
        · omega
      have lt : t<s := by rw [e]; simpa using Nat.mul_lt_mul_of_pos_right hp ht
      obtain ⟨j,u,nu,tu⟩:=ih t lt ht
      exact ⟨j+1,u,nu,by rw [e,tu,Nat.pow_succ',Nat.mul_assoc]⟩
    · exact ⟨0,s,h,by simp⟩

private theorem slice_double {q w M k a : Nat} (hM : M≤q*k) (sv : q*w-(q-1)*M=q*a)
    (D : Series K) (n : Nat) :
    slice n (normalize q w 1 (fun i=>D*binomialRows M i) (q*k))=
      C ((X (q*a)*D).coeff n)*seriesPow (Z K) M - C ((X (q*w)*D).coeff n)*seriesPow (Z K) 0 := by
  rw [norm_scalar,norm_binomial hM,sv,show count q 1=1 by simp [count],Nat.mul_one,Nat.mul_one,mul_sub]
  have h (e : Nat) : B (X e*D)=B D*B (X e) := by
    rw [mul_comm]; exact CarlitzSubspace.constants.mul ..
  have l := h (q*a)
  have r := h (q*w)
  change slice n (B D*(B (X (q*a))*seriesPow (Z (Series K)) M)-B D*B (X (q*w)))=_
  rw [←mul_assoc,←l,←r,slice_sub,slice_mono]
  have z : B (X (q*w)*D)=B (X (q*w)*D)*seriesPow (Z (Series K)) 0 := (mul_one _).symm
  rw [z,slice_mono]

/-- Both numerical chart bounds for a genuine Eulerian double over an
arbitrary finite field, obtained with no unformalized gauge or valuation
input. The stronger second inequality uses the full two-letter weight. -/
theorem double_degree_bounds (A : Alphabet K) {p f a i : Nat} (hp : FieldMoments.PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (ha : 0<a)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (hE : Geometric.Eulerian K A.elems.length [a,(A.elems.length-1)*p^i]) :
    ∃ j, A.elems.length-1∣a ∧ p^j∣a ∧ a≤p^i ∧
      a+(A.elems.length-1)*p^i≤A.elems.length^2*p^j := by
  let q := A.elems.length
  let h := p^i
  let w := a+(q-1)*h
  let M := q*h
  let v := q*a
  have ch:=FieldMoments.characteristic_of_prime_power A hOne hd hp eq
  obtain ⟨k,D,P,g,ew,D0,gs,all,r1⟩:=double_root_transport A hp hq eq ha hOne hd hE
  change w=(q-1)*k at ew
  change ∀j,normalize q w j (fun s=>D*binomialRows M s) (q*k)=residual q w j ((k,P)::g) at all
  have eh : 0<h := Nat.pow_pos (by have:=hp.1; omega)
  have e0 : 0<q-1 := by dsimp [q]; omega
  have hk : h<k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
    dsimp [w] at ew; omega
  have hM : M≤q*k := Nat.mul_le_mul_left _ (Nat.le_of_lt hk)
  have aeq : a=(q-1)*(k-h) := by
    rw [Nat.mul_sub]; dsimp [w] at ew; omega
  obtain ⟨j,u,nu,tu⟩:=prime_part hp.1 (show 0<k-h by omega)
  have pdiv : p^j∣a := ⟨(q-1)*u,by rw [aeq,tu]; ac_rfl⟩
  refine ⟨j,⟨k-h,aeq⟩,pdiv,Jets.double_first_bound A hp hq eq ha hOne hd hE,?_⟩
  have sv : q*w-(q-1)*M=q*a := by
    dsimp only [w,M]
    rw [Nat.mul_add,show q*((q-1)*h)=(q-1)*(q*h) by ac_rfl,Nat.add_sub_cancel]
  have vlt : v<q*w := Nat.mul_lt_mul_of_pos_left (show a<w by
    have := Nat.mul_pos e0 eh; dsimp [w]; omega) (by dsimp [q]; omega)
  have sl (n : Nat) : slice n (residual q w 1 ((k,P)::g)) =
       C ((X v*D).coeff n)*seriesPow (Z K) M-C ((X (q*w)*D).coeff n)*seriesPow (Z K) 0 := by
    rw [←all]; exact slice_double hM sv D n
  have low (n : Nat) (hn : n<v) : slice n (residual q w 1 ((k,P)::g))=0 := by
    rw [sl,Xcoeff,if_neg (by omega),Xcoeff,if_neg (by omega),show C (0:K)=0 from CarlitzSubspace.constants.zero,
        zero_mul,zero_mul,sub_eq_add_neg,add_neg]
  have top : slice v (residual q w 1 ((k,P)::g))=C 1*seriesPow (Z K) M := by
    rw [sl,Xcoeff,if_pos (Nat.le_refl _),Nat.sub_self,D0,Xcoeff,if_neg (by omega),
      show C (0:K)=0 from CarlitzSubspace.constants.zero,zero_mul,sub_eq_add_neg,neg_zero,add_zero]
  have diff : q*k=M+p^(f+j)*u := by
    dsimp only [M]
    calc
      _ = q*h+q*(k-h) := by rw [←Nat.mul_add,show h+(k-h)=k by omega]
      _ = _ := by rw [tu,Nat.pow_add,←eq]; dsimp only [q]; ac_rfl
  have gr (t : Nat×Series K) (ht : t∈g) : (q-1)*t.1<w ∧ t.1≤k := by
    obtain ⟨l,_,_⟩:=gs t ht
    change (q-1)*t.1<w at l
    exact ⟨l,Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (by rwa [←ew] : (q-1)*t.1<(q-1)*k))⟩
  have h:=terminal_chart_bound hp.1 hq ch ew (show 0<w by dsimp [w]; omega)
    (by simpa [count] using e0 : 0<(q-1)*count q 1) hOne hd P g gr
    (by simpa only [Nat.pow_one] using r1) low 1 hOne top diff nu
  change w≤q^2*p^j
  rw [Nat.pow_one,Nat.pow_add,←eq] at h
  simpa only [Nat.pow_two,Nat.mul_assoc] using h

/-- A positive Eulerian double with Eulerian tail lies in one of the
listed families (the repeated-head family only occurs at q=2). -/
theorem double_eulerian_family (A : Alphabet K) {p f a b : Nat} (hp : FieldMoments.PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f) (ha : 0<a) (hb : 0<b)
    (hOne : (1:K)≠0) (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0)
    (hE : Geometric.Eulerian K A.elems.length [a,b]) (hs : Geometric.Eulerian K A.elems.length [b]) :
    ∃ i n, Family p A.elems.length i n [a,b] := by
  obtain ⟨i,bi⟩:=(Jets.singleton_eulerian_iff A hp hq eq hOne hd hb).mp hs
  subst b
  obtain ⟨j,he,pd,first,second⟩:=double_degree_bounds A hp hq eq ha hOne hd hE
  let q := A.elems.length
  let E := [(q-1)*p^i]
  have family : Family p q i 0 E := Family.ordinary
  have sum : (a::E).sum≤q^(0+1)*p^i := by
    have z:=Nat.add_mul (q-1) 1 (p^i)
    rw [show q-1+1=q by dsimp [q]; omega,Nat.one_mul] at z
    change a+((q-1)*p^i+0)≤q^(0+1)*p^i
    simp only [Nat.zero_add,Nat.add_zero,Nat.pow_one]; omega
  have last : (q-1)*(q^0*p^i)+1≤q^(E.length+1)*p^j := by
    change (q-1)*(q^0*p^i)+1≤q^2*p^j
    rw [Nat.pow_zero,Nat.one_mul]
    change a+(q-1)*p^i≤q^2*p^j at second; omega
  rcases family_cons_of_bounds (v:=0) hp.1 hq eq ha family he pd (by simp : (a::E).sum=0+a+E.sum)
    sum last with ⟨z,hz⟩|⟨_,hz⟩
  · exact ⟨z,1,hz⟩
  · exact ⟨i,0,hz⟩

end MZV.Carlitz.Analytic.Leading
