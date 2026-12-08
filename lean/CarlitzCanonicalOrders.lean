import CarlitzCanonicalCutoffs
import ImpurePackets

namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient ValueAlgebra Joint

variable {K : Type u} [CutoffRing K]
section Ambient
variable (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

theorem shifted_theta {a e : Nat} (le : e≤a) :
    (incl one dom).cast (X a)*powK (theta one dom) e=(incl one dom).cast (X (a-e)) := by
  let I := incl one dom
  let t := theta one dom
  have eq : X (K:=K) a=X (a-e)*X e := by rw [Xadd];congr 1;omega
  change I.cast (X a)*powK t e=_
  rw [eq,I.mul,mul_assoc,mul_comm (I.cast (X e)) _,theta_exponents,mul_one]

theorem denominator_step (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ j,g=p^j) (ratio : ∃ k,B=A.elems.length^k*g)
    (bg : g≤B) (n : Nat) :
    let q := A.elems.length; let t := theta one dom; let I := incl one dom;
    powK (t-iterate q t (n+1)) B*I.cast (powerSum A (n+1) (B-g))=
      (powK t g-powK (iterate q t n) B)*I.cast (powerSum A n (B-g)) := by
  let q := A.elems.length
  let N := nodes one dom hq
  let t := N.t
  let b := -bracket q t (n+1)
  let I := incl one dom
  let s := B-g
  let Y := powK t g-powK (iterate q t n) B
  let S (d : Nat) := I.cast (powerSum A d s)
  let L := ell N n
  let V := invL N n
  letI : Std.Associative (fun a b : Coefficient one dom => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Coefficient one dom => a*b) := ⟨mul_comm⟩
  have he := head_step one dom A hp size hq hg ratio n
  change powK b g*(powK (b*L) s*S (n+1))=Y*(powK L s*S n) at he
  rw [pow_mul] at he
  have equ : powK b g*powK b s=powK b B := by rw [←FieldMoments.pow_add];congr 1;dsimp [s];omega
  have eq' : powK L s*(powK b B*S (n+1))=powK L s*(Y*S n) := by
    calc
      _ = powK b g*(powK b s*powK L s*S (n+1)) := by rw [←equ];ac_rfl
      _ = Y*(powK L s*S n) := he
      _ = _ := by ac_rfl
  have unit : powK V s*powK L s=1 := by rw [←pow_mul,mul_comm,show L*V=1 from unit_ell N n,pow_one_base]
  have e := congrArg (powK V s*·) eq'
  change powK V s*(powK L s*(powK b B*S (n+1)))=powK V s*(powK L s*(Y*S n)) at e
  rw [←mul_assoc,unit,one_mul,←mul_assoc,unit,one_mul] at e
  have flip : t-iterate q t (n+1)=b := by apply neg_unique;rw [bracket,sub_chain,sub_eq_add_neg,add_neg]
  change powK (t-iterate q t (n+1)) B*S (n+1)=Y*S n
  rw [flip];exact e

include one dom in
private theorem series_step (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ j,g=p^j) (ratio : ∃ k,B=A.elems.length^k*g)
    (bg : g≤B) (n : Nat) :
    let q := A.elems.length; let Q := q^(n+1); let D := q^n*B; let s := B-g;
    powK (X (Q-1)-1 : Series K) B*powerSum A (n+1) s=
      X (Q*B-D)*((X (D-g)-1)*powerSum A n s) := by
  let q := A.elems.length
  let t := theta one dom
  let I := incl one dom
  let Q := q^(n+1)
  let D := q^n*B
  let s := B-g
  let S (i : Nat) := powerSum A i s
  have pq : 1≤Q := Nat.pow_pos (by omega : 0<q)
  have gg : g≤D := Nat.le_trans bg (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<q)))
  have dd : D≤Q*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by omega) (by omega : n≤n+1))
  have eq := denominator_step one dom A hp size hq hg ratio bg n
  change powK (t-iterate q t (n+1)) B*I.cast (S (n+1))=(powK t g-powK (iterate q t n) B)*I.cast (S n) at eq
  rw [iterate_power,iterate_power,pow_iters] at eq
  have left : I.cast (X Q)*(t-powK t Q)=I.cast (X (Q-1)-1) := by
    rw [mul_sub,map_sub,I.one,show I.cast (X Q)*t=I.cast (X (Q-1)) from
      (show t=powK t 1 from (mul_one _).symm) ▸ shifted_theta one dom pq,
      mul_comm (I.cast (X Q)),theta_exponents]
  have right : I.cast (X D)*(powK t g-powK t D)=I.cast (X (D-g)-1) := by
    rw [mul_sub,map_sub,I.one,shifted_theta one dom gg,mul_comm (I.cast (X D)),theta_exponents]
  letI : Std.Associative (fun a b : Coefficient one dom => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Coefficient one dom => a*b) := ⟨mul_comm⟩
  have hdif : I.cast (X (Q*B-D))*I.cast (X D)=I.cast (X (Q*B)) := by rw [←I.mul,Xadd];congr 2;omega
  apply embed_injective one dom
  change I.cast (powK (X (Q-1)-1) B*S (n+1))=I.cast (X (Q*B-D)*((X (D-g)-1)*S n))
  rw [I.mul,I.pow,←left,pow_mul]
  calc
    _ = I.cast (X (Q*B))*(powK (t-powK t Q) B*I.cast (S (n+1))) := by rw [←I.pow,Xpow,mul_assoc]
    _ = I.cast (X (Q*B))*((powK t g-powK t D)*I.cast (S n)) := by rw [eq]
    _ = _ := by rw [←hdif,I.mul,I.mul,←right];ac_rfl

include one in
private theorem unit_order (m : Nat) (pm : 0<m) : HasXOrder (X m-1 : Series K) 0 := by
  refine ⟨by omega,?_⟩
  change (if 0=m then (1:K) else 0)-1≠0
  rw [if_neg (by omega),sub_eq_add_neg,zero_add]
  intro e;exact one (by simpa only [negneg,neg_zero] using congrArg Neg.neg e)

include one in
private theorem mono_order (m : Nat) : HasXOrder (X m : Series K) m := by
  refine ⟨fun n hn => if_neg (by omega),?_⟩
  change (if m=m then (1:K) else 0)≠0
  rwa [if_pos rfl]

theorem unique_order {s : Series K} {i j : Nat} (a : HasXOrder s i) (b : HasXOrder s j) : i=j := by
  by_cases e : i<j
  · exact False.elim (a.2 (b.1 _ e))
  by_cases e : j<i
  · exact False.elim (b.2 (a.1 _ e))
  omega

/-- Exact order of every canonical special weight, including nonprime
fields and arbitrary p-power rescaling. -/
theorem canonical_order (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃ j,g=p^j) (ratio : ∃ k,B=A.elems.length^k*g)
    (strict : g<B) (n : Nat) :
    degreeOrder A one dom (B-g) n = A.elems.length^n*B-B := by
  let q := A.elems.length
  let s := B-g
  have ps : 0<s := by dsimp [s];omega
  induction n with
  | zero => rw [degreeOrder_zero A one dom ps,Nat.pow_zero,Nat.one_mul,Nat.sub_self]
  | succ n ih =>
    let Q := q^(n+1)
    let D := q^n*B
    have pQ : 1<Q := Nat.lt_of_lt_of_le hq
      (by simpa [Q,q] using Nat.pow_le_pow_right (by omega : 0<A.elems.length) (show 1≤n+1 by omega))
    have bd : B≤D := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<q))
    have dd : D≤Q*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by omega) (by omega : n≤n+1))
    have high := degreeOrder_spec A one dom ps (n+1)
    have low := degreeOrder_spec A one dom ps n
    have L := hasXOrder_mul dom (pow_order one dom (unit_order one (Q-1) (by omega)) B) high
    have R := hasXOrder_mul dom (mono_order one (Q*B-D)) (hasXOrder_mul dom (unit_order one (D-g) (by omega)) low)
    rw [CarlitzSubspace.series_pow,series_step one dom A hp size hq hg ratio (Nat.le_of_lt strict) n] at L
    have e := unique_order L R
    simp only [Nat.zero_mul,Nat.zero_add] at e
    change degreeOrder A one dom (B-g) (n+1)=Q*B-D+degreeOrder A one dom (B-g) n at e
    change degreeOrder A one dom (B-g) n=D-B at ih
    change degreeOrder A one dom (B-g) (n+1)=Q*B-B
    omega

open GeneralGrowth Packets WordCuts

/-- Inclusion of the digit budgets for the negative binomial coefficients
forces strict separation of the degree-d power-sum orders. -/
theorem order_lt_of_digits (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length) {a b : Nat}
    (pa : 0<a) (ab : a<b) (digits : ∀ i,digit p (a-1) i≤digit p (b-1) i) {d : Nat} (pos : 0<d) :
    degreeOrder A one dom a d<degreeOrder A one dom b d := by
  have ch := characteristic_of_prime_power A one dom hp size
  have pb : 0<b := by omega
  obtain ⟨as,la⟩ := least_from_finite hp.1 pa minimum (has_admissible A hp.1 hq ch one dom a d pa)
  obtain ⟨bs,lb⟩ := least_from_finite hp.1 pb minimum (has_admissible A hp.1 hq ch one dom b d pb)
  have va := unique_order (degreeOrder_spec A one dom pa d) (order_from_least A hp.1 hq ch one dom pa la)
  have vb := unique_order (degreeOrder_spec A one dom pb d) (order_from_least A hp.1 hq ch one dom pb lb)
  obtain ⟨parts,load⟩ := (admissible_iff_budget hp.1 A.elems.length b pb bs).mp lb.good
  have fa : admissible p A.elems.length a bs := (admissible_iff_budget hp.1 _ a pa bs).mpr
    ⟨parts,fun i => Nat.lt_of_le_of_lt (Nat.add_le_add_right (digits i) _) (load i)⟩
  exact va ▸ vb ▸ Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ab pos) (la.least bs lb.len fa)

private theorem head_digits {p h H a b : Nat} (hp : 1<p) (hh : ∃ i,h=p^i) (hH : ∃ j,H=p^j)
    (inc : h<H) (pa : 0<a) (ah : a≤h) (pair : b+h=a+H) (i : Nat) :
    digit p (a-1) i≤digit p (b-1) i := by
  obtain ⟨j,rfl⟩ := hh;obtain ⟨k,rfl⟩ := hH
  have jk : j≤k := by
    by_cases e : j≤k
    · exact e
    · have := Nat.pow_le_pow_right (by omega : 0<p) (show k≤j by omega);omega
  have split : p^k=p^j*p^(k-j) := by rw [←Nat.pow_add];congr 1;omega
  have pos : 0<p^(k-j) := Nat.pow_pos (by omega)
  have eq : b-1=(a-1)+p^j*(p^(k-j)-1) := by rw [Nat.mul_sub,Nat.mul_one,←split];omega
  rw [eq,ImpurePackets.digit_block hp j (a-1) _ i (by omega)]
  by_cases cmp : i<j
  · rw [if_pos cmp];exact Nat.le_refl _
  · rw [if_neg cmp]
    have scale := Nat.pow_le_pow_right (by omega : 0<p) (show j≤i by omega)
    have hi : a-1<p^i := by omega
    rw [digit,Nat.div_eq_of_lt hi,Nat.zero_mod]
    exact Nat.zero_le _

private theorem same_length_order (v : Nat → Nat → Nat) (u x y : Word) (len : x.length=y.length)
    (lt : minChainOrder v x<minChainOrder v y) : minChainOrder v (u++x)<minChainOrder v (u++y) := by
  induction u with
  | nil => exact lt
  | cons a u ih =>
    change v a (u++x).length+minChainOrder v (u++x)<v a (u++y).length+minChainOrder v (u++y)
    simpa only [List.length_append,len] using Nat.add_lt_add_left ih (v a (u.length+y.length))

include one dom

/-- Inclusion of the digit budgets separates equal-depth canonical residuals after any common prefix. -/
theorem equal_depth_of_digits (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length)
    {h H B a b : Nat} (hh : ∃ j,h=p^j) (hH : ∃ j,H=p^j) (inc : h<H) (top : H<B)
    (small : ∃ k,B=A.elems.length^k*h) (large : ∃ k,B=A.elems.length^k*H)
    (pa : 0<a) (ab : a<b) (digits : ∀ i,digit p (a-1) i≤digit p (b-1) i) (u : Word) (r : Nat) :
    ¬Linked (zeta A) (u++a::word A.elems.length B h r) (u++b::word A.elems.length B H r) := by
  let q := A.elems.length
  let v := degreeOrder A one dom
  let tail := suffix q B r
  have heads : v a (tail.length+1)<v b (tail.length+1) :=
    order_lt_of_digits one dom A hp size hq minimum pa ab digits (by omega)
  have eq : v (B-h) tail.length=v (B-H) tail.length :=
    (canonical_order one dom A hp size hq hh small (by omega) tail.length).trans
      (canonical_order one dom A hp size hq hH large top tail.length).symm
  have bare : minChainOrder v (a::(B-h)::tail)<minChainOrder v (b::(B-H)::tail) := by
    change v a (tail.length+1)+(v (B-h) tail.length+_)<v b (tail.length+1)+(v (B-H) tail.length+_)
    rw [eq];exact Nat.add_lt_add_right heads _
  have ord := same_length_order v u (a::(B-h)::tail) (b::(B-H)::tail) (by simp) bare
  intro rel
  have growth := degree_growth_of_carlitz_sheats A hp size hq one dom minimum
  have o1 := zeta_order A one dom growth _ rel.1 rel.2.2.1
  have o2 := zeta_order A one dom growth _ rel.2.1 rel.2.2.2.1
  apply Nat.ne_of_lt ord
  rcases rel.2.2.2.2 with ⟨_,hc,e⟩|⟨_,hc,e⟩
  · exact order_eq_of_scaled dom hc o1 o2 e
  · exact (order_eq_of_scaled dom hc o2 o1 e).symm

/-- Longer canonical residuals in the manuscript's nonpositive-head-offset
range. The common prefix is arbitrary. The finite minimum is proved
in this library for all prime fields. -/
theorem nonpositive_offset (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (minimum : FiniteUniqueMinimum p A.elems.length)
    {h H B a b : Nat} (hh : ∃ j,h=p^j) (hH : ∃ j,H=p^j) (inc : h<H) (top : H<B)
    (small : ∃ k,B=A.elems.length^k*h) (large : ∃ k,B=A.elems.length^k*H)
    (pa : 0<a) (ah : a≤h) (pair : b+h=a+H) (u : Word) (r : Nat) :
    ¬Linked (zeta A) (u++a::word A.elems.length B h r) (u++b::word A.elems.length B H r) :=
  equal_depth_of_digits one dom A hp size hq minimum hh hH inc top small large pa (by omega)
    (head_digits hp.1 hh hH inc pa ah pair) u r

omit one dom in
theorem periodic_head_digits {p h H a b : Nat} (hp : 1<p) (hh : ∃ i,h=p^i) (hH : ∃ j,H=p^j)
    (inc : h<H) (pa : 0<a) (room : (a-1)%H<h) (pair : b+h=a+H) (i : Nat) :
    digit p (a-1) i≤digit p (b-1) i := by
  obtain ⟨j,rfl⟩ := hH
  let H := p^j
  let U := (a-1)%H
  let N := (a-1)/H
  let V := U+(H-h)
  have lo : U<h := room
  have split : U+H*N=a-1 := Nat.mod_add_div _ _
  have loV : V<H := by dsimp [V];omega
  have shifted : V+H*N=b-1 := by dsimp [V];omega
  have dig := head_digits hp hh ⟨j,rfl⟩ inc (a:=U+1) (b:=V+1) (by omega) (by omega)
    (by dsimp [V,H] at *;omega) i
  simp only [Nat.add_sub_cancel] at dig
  rw [←split,←shifted,ImpurePackets.digit_block hp j U N i (by omega),ImpurePackets.digit_block hp j V N i loV]
  by_cases ij : i<j
  · simpa only [if_pos ij] using dig
  · simp only [if_neg ij,Nat.le_refl]

/-- Unconditional prime-field specialization. -/
theorem nonpositive_offset_prime (A : Alphabet K) {p : Nat} (hp : PrimeBase p) (size : A.elems.length=p)
    {h H B a b : Nat} (hh : ∃ j,h=p^j) (hH : ∃ j,H=p^j) (inc : h<H) (top : H<B)
    (small : ∃ k,B=A.elems.length^k*h) (large : ∃ k,B=A.elems.length^k*H)
    (pa : 0<a) (ah : a≤h) (pair : b+h=a+H) (u : Word) (r : Nat) :
    ¬Linked (zeta A) (u++a::word A.elems.length B h r) (u++b::word A.elems.length B H r) :=
  nonpositive_offset one dom A (f:=1) hp (by simpa using size) (size ▸ hp.1)
    (by rw [size];exact PrimeGrowth.finite_minimum hp.1) hh hH inc top small large pa ah pair u r

end Ambient
end MZV.CarlitzCanonical

