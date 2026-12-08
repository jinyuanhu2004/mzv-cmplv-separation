import FractionLimit
import CarlitzCutoffInterpolation
import ThakurWeakPeriods
/-! Euler–Carlitz for every positive singleton of weight divisible by q−1.
The normalized generating function has coefficients in the period lines,
as follows from its recurrence at the interpolation nodes. -/
namespace MZV.EvenSingleton
open Thakur Carlitz CutoffRing CarlitzSubspace CarlitzInterpolation FieldMoments FiniteFieldAverage
open ValueAlgebra CarlitzInterpolationAmbient CarlitzCutoffInterpolation Joint
open FractionLimit

section Algebra
variable {R : Type u} [CutoffRing R] {q : Nat}
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩

def normalized (N : Nodes R q) (k n : Nat) :=
  cutoffCoeff N (iterate q N.t n) k * powK (invL N n) k

def factor (N : Nodes R q) (i n : Nat) :=
  g N (iterate q N.t n) i * powK (invL N n) (q^i-1)

def ratio (N : Nodes R q) (i n : Nat) :=
  ell N n * powK (invL N (n-i)) (q^i)

private theorem dmul (x : R) (a : Nat→R) (m : Nat) :
    degreeSum a m*x=degreeSum (fun i=>a i*x) m := by
  induction m with
  | zero => exact zero_mul _
  | succ m ih => rw [degreeSum,degreeSum,add_mul,ih]

theorem recurrence (N : Nodes R q) {k : Nat} (pos : 0<k) (n : Nat) :
    normalized N k n= -degreeSum (fun i=>if 0<q^(i+1)-1 ∧ q^(i+1)-1≤k then
      factor N (i+1) n * normalized N (k-(q^(i+1)-1)) n else 0) (k+1) := by
  unfold normalized
  rw [cutoffCoeff,if_neg (by omega),neg_mul,dmul]
  congr 2
  funext i
  by_cases en : 0<q^(i+1)-1 ∧ q^(i+1)-1≤k
  · simp only [dif_pos en,if_pos en,factor]
    have eq : q^(i+1)-1 + (k-(q^(i+1)-1))=k := by omega
    have hp := FieldMoments.pow_add (invL N n) (q^(i+1)-1) (k-(q^(i+1)-1))
    rw [eq] at hp; rw [hp]; ac_rfl
  · simp only [dif_neg en,if_neg en,zero_mul]

theorem normalized_zero (N : Nodes R q) (n : Nat) : normalized N 0 n=1 := by
  rw [normalized,cutoffCoeff,if_pos rfl,powK,mul_one]

private theorem dhead (a : Nat→R) (m : Nat) (z : ∀i,0<i → a i=0) :
    degreeSum a (m+1)=a 0 := by
  induction m with
  | zero => exact zero_add _
  | succ m ih => rw [degreeSum,ih,z (m+1) (by omega),add_zero]

theorem first (hq : 1<q) (N : Nodes R q) (n : Nat) :
    normalized N (q-1) n= -factor N 1 n := by
  rw [recurrence N (by omega : 0<q-1),dhead]
  · simp only [Nat.zero_add,Nat.pow_one,show 0<q-1 by omega,Nat.le_refl,and_self,if_true,Nat.sub_self,normalized_zero,mul_one]
  · intro i hi
    have lt : q<q^(i+1) := by
      rw [Nat.pow_succ]; have hpos : 1<q^i := Nat.lt_of_lt_of_le hq (by simpa using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤i by omega))
      simpa using Nat.mul_lt_mul_of_pos_right hpos (by omega : 0<q)
    rw [if_neg (by omega)]

theorem factor_ratio (F : Frobenius R q) (N : Nodes R q) {i n : Nat} (le : i≤n) :
    factor N i n=invD N i*ratio N i n := by
  rw [factor,g_node F,coeff,if_pos le];simp only [iterate_power,ratio]
  have qi : 0<q^i := Nat.pow_pos (by have := F.size; omega)
  have split : powK (ell N n) (q^i)=ell N n*powK (ell N n) (q^i-1) := by
    exact congrArg (powK (ell N n)) (show q^i=(q^i-1)+1 by omega)
  rw [split]
  calc
    _ = (invD N i*(ell N n*powK (invL N (n-i)) (q^i))) *
      (powK (ell N n) (q^i-1)*powK (invL N n) (q^i-1)) := by ac_rfl
    _ = _ := by rw [←pow_mul,unit_ell,pow_one_base,mul_one]

theorem ratio_zero (N : Nodes R q) (n : Nat) : ratio N 0 n=1 := by
  simp only [ratio,Nat.sub_zero,Nat.pow_zero,powK,mul_one,unit_ell]

theorem ratio_step (N : Nodes R q) {i n : Nat} (le : i+1≤n) :
    ratio N (i+1) n=ratio N 1 n*powK (ratio N i (n-1)) q := by
  simp only [ratio,Nat.pow_one,pow_mul,pow_iters,Nat.pow_succ,show n-1-i=n-(i+1) by omega]
  have u : powK (invL N (n-1)) q*powK (ell N (n-1)) q=1 := by
    rw [←pow_mul,mul_comm,unit_ell,pow_one_base]
  calc
    _ = ell N n*powK (invL N (n-(i+1))) (q^i*q)*1 := (mul_one _).symm
    _ = _ := by rw [←u]; ac_rfl

end Algebra

section Limits
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩

private def Line (z : R) (j : Nat) (X : Nat→R) :=
  ∃ r : R, IsRational hd r ∧ Tends X (r*powK z j : R)

private theorem rpow {r : R} (hr : IsRational hd r) (k : Nat) : IsRational hd (powK r k : R) := by
  induction k with
  | zero => exact rational_one one hd
  | succ k ih => exact rational_mul hd hr ih

private theorem line_one (z : R) : Line one hd z 0 (fun _=>1) :=
  ⟨1,rational_one one hd,by rw [powK,mul_one];exact const _⟩

private theorem line_zero (z : R) (j : Nat) : Line one hd z j (fun _=>0) :=
  ⟨0,rational_zero one hd,by rw [zero_mul];exact const _⟩

private theorem line_const (z r : R) (hr : IsRational hd r) : Line one hd z 0 (fun _=>r) :=
  ⟨r,hr,by rw [powK,mul_one];exact const _⟩

private theorem line_product {z : R} {i j : Nat} {X Y : Nat→R}
    (lx : Line one hd z i X) (ly : Line one hd z j Y) :
    Line one hd z (i+j) (fun n=>X n*Y n) := by
  obtain ⟨r,hr,h⟩:=lx;obtain ⟨s,hs,t⟩:=ly
  refine ⟨r*s,rational_mul hd hr hs,?_⟩
  have eq : (r*powK z i)*(s*powK z j)=(r*s)*powK z (i+j) := by rw [FieldMoments.pow_add];ac_rfl
  rw [←eq];exact product h t

private theorem line_neg {z : R} {j : Nat} {X : Nat→R} (lx : Line one hd z j X) :
    Line one hd z j (fun n=> -(X n)) := by
  obtain ⟨r,hr,h⟩:=lx
  exact ⟨-r,rational_neg hd hr,by rw [neg_mul];exact negative h⟩

private theorem line_power {z : R} {i : Nat} {X : Nat→R} (lx : Line one hd z i X) (k : Nat) :
    Line one hd z (i*k) (fun n=>powK (X n) k) := by
  obtain ⟨r,hr,h⟩:=lx
  exact ⟨powK r k,rpow one hd hr _,by rw [←pow_iters,←pow_mul];exact power one hd h k⟩

private theorem line_sum {z : R} {j : Nat} (a : Nat→Nat→R) (m : Nat)
    (each : ∀i,i<m → Line one hd z j (a i)) : Line one hd z j (fun n=>degreeSum (fun i=>a i n) m) := by
  induction m with
  | zero => exact line_zero one hd z j
  | succ m ih =>
    obtain ⟨r,hr,h⟩:=ih (fun i hi=>each i (by omega))
    obtain ⟨s,hs,t⟩:=each m (by omega)
    exact ⟨r+s,rational_add hd hr hs,by rw [add_mul];exact sum h t⟩

private theorem line_congr {z : R} {j : Nat} {X Y : Nat→R} (lx : Line one hd z j X)
    (B : Nat) (eq : ∀n,B≤n → X n=Y n) : Line one hd z j Y := by
  obtain ⟨r,hr,h⟩:=lx; exact ⟨r,hr,FractionLimit.congr h B eq⟩

private theorem line_shift {z : R} {j : Nat} {X : Nat→R} (lx : Line one hd z j X) (k : Nat) :
    Line one hd z j (fun n=>X (n-k)) := by
  obtain ⟨r,hr,h⟩:=lx;exact ⟨r,hr,shift h k⟩

private theorem rat_theta : IsRational hd (theta one hd) :=
  ⟨1,X 1,_,one_poly,⟨1,fun j hj=>if_neg (by omega)⟩,rfl⟩

private theorem rat_bracket (q n : Nat) : IsRational hd (bracket q (theta one hd) n : R) := by
  rw [bracket,iterate_power,sub_eq_add_neg]
  exact rational_add hd (rpow one hd (rat_theta one hd) _) (rational_neg hd (rat_theta one hd))

private theorem rat_node (A : Alphabet K) {q : Nat} (hq : 1<q) (n : Nat) :
    IsRational hd ((nodes one hd hq).inv n) := by
  let N:=nodes one hd hq
  let b : R:=bracket q N.t (n+1)
  have hb : IsRational hd b := rat_bracket one hd q (n+1)
  have nz : b≠(0:R) := by
    intro ez; have u := N.unit n
    change b*N.inv n=1 at u; rw [ez,zero_mul] at u
    exact one (congrArg (fun v : Series K => v.coeff 0) (embed_injective one hd u.symm))
  obtain ⟨s,hs,eq⟩ := rational_inverse A one hd ⟨b,rational_in_algebra A hb⟩ hb (fun e=>nz (congrArg Subtype.val e))
  let v : R := s.val
  have e : v*b= (1:R) := eq
  have same : v=N.inv n := by
    calc
      v = v*(b*N.inv n) := by rw [show b*N.inv n=1 from N.unit n,mul_one]
      _ = N.inv n := by rw [←mul_assoc,e,one_mul]
  exact same ▸ hs

private theorem rat_D (A : Alphabet K) {q : Nat} (hq : 1<q) (i : Nat) :
    IsRational hd (@invD R _ q (nodes one hd hq) i) := by
  induction i with
  | zero => exact rational_one one hd
  | succ i ih => exact rational_mul hd (rat_node one hd A hq i) (rpow one hd ih _)


variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
local notation "N₀" => nodes one hd hq
local notation "z₀" => embed one hd (zeta A [q₀-1])
include hp size hq

private theorem actual {u : Nat} (pu : 0<u) (ev : q₀-1∣u) (n : Nat) :
    normalized N₀ u n=(incl one hd).cast (cutoff (powerSum A) n [u]) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
  change cutoffCoeff N₀ (iterate q₀ (theta one hd) n) (k+1)*powK (invL N₀ n) (k+1)=_
  rw [actual_cutoff one hd A hp size hq n k ev]
  let v:=(incl one hd).cast (cutoff (powerSum A) n [k+1])
  calc
    _ = v*(powK (ell N₀ n) (k+1)*powK (invL N₀ n) (k+1)) := by dsimp only [v];ac_rfl
    _ = _ := by rw [←pow_mul,unit_ell,pow_one_base,mul_one]

private theorem single_factor : Line one hd z₀ 1 (ratio N₀ 1) := by
  let b := bracket q₀ (theta one hd) 1
  have lim := FractionLimit.singleton one hd A (a:=q₀-1) (by omega)
  have line : Line one hd z₀ 1 (fun n=>(incl one hd).cast (cutoff (powerSum A) n [q₀-1])) :=
    ⟨1,rational_one one hd,by rw [powK,powK,mul_one,one_mul];exact lim⟩
  have lhs:=line_product one hd (line_const one hd z₀ b (rat_bracket one hd q₀ 1)) (line_neg one hd line)
  apply line_congr one hd lhs 1
  intro n hn
  have F:=(ambient_frobenius one hd A hp size hq).1
  have c:=first hq N₀ n
  rw [actual one hd A hp size hq (by omega) (Nat.dvd_refl _) n] at c
  have node:=factor_ratio F N₀ (i:=1) (n:=n) hn
  change b*(-(incl one hd).cast (cutoff (powerSum A) n [q₀-1]))=_
  rw [c,negneg,node,←mul_assoc]
  have u : b*invD N₀ 1=1 := by
    rw [invD,invD,pow_one_base,mul_one]
    exact (nodes one hd hq).unit 0
  rw [u,one_mul]

omit hp size hq in
private def geom (q : Nat) : Nat→Nat
  | 0 => 0
  | i+1 => 1+geom q i*q

omit hp size hq in
private theorem geom_weight {q : Nat} (hq : 1<q) (i : Nat) :
    (q-1)*geom q i=q^i-1 := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    have qi : 0<q^i := Nat.pow_pos (by omega)
    have t : (q^i-1)*q+q=q^i*q := by rw [←Nat.succ_mul,show (q^i-1).succ=q^i by omega]
    rw [geom,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,ih,Nat.pow_succ];omega

private theorem ratio_lines (i : Nat) : Line one hd z₀ (geom q₀ i) (ratio N₀ i) := by
  induction i with
  | zero =>
    exact line_congr one hd (line_one one hd z₀) 0 (fun n _ => (ratio_zero N₀ n).symm)
  | succ i ih =>
    have l:=line_product one hd (single_factor one hd A hp size hq)
      (line_power one hd (line_shift one hd ih 1) q₀)
    exact line_congr one hd l (i+1) (fun _ hn=>(ratio_step N₀ hn).symm)

private theorem factor_lines (i : Nat) : Line one hd z₀ (geom q₀ i) (factor N₀ i) := by
  have l:=line_product one hd (line_const one hd z₀ _ (rat_D one hd A hq i)) (ratio_lines one hd A hp size hq i)
  rw [Nat.zero_add] at l
  exact line_congr one hd l i (fun _ hn=>(factor_ratio (ambient_frobenius one hd A hp size hq).1 N₀ hn).symm)

private theorem all_lines (u : Nat) (div : q₀-1∣u) :
    Line one hd z₀ (u/(q₀-1)) (normalized N₀ u) := by
  have pe : 0<q₀-1 := by omega
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases az : u=0
    · subst u;rw [Nat.zero_div];exact line_congr one hd (line_one one hd z₀) 0
        (fun n _=>(normalized_zero N₀ n).symm)
    let term (i n : Nat) : R := if 0<q₀^(i+1)-1 ∧ q₀^(i+1)-1≤u then
      factor N₀ (i+1) n*normalized N₀ (u-(q₀^(i+1)-1)) n else 0
    have each (i : Nat) : Line one hd z₀ (u/(q₀-1)) (term i) := by
      by_cases h : 0<q₀^(i+1)-1 ∧ q₀^(i+1)-1≤u
      · have dv : q₀-1∣q₀^(i+1)-1 := ⟨_,(geom_weight hq (i+1)).symm⟩
        have rest := Nat.dvd_sub div dv
        have il := ih (u-(q₀^(i+1)-1)) (by omega) rest
        have l:=line_product one hd (factor_lines one hd A hp size hq (i+1)) il
        have eq : geom q₀ (i+1)+(u-(q₀^(i+1)-1))/(q₀-1)=u/(q₀-1) := by
          apply Nat.eq_of_mul_eq_mul_left pe
          rw [Nat.mul_add,geom_weight hq,Nat.mul_div_cancel' rest,Nat.mul_div_cancel' div];omega
        simpa only [term,if_pos h,eq] using l
      · simpa only [term,if_neg h] using line_zero one hd z₀ (u/(q₀-1))
    have all := line_neg one hd (line_sum one hd term (u+1) (fun i _=>each i))
    exact line_congr one hd all 0 (fun n _=>(recurrence N₀ (by omega : 0<u) n).symm)

include one hd
/-- Euler–Carlitz singleton sufficiency for the actual strict Thakur series.
No weight-grading, spanning or coaction assumption enters this result. -/
theorem singleton_eulerian {u : Nat} (pu : 0<u) (div : q₀-1∣u) :
    Thakur.Weak.Eulerian A [u] := by
  obtain ⟨r,hr,lim⟩:=all_lines one hd A hp size hq u div
  have lim' := FractionLimit.congr lim 0 (fun n _=>actual one hd A hp size hq pu div n)
  have eq := FractionLimit.unique (FractionLimit.singleton one hd A pu) lim'
  have small : zeta A [q₀-1]=li q₀ [q₀-1] := by
    apply zeta_eq_li_of_degreeFactors
    intro b hb d;obtain rfl:=List.mem_singleton.mp hb
    exact CarlitzSubspace.actual_small_power A one hd hp size hq d _ (by omega) (by omega)
  have ec : (seriesPow (li (K:=K) q₀ [q₀-1]) (u/(q₀-1))).coeff 0=1 := by
    rw [←small]
    induction u/(q₀-1) with
    | zero => rfl
    | succ k ih => rw [seriesPow,mul_constant,singleton_constant,ih,mul_one]
  refine ⟨by simpa using div,?_⟩
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
  apply rational_multiple_from_ambient A one hd hq _ _ (fun h=>one (ec.symm.trans h)) r hr
  rw [embedded_pow,←small];exact eq

end Limits
end MZV.EvenSingleton
