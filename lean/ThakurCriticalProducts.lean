import ThakurCriticalWindow
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded bounded_mul)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

theorem agree_mul {P Q F : Series R} {v s : Int} (h : AgreeAt one hd P Q v) (lo : ChartBound one hd F s) :
    AgreeAt one hd (P*F) (Q*F) (v+s) := by
  unfold AgreeAt;rw [←sub_mul]
  have v:=chart_mul one hd h lo
  apply chart_mono one hd v;omega

theorem agree_swap_mul {P Q F : Series R} {v s : Int} (h : AgreeAt one hd P Q v) (lo : ChartBound one hd F s) :
    AgreeAt one hd (F*P) (F*Q) (s+v) := by
  rw [mul_comm F P,mul_comm F Q,Int.add_comm];exact agree_mul one hd h lo

theorem agree_neg {P Q : Series R} {v : Int} (h : AgreeAt one hd P Q v) :
    AgreeAt one hd (-P) (-Q) v := by
  have eq : -P- -Q=Q-P := by rw [sub_eq_add_neg,negneg,add_comm,sub_eq_add_neg]
  unfold AgreeAt;rw [eq];exact agree_symm one hd h

theorem agree_correct {P Q G : Series R} {v : Int} (h : AgreeAt one hd P Q v) :
    AgreeAt one hd (G-P) (G-Q) v := by
  have e : (G-P)-(G-Q)=Q-P := by
    have neg : -(G-Q)=Q-G := by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    rw [sub_eq_add_neg (G-P),neg,add_comm,sub_chain]
  unfold AgreeAt;rw [e];exact agree_symm one hd h

private theorem monos (i j : Nat) (a b : R) : monomial i a*monomial j b=monomial (i+j) (a*b) := by
  apply Series.ext;funext n
  rw [monomial_mul_coeff]
  change (if i≤n then a*(if n-i=j then b else 0) else 0)=(if n=i+j then a*b else 0)
  by_cases v : i≤n
  · rw [if_pos v];by_cases e : n=i+j
    · subst n;rw [if_pos (by omega),if_pos rfl]
    · rw [if_neg (by omega),if_neg e,mul_zero]
  · rw [if_neg v,if_neg (by omega)]

theorem chart_mono_product {P Q : Series R} {j k : Nat} {c b : R} {v s : Int}
    (co : FractionOrder hd c v) (bo : FractionOrder hd b s)
    (p : AgreeAt one hd P (monomial j c) v) (q : AgreeAt one hd Q (monomial k b) s) :
    AgreeAt one hd (P*Q) (monomial (j+k) (c*b)) (v+s) := by
  have l:=chart_monomial one hd co j
  have r:=chart_monomial one hd bo k
  have h:=agree_trans one hd (agree_mul one hd p (agree_bound one hd q r)) (agree_swap_mul one hd q l)
  rw [monos] at h;exact h

theorem represents_product {q : Nat} (hq : 1<q) {s t : Nat} {S T : Nat→Series K} {P Q : Poly R}
    (pr : Represents one hd hq s S P) (qr : Represents one hd hq t T Q) :
    Represents one hd hq (s+t) (fun n=>S n*T n) (P*Q) := by
  have pe : 0<q-1:=by omega
  have le : q*s/(q-1)+q*t/(q-1)≤q*(s+t)/(q-1) := (Nat.le_div_iff_mul_le pe).mpr (by
    rw [Nat.add_mul,Nat.mul_add];exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..))
  refine ⟨fun n hn=>bounded_mul pr.1 qr.1 n (by omega),(coefficients_closed one hd).mul pr.2.1 qr.2.1,?_⟩
  intro n;rw [(Polynomial.evaluate _).mul,pr.2.2 n,qr.2.2 n,(incl one hd).mul,FieldMoments.pow_add]
  letI : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩
  ac_rfl

end MZV.ThakurGauss
