import CarlitzCanonicalRoot

/-! Infinity jets of the first nonzero translated canonical coefficients. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace
  CarlitzInterpolation CarlitzInterpolationAmbient ValueAlgebra Joint

variable {K : Type u} [CutoffRing K]

def reciprocalGap (m : Nat) : Series K := ⟨fun i => if m∣i then 1 else 0⟩

theorem reciprocalGap_unit (m : Nat) (positive : 0<m) : (1-X m)*reciprocalGap (K:=K) m=1 := by
  rw [sub_mul,one_mul]
  apply Series.ext;funext i
  change ((if m∣i then (1:K) else 0) - (X m*reciprocalGap (K:=K) m).coeff i)=(1:Series K).coeff i
  rw [monomial_mul_coeff]
  cases i with
  | zero =>
    rw [if_pos (Nat.dvd_zero _),if_neg (by omega : ¬m≤0),sub_eq_add_neg,neg_zero,add_zero];rfl
  | succ i =>
    by_cases hi : m≤i+1
    · rw [if_pos hi,one_mul]
      have equiv : m∣i+1-m ↔ m∣i+1 :=
        ⟨fun h => (show i+1-m+m=i+1 by omega) ▸ Nat.dvd_add h (Nat.dvd_refl _),fun h => Nat.dvd_sub h (Nat.dvd_refl _)⟩
      change (if m∣i+1 then (1:K) else 0)-(if m∣i+1-m then 1 else 0)=0
      simp only [equiv,sub_eq_add_neg,add_neg]
    · rw [if_neg hi,if_neg (fun h => hi (Nat.le_of_dvd (by omega) h))]
      change (0:K)-0=0
      rw [sub_eq_add_neg,add_neg]

theorem reciprocalGap_difference {m n : Nat} (one : (1:K)≠0) (pos : 0<m) (lt : m<n) :
    HasXOrder (reciprocalGap (K:=K) m-reciprocalGap n) m := by
  constructor
  · intro i hi
    change (if m∣i then (1:K) else 0)-(if n∣i then 1 else 0)=0
    cases i with
    | zero => rw [if_pos (Nat.dvd_zero _),if_pos (Nat.dvd_zero _),sub_eq_add_neg,add_neg]
    | succ i =>
      rw [if_neg (fun h => Nat.not_le.mpr hi (Nat.le_of_dvd (by omega) h)),
          if_neg (fun h => Nat.not_le.mpr (by omega : i+1<n) (Nat.le_of_dvd (by omega) h)),sub_eq_add_neg,add_neg]
  · change (if m∣m then (1:K) else 0)-(if n∣m then 1 else 0)≠0
    rw [if_pos (Nat.dvd_refl _),if_neg (fun h => Nat.not_le.mpr lt (Nat.le_of_dvd pos h)),sub_eq_add_neg,neg_zero,add_zero]
    exact one

variable (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- Normalize a first translated coefficient by the signed power of theta
so that its infinity expansion starts with one. -/
theorem normalized_root {g V : Nat} (lt : g<V) (r : Nat) (c : Coefficient one dom)
    (lead : (powK (theta one dom) g-powK (theta one dom) V)*c=powK (-1:Coefficient one dom) (r+1)) :
    (-(powK (-1:Coefficient one dom) (r+1)))*powK (theta one dom) V*c=
      (incl one dom).cast (reciprocalGap (V-g)) := by
  let I := incl one dom
  let t := theta one dom
  let G := powK t g
  let T := powK t V
  let sig := powK (-1:Coefficient one dom) (r+1)
  let unit := I.cast (1-X (V-g))
  let J := I.cast (reciprocalGap (V-g))
  have inv : unit*J=1 := by rw [←I.mul,reciprocalGap_unit _ (by omega),I.one]
  have shift : T*I.cast (X (V-g))=G := by
    have exp : T=G*powK t (V-g) := by change powK t V=powK t g*powK t (V-g);rw [←FieldMoments.pow_add];congr 1;omega
    rw [exp,mul_assoc,theta_exponents,mul_one]
  have scale : T*unit= -(G-T) := by
    change T*I.cast (1-X (V-g))=_
    rw [map_sub,I.one,mul_sub,mul_one,shift]
    apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  have sq : sig*sig=1 := by
    change powK _ _*powK _ _=1
    rw [←pow_mul,neg_mul,mul_neg,mul_one,negneg,pow_one_base]
  letI : Std.Associative (fun x y : Coefficient one dom => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one dom => x*y) := ⟨mul_comm⟩
  change -sig*T*c=J
  calc
    _ = -sig*(T*unit)*c*J := by rw [show -sig*(T*unit)*c*J=(-sig*T*c)*(unit*J) by ac_rfl,inv,mul_one]
    _ = (sig*((G-T)*c))*J := by rw [scale,neg_mul,mul_neg,negneg,mul_assoc sig]
    _ = J := by rw [lead,sq,one_mul]

/-- Distinct deficits have first translated coefficients whose signed
theta-normalizations differ at exactly x^(V-H), where x=1/θ. -/
theorem normalized_root_difference {g H V : Nat} (lt : g<H) (top : H<V) (r : Nat) (c d : Coefficient one dom)
    (lc : (powK (theta one dom) g-powK (theta one dom) V)*c=powK (-1:Coefficient one dom) (r+1))
    (ld : (powK (theta one dom) H-powK (theta one dom) V)*d=powK (-1:Coefficient one dom) (r+1)) :
    ∃ S : Series K, HasXOrder S (V-H) ∧
      (incl one dom).cast S=(-(powK (-1:Coefficient one dom) (r+1)))*powK (theta one dom) V*(d-c) := by
  refine ⟨reciprocalGap (V-H)-reciprocalGap (V-g),reciprocalGap_difference one (by omega) (by omega),?_⟩
  rw [map_sub,mul_sub,normalized_root one dom top r d ld,normalized_root one dom (by omega) r c lc]

end MZV.CarlitzCanonical
