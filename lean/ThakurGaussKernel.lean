import ThakurGaussRank
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a*b) := ⟨mul_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a*b) := ⟨mul_comm⟩
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a+b) := ⟨add_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a+b) := ⟨add_comm⟩

/-- The monic additive polynomial of the span of the first d directions. -/
def kernel (q : Nat) (b : Nat→R) : Nat → R → R
  | 0,y => y
  | d+1,y => powK (kernel q b d y) q-powK (kernel q b d (b d)) (q-1)*kernel q b d y

def normTrace (q : Nat) (b : Nat→R) : Nat → R
  | 0 => 1
  | d+1 => -(powK (-(kernel q b d (b d))) (q-1))*normTrace q b d

def gamma (q : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => q*gamma q j+(q-1)*(j+1)

theorem gamma_ellDegree {q : Nat} (hq : 1<q) (j : Nat) : gamma q j+j=ellDegree q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have d : ellDegree q (j+1)=q+q*ellDegree q j := by
      clear ih
      induction j with
      | zero => simp [ellDegree,Nat.pow_one]
      | succ j hr =>
        change q^(j+1+1)+ellDegree q (j+1)=q+q*(q^(j+1)+ellDegree q j)
        rw [hr,Nat.mul_add,Nat.pow_succ'];omega
    rw [d,←ih,gamma,Nat.mul_add q]
    have a : (q-1)*(j+1)+(j+1)=q*(j+1) := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
    rw [Nat.add_assoc,a,Nat.mul_succ];omega

private theorem negative_order {a : Series K} {k : Nat} (h : HasXOrder a k) : HasXOrder (-a) k :=
  ⟨fun m hm => by change -a.coeff m=0;rw [h.1 _ hm,neg_zero],fun e => h.2 (by
    have z := congrArg Neg.neg e
    change - -a.coeff k= -(0:K) at z
    simpa only [negneg,neg_zero] using z)⟩

private theorem dominant_right {a b : Series K} {i j : Nat} (oa : HasXOrder a i)
    (ob : HasXOrder b j) (lt : j<i) : HasXOrder (a-b) j := by
  rw [sub_eq_add_neg,add_comm]
  exact hasXOrder_add_of_zero_through (negative_order ob) (fun n le => oa.1 n (by omega))

/-- A smaller root has a strictly linear leading term under all
previous subspace polynomials. -/
theorem kernel_order {q : Nat} (hq : 1<q) (one : (1:K)≠0) (hd : DomainLaw K)
    (b : Nat→Series K) (orders : ∀i,HasXOrder (b i) (i+1)) (d : Nat)
    (y : Series K) {t : Nat} (small : d<t) (oy : HasXOrder y t) :
    HasXOrder (kernel q b d y) (gamma q d+t) := by
  induction d generalizing t y with
  | zero => simpa [kernel,gamma] using oy
  | succ d ih =>
    have left := pow_order one hd (ih y (by omega) oy) q
    have br := ih (b d) (by omega : d<d+1) (orders d)
    have right := hasXOrder_mul hd (pow_order one hd br (q-1)) (ih y (by omega) oy)
    rw [series_pow] at left right
    have rel : (gamma q d+(d+1))*(q-1)+(gamma q d+t)=gamma q (d+1)+t := by
      rw [gamma,Nat.add_mul,Nat.mul_comm (d+1),Nat.mul_comm (gamma q d) (q-1)]
      have v : (q-1)*gamma q d+gamma q d=q*gamma q d := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
      omega
    rw [rel] at right
    apply dominant_right left right
    rw [←rel,Nat.add_mul]
    have id (a : Nat) : a*q=a*(q-1)+a := by rw [←Nat.mul_succ,show (q-1).succ=q by omega]
    have grow := Nat.mul_lt_mul_of_pos_right small (show 0<q-1 by omega)
    rw [Nat.add_mul (gamma q d) t q,id (gamma q d),id t];omega

theorem normalizer_order {q : Nat} (hq : 1<q) (one : (1:K)≠0) (hd : DomainLaw K)
    (b : Nat→Series K) (orders : ∀i,HasXOrder (b i) (i+1)) (d : Nat) :
    HasXOrder (normTrace q b d) (gamma q d) := by
  induction d with
  | zero => exact one_order one
  | succ d ih =>
    have v := kernel_order hq one hd b orders d (b d) (by omega) (orders d)
    have o := hasXOrder_mul hd (negative_order (pow_order one hd (negative_order v) (q-1))) ih
    rw [series_pow] at o
    have same : (gamma q d+(d+1))*(q-1)+gamma q d=gamma q (d+1) := by
      rw [gamma,Nat.add_mul,Nat.mul_comm (d+1),Nat.mul_comm (gamma q d) (q-1)]
      have t : (q-1)*gamma q d+gamma q d=q*gamma q d := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
      omega
    rwa [same] at o

theorem kernel_zero {q : Nat} (hq : 1<q) (b : Nat→R) (d : Nat) : kernel q b d 0=0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [kernel,ih,pow_zero_base (by omega),mul_zero,sub_eq_add_neg,neg_zero,zero_add]

theorem kernel_vanish {q : Nat} (hq : 1<q) (b : Nat→R) (i d : Nat) (hi : i<d) : kernel q b d (b i)=0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [kernel]
    by_cases eq : i=d
    · subst i
      rw [mul_comm,show kernel q b d (b d)*powK (kernel q b d (b d)) (q-1)=powK (kernel q b d (b d)) q by
        exact congrArg (powK (kernel q b d (b d))) (show (q-1).succ=q by omega),sub_eq_add_neg,add_neg]
    · rw [ih (by omega),pow_zero_base (by omega),mul_zero,sub_eq_add_neg,neg_zero,zero_add]

end MZV.ThakurGauss
