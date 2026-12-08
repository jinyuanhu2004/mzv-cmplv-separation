import CarlitzPellarin
import CarlitzInterpolationAmbient

namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzPellarin ValueAlgebra Joint

variable {K : Type u} [CutoffRing K]

def standardHead {R : Type v} [CutoffRing R] {q : Nat} (N : Nodes R q) (k n : Nat) :=
  product q (iterate q N.t k) N.t n*invL N n

theorem standard_step {R : Type v} [CutoffRing R] {q : Nat} (N : Nodes R q) (k n : Nat) :
    (-bracket q N.t (n+1))*standardHead N k (n+1)=
      (N.t-iterate q (iterate q N.t n) k)*standardHead N k n := by
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  have unit : (-bracket q N.t (n+1))*(-N.inv n)=1 := by rw [neg_mul,mul_neg,negneg,N.unit]
  simp only [standardHead,product,invL,iter_iter,Nat.add_comm k n]
  calc
    _ = ((-bracket q N.t (n+1))*(-N.inv n))*
      ((N.t-iterate q N.t (n+k))*(product q (iterate q N.t k) N.t n*invL N n)) := by ac_rfl
    _ = _ := by rw [unit,one_mul]

section Ambient
variable (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

noncomputable def normalized (A : Alphabet K) (hq : 1<A.elems.length) (n u : Nat) :=
  powK (ell (nodes one dom hq) n) u*(incl one dom).cast (powerSum A n u)

theorem actual_special (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n k : Nat) :
    normalized one dom A hq n (A.elems.length^k-1)=standardHead (nodes one dom hq) k n := by
  obtain ⟨F,FS⟩ := ambient_frobenius one dom A hp size hq
  let q := A.elems.length
  let Q := q^k
  let N := nodes one dom hq
  let L := ell N n
  let V := invL N n
  let P := product q (iterate q N.t k) N.t n
  letI : Std.Associative (fun x y : Coefficient one dom => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one dom => x*y) := ⟨mul_comm⟩
  have s := special_sum A one dom F FS N (base one dom) n k
  rw [trace_reciprocals one dom A hp size hq] at s
  change (incl one dom).cast (powerSum A n (Q-1))=P*iterate q V k at s
  change powK L (Q-1)*((incl one dom).cast (powerSum A n (Q-1)))=P*V
  rw [s,iterate_power]
  have e : q^k=Q-1+1 := by have := Nat.pow_pos (by omega : 0<A.elems.length) (n:=k);change 0<Q at this;omega
  rw [show powK V (q^k)=V*powK V (Q-1) from congrArg (powK V) e]
  calc
    _ = (P*V)*(powK L (Q-1)*powK V (Q-1)) := by ac_rfl
    _ = _ := by rw [←pow_mul,show L*V=1 from unit_ell N n,pow_one_base,mul_one]

theorem normalized_scale (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (n s j : Nat) :
    normalized one dom A hq n (s*p^j)=powK (normalized one dom A hq n s) (p^j) := by
  unfold normalized
  rw [powerSum_scale_prime_power A one dom hp size,(incl one dom).pow,pow_mul,pow_iters]

theorem prime_frobenius (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) : Frobenius (Coefficient one dom) p :=
  ⟨hp.1,FieldFrobenius.pow_add_prime hp.1
    (scalar_characteristic one dom (characteristic_of_prime_power A one dom hp size)) (ambient_domain one dom)⟩

theorem pow_sub_scale (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) {g : Nat} (hg : ∃ j,g=p^j) (a b : Coefficient one dom) :
    powK (a-b) g=powK a g-powK b g := by
  obtain ⟨j,rfl⟩ := hg
  simpa only [iterate_power] using iter_sub (prime_frobenius one dom A hp size) j a b

/-- The actual Anderson–Thakur head factor obeys the two-node ratio in
cleared form, for B/g=q^k and g any power of the characteristic. -/
theorem head_step (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {g B : Nat} (hg : ∃ j,g=p^j)
    (ratio : ∃ k,B=A.elems.length^k*g) (n : Nat) :
    powK (-bracket A.elems.length (theta one dom) (n+1)) g*normalized one dom A hq (n+1) (B-g)=
      (powK (theta one dom) g-powK (iterate A.elems.length (theta one dom) n) B)*
        normalized one dom A hq n (B-g) := by
  obtain ⟨j,rfl⟩ := hg
  obtain ⟨k,rfl⟩ := ratio
  let g := p^j
  let q := A.elems.length
  let N := nodes one dom hq
  have weight : q^k*g-g=(q^k-1)*g := by rw [Nat.sub_mul,Nat.one_mul]
  change powK (-bracket q N.t (n+1)) g*normalized one dom A hq (n+1) (q^k*g-g)=
    (powK N.t g-powK (iterate q N.t n) (q^k*g))*normalized one dom A hq n (q^k*g-g)
  rw [weight,normalized_scale one dom A hp size hq,normalized_scale one dom A hp size hq,
    actual_special one dom A hp size hq,actual_special one dom A hp size hq,←pow_mul,
    standard_step,pow_mul,pow_sub_scale one dom A hp size ⟨j,rfl⟩,iterate_power q (iterate q N.t n) k,pow_iters]

theorem pure_head (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {B : Nat} (hb : ∃ j,B=p^j) (n : Nat) :
    normalized one dom A hq n (A.elems.length*B-B)=1 := by
  obtain ⟨j,rfl⟩ := hb
  have wt : A.elems.length*p^j-p^j=(A.elems.length^1-1)*p^j := by rw [Nat.pow_one,Nat.sub_mul,Nat.one_mul]
  rw [wt,normalized_scale one dom A hp size hq,actual_special one dom A hp size hq]
  let q := A.elems.length
  let N := nodes one dom hq
  have prod : product q (iterate q N.t 1) N.t n=ell N n := by
    have eq := product_ell N 0 n
    simpa only [Nat.zero_add,ell,one_mul] using eq
  change powK (product q (iterate q N.t 1) N.t n*invL N n) (p^j)=1
  rw [prod,unit_ell,pow_one_base]

end Ambient
end MZV.CarlitzCanonical

