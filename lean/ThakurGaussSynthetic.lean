import ThakurGaussCollection
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients ValueAlgebra
variable {K : Type u} {R : Type v} {E : Type w} [CutoffRing K] [CutoffRing R] [CutoffRing E]

private theorem map_kernel (V : ScalarMap R E) (q : Nat) (b : Nat→R) (d : Nat) (z : R) :
    V.cast (kernel q b d z)=kernel q (fun i=>V.cast (b i)) d (V.cast z) := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => rw [kernel,map_sub,V.mul,V.pow,V.pow,ih,ih];rfl

private theorem map_kernel_coeff (V : ScalarMap R E) (q : Nat) (b : Nat→R) (d i : Nat) :
    V.cast (kernelCoeff q b d i)=kernelCoeff q (fun j=>V.cast (b j)) d i := by
  induction d generalizing i with
  | zero => simp only [kernelCoeff];split <;> first | exact V.one | exact V.zero
  | succ d ih =>
    cases i with
    | zero => rw [kernelCoeff,V.neg,V.mul,V.pow,map_kernel,ih];rfl
    | succ i => rw [kernelCoeff,map_sub,V.pow,V.mul,V.pow,map_kernel,ih,ih];rfl

theorem map_model (V : ScalarMap R E) (q d N : Nat) (b W : Nat→R) (i : Nat) :
    V.cast (modelCoeff q d N b W i)=modelCoeff q d N (fun j=>V.cast (b j)) (fun j=>V.cast (W j)) i := by
  have sum (a : Nat→R) (n : Nat) : V.cast (degreeSum a n)=degreeSum (fun j=>V.cast (a j)) n := by
    induction n with
    | zero => exact V.zero
    | succ n ih => rw [degreeSum,V.add,ih];rfl
  rw [modelCoeff,sum,modelCoeff]
  apply degree_eq;intro j _;rw [V.mul];congr 1
  rw [raiseBy,raiseBy];split
  · rw [map_iter,map_kernel_coeff]
  · exact V.zero

theorem linear_poly (q : Nat) (W : Nat→R) (P : Series R→Series R) (hP : PolyFun R P) (n : Nat) :
    PolyFun R (fun z=>linear q (fun i=>constants.cast (W i)) (P z) n) := by
  induction n with
  | zero => exact polyfun_zero
  | succ n ih =>
    have new := polyfun_mul (polyfun_const (W n)) (polyfun_pow hP (q^n))
    have eq : (fun z=>linear q (fun i=>constants.cast (W i)) (P z) (n+1))=
      fun z=>linear q (fun i=>constants.cast (W i)) (P z) n+constants.cast (W n)*powK (P z) (q^n) := by
      funext z;change _+constants.cast (W n)*iterate q (P z) n=_;rw [iterate_power];rfl
    rw [eq];exact polyfun_add ih new

theorem geometric_poly (P : Series R→Series R) (hP : PolyFun R P) (t : Nat) :
    PolyFun R (fun z=>geometric (P z) t) := by
  induction t with
  | zero => exact polyfun_one
  | succ t ih => exact polyfun_add polyfun_one (polyfun_mul hP ih)

/-- Apply the rank-d packet trace directly to one coefficient of the
finite reciprocal of our tagged additive polynomial. -/
theorem synthetic_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (one : (1:K)≠0) (hd : DomainLaw K) (L H d N t k v : Nat)
    (nz : HasXOrder (trace (wordTable A.elems.length (d+N+1) t k)
      (wordValue (taggedModel (K:=K) A.elems.length L H d N))) v) :
    degreeOrder A one hd (k+1) d≤d*(k+1)+v+gamma A.elems.length d := by
  let q := A.elems.length
  let B := taggedB (K:=K) q L H d
  let W := taggedW (K:=K) q L H d
  let E := Series K
  let U := Series E
  let C : ScalarMap K (Series U) := comp constants (comp constants constants)
  let c := fun i=>constants.cast (modelCoeff q d N B W i)
  let F := fun z=>linear q c z (d+N+1)
  have ch := characteristic_of_prime_power A one hd hp size
  have fr : Frobenius (Series U) q :=
    ⟨hq,fun x y=>by
      dsimp only [q]
      rw [size]
      exact FieldFrobenius.pow_add_prime_power hp.1
        (FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic
          (FieldFrobenius.series_characteristic ch))) (FieldFrobenius.series_domain
          (FieldFrobenius.series_domain (FieldFrobenius.series_domain hd))) f x y⟩
  have fact (z : Series U) : F z=linear q (fun i=>constants.cast (W i)) (kernel q (fun i=>constants.cast (B i)) d z) (N+1) := by
    dsimp only [F,c];simp only [map_model];exact model_expansion fr _ _ _ _ _
  have poly : PolyFun U F := by
    rw [funext fact];exact linear_poly _ _ _ (kernel_poly q B d) _
  have inv (i : Nat) (id : i<d) (a : K) (z : Series U) :
      F (z-C.cast a*constants.cast (B i))=F z := by
    rw [fact,fact,kernel_sub fr,kernel_scale A C hq one hd,kernel_vanish hq _ _ _ id,mul_zero,
      sub_eq_add_neg,neg_zero,add_zero]
  have o (j : Nat) : HasXOrder (B j) (j+1) := by
    apply (mono_initial _ (j+1)).ord
    intro zero
    have n := congrArg (fun z : E=>z.coeff (tagShift q L H d j)) zero
    change (if tagShift q L H d j=tagShift q L H d j then (1:K) else 0)=0 at n
    exact one (by simpa using n)
  apply invariant_polynomial_bound A constants hp one hd size hq (seriesOne one)
    (FieldFrobenius.series_domain hd) fr B o d (fun z=>geometric (F z) t) (geometric_poly F poly t)
    (fun i id a _ z=>congrArg (fun x=>geometric x t) (inv i id a z)) k v
  rw [show (geometric (F (X 1)) t).coeff k=trace (wordTable q (d+N+1) t k)
    (wordValue (taggedModel (K:=K) q L H d N)) from geometric_words ..]
  exact nz

end MZV.ThakurGauss
