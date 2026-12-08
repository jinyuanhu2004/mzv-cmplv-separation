import ThakurGaussEvaluation
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz CarlitzSubspace FieldMoments FiniteFieldAverage Joint GeneralGrowth PacketCoefficients
variable {K : Type u} {R : Type v} {E : Type w} [CutoffRing K] [CutoffRing R] [CutoffRing E]
private local instance {T : Type z} [CutoffRing T] : Std.Associative (fun a b : T => a+b) := ⟨add_assoc⟩
private local instance {T : Type z} [CutoffRing T] : Std.Commutative (fun a b : T => a+b) := ⟨add_comm⟩

def along (A : Alphabet K) (C : ScalarMap K R) (b : R) (F : R→R) (z : R) :=
  trace A.elems (fun a => F (z-C.cast a*b))
def lines (A : Alphabet K) (C : ScalarMap K R) : List R → (R→R) → R→R
  | [],F => F
  | b::bs,F => along A C b (lines A C bs F)

private theorem trace_interchange {α : Type x} {β : Type y} (xs : List α) (ys : List β) (g : α→β→R) :
    trace xs (fun a => trace ys (g a))=trace ys (fun b => trace xs (fun a => g a b)) := by
  induction xs with
  | nil => exact (FiniteFieldAverage.trace_zero ys).symm
  | cons a xs ih => exact (congrArg (trace ys (g a)+·) ih).trans (trace_add ys _ _).symm

theorem along_comm (A : Alphabet K) (C : ScalarMap K R) (a b : R) (F : R→R) :
    along A C a (along A C b F)=along A C b (along A C a F) := by
  funext z;unfold along
  rw [trace_interchange]
  apply trace_congr;intro i _
  apply trace_congr;intro j _
  congr 1;simp only [sub_eq_add_neg];ac_rfl

theorem lines_snoc (A : Alphabet K) (C : ScalarMap K R) (xs : List R) (b : R) (F : R→R) :
    lines A C (xs++[b]) F=along A C b (lines A C xs F) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change along A C a (lines A C (xs++[b]) F)=_
    rw [ih,along_comm];rfl

theorem lines_range (A : Alphabet K) (C : ScalarMap K R) (b : Nat→R) (d : Nat) (F : R→R) :
    lines A C ((List.range d).map b) F=latticeTrace A C b d F := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ,List.map_append,show [d].map b=[b d] from rfl,lines_snoc,ih];rfl

theorem iter_eval (A : Alphabet K) (C : ScalarMap K R) (xs : List R) (g : Nat→R) (M : Nat) :
    eval (iterAvg A C M g xs) M=lines A C xs (eval g M) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    funext z
    rw [iterAvg,eval_average A C b _ M M (Nat.le_refl _)]
    change trace A.elems (fun a => eval (iterAvg A C M g xs) M (z-C.cast a*b))=_
    rw [ih];rfl

private theorem cast_sum (V : ScalarMap R E) (g : Nat→R) (n : Nat) :
    V.cast (degreeSum g n)=degreeSum (fun i => V.cast (g i)) n := by
  induction n with
  | zero => exact V.zero
  | succ n ih => rw [degreeSum,V.add,ih];rfl

private theorem cast_avg (A : Alphabet K) (V : ScalarMap R E) (C : ScalarMap K R)
    (b : R) (g : Nat→R) (M n : Nat) :
    V.cast (avg A C b g M n)=avg A (comp V C) (V.cast b) (fun i => V.cast (g i)) M n := by
  unfold avg;rw [cast_sum]
  apply degree_eq;intro i _
  split
  · simp only [V.mul,V.pow,comp]
  · exact V.zero

private theorem cast_iter (A : Alphabet K) (V : ScalarMap R E) (C : ScalarMap K R)
    (xs : List R) (g : Nat→R) (M n : Nat) :
    V.cast (iterAvg A C M g xs n)=iterAvg A (comp V C) M (fun i => V.cast (g i)) (xs.map V.cast) n := by
  induction xs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    change V.cast (avg A C b (iterAvg A C M g bs) M n)=_
    rw [cast_avg,funext ih];rfl

theorem coeff_poly (g : Nat→R) (M n : Nat) :
    (poly g M (CarlitzSubspace.X 1)).coeff n=if n<M then g n else 0 := by
  induction M with
  | zero => rw [if_neg (by omega)];rfl
  | succ M ih =>
    change (poly g M (CarlitzSubspace.X 1)).coeff n+
      (monomial 0 (g M)*powK (CarlitzSubspace.X 1) M).coeff n=_
    rw [ih,Xpow,Nat.one_mul,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
    change _+g M*(if n=M then 1 else 0)=_
    by_cases e : n=M
    · subst n;rw [if_neg (by omega),if_pos rfl,if_pos (by omega),mul_one,zero_add]
    · by_cases l : n<M
      · rw [if_pos l,if_neg e,if_pos (by omega),mul_zero,add_zero]
      · rw [if_neg l,if_neg e,if_neg (by omega),mul_zero,add_zero]

theorem trace_coefficients (A : Alphabet K) (C : ScalarMap K R) (b : Nat→R) (d : Nat)
    (g : Nat→R) (M n : Nat) (hn : n<M) :
    (latticeTrace A (comp constants C) (fun i => constants.cast (b i)) d
      (poly g M) (CarlitzSubspace.X 1)).coeff n=iterAvg A C M g ((List.range d).map b) n := by
  let V : ScalarMap R (Series R) := constants
  let xs := (List.range d).map b
  have e := congrFun (iter_eval A (comp V C) (xs.map V.cast) (fun i => V.cast (g i)) M) (CarlitzSubspace.X 1)
  have gmap : iterAvg A (comp V C) M (fun i => V.cast (g i)) (xs.map V.cast)=
      fun i => V.cast (iterAvg A C M g xs i) := funext (fun i => (cast_iter A V C xs g M i).symm)
  rw [gmap,show xs.map V.cast=(List.range d).map (fun i=>V.cast (b i)) by simp [xs,List.map_map,Function.comp_def],
    lines_range] at e
  change poly (iterAvg A C M g xs) M (CarlitzSubspace.X 1)=
      latticeTrace A (comp constants C) (fun i => constants.cast (b i)) d (poly g M) (CarlitzSubspace.X 1) at e
  rw [←e,coeff_poly,if_pos hn]

theorem trace_test_times (A : Alphabet K) (C : ScalarMap K R) (one : (1:K)≠0) (hd : DomainLaw K)
    (F : Frobenius R A.elems.length) (b : Nat→R) (d : Nat) (P : R→R)
    (invar : ∀i,i<d → ∀a∈A.elems,∀z,P (z-C.cast a*b i)=P z) (z : R) :
    latticeTrace A C b d (fun v => P v*latticeTest A.elems.length b d v) z=P z*normTrace A.elems.length b d := by
  rw [invariant_factor A C b _ P d invar,test_trace A C one hd F]

private theorem kernel_cast {q : Nat} (V : ScalarMap R E) (b : Nat→R) (d : Nat) (z : R) :
    V.cast (kernel q b d z)=kernel q (fun i=>V.cast (b i)) d (V.cast z) := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => rw [kernel,map_sub,V.mul,V.pow,V.pow,ih,ih];rfl

theorem normalizer_cast {q : Nat} (V : ScalarMap R E) (b : Nat→R) (d : Nat) :
    V.cast (normTrace q b d)=normTrace q (fun i=>V.cast (b i)) d := by
  induction d with
  | zero => exact V.one
  | succ d ih => rw [normTrace,V.mul,V.neg,V.pow,V.neg,kernel_cast,ih];rfl

/-- A finite polynomial invariant under j directions of orders 1,...,j
has valuation at least the full Thakur packet minimum minus γ_j,
in every coefficient of z. The representation assumption says that
the test polynomial times P is the displayed finite polynomial. -/
theorem invariant_trace_bound (A : Alphabet K) (C : ScalarMap K E) {p : Nat} (hp : PrimeBase p)
    (one : (1:K)≠0) (hd : DomainLaw K) {f : Nat} (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (eOne : (1:E)≠0) (ed : DomainLaw E)
    (F : Frobenius (Series (Series E)) A.elems.length) (b : Nat→Series E)
    (orders : ∀i,HasXOrder (b i) (i+1)) (d : Nat) (P : Series (Series E)→Series (Series E))
    (G : Nat→Series E) (M n v : Nat) (hn : n<M)
    (invar : ∀i,i<d → ∀a∈A.elems,∀z,P (z-(comp constants (comp constants C)).cast a*constants.cast (b i))=P z)
    (repr : poly G M=fun z => P z*latticeTest A.elems.length (fun i=>constants.cast (b i)) d z)
    (pv : HasXOrder ((P (CarlitzSubspace.X 1)).coeff n) v) :
    degreeOrder A one hd (n+1) d≤d*(n+1)+v+gamma A.elems.length d := by
  let q := A.elems.length
  have ck := characteristic_of_prime_power A one hd hp size
  have h := trace_coefficients A (comp constants C) b d G M n hn
  rw [repr,trace_test_times A _ one hd F _ d P invar,←normalizer_cast constants] at h
  rw [mul_comm (P (CarlitzSubspace.X 1))] at h
  change (monomial 0 (normTrace q b d)*P (CarlitzSubspace.X 1)).coeff n=_ at h
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero] at h
  have no := hasXOrder_mul ed (normalizer_order hq eOne ed b orders d) pv
  rw [h] at no
  let xs := (List.range d).map b
  have oh (i : Fin xs.length) : HasXOrder xs[i] (0+i.val+1) := by
    have id : i.val<d := by simpa [xs] using i.isLt
    simpa [xs,List.getElem_range,id] using orders i.val
  obtain ⟨ks,u,kl,adm,low,_⟩ := rank_packets A C hp.1 ck one hd hq eOne ed xs 0 oh _ _ _ _ no.2
  have hf : 0<f := by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
  have H : FiniteUniqueMinimum p A.elems.length := size ▸ SheatsExchange.finite_unique_minimum hp.1 hf
  have len : ks.length=d := by simpa [xs] using kl
  obtain ⟨ls,lsmin⟩ := least_from_finite hp.1 (by omega : 0<n+1) H ⟨ks,len,adm⟩
  have least := lsmin.least ks len adm
  have exact' := order_from_least A hp.1 hq ck one hd (by omega : 0<n+1) lsmin
  have ord' := degreeOrder_spec A one hd (by omega : 0<n+1) d
  change offsetCost 0 ks+u≤gamma q d+v at low
  by_cases high : degreeOrder A one hd (n+1) d≤d*(n+1)+v+gamma q d
  · exact high
  · exact False.elim (exact'.2 (ord'.1 _ (by omega)))

end MZV.ThakurGauss
