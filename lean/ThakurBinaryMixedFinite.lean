import ThakurBinaryFiniteDecay

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local notation "I" => incl one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

theorem numerator_reversal (A : Alphabet K) (size : A.elems.length=2) {w : Nat}
    {S : Nat→Series K} {D : Nat→R}
    (num : Numerator one dom (by omega : 1<A.elems.length) w S)
    (pair : ∀n,Star one dom ((incl one dom).cast (S n)) (D n)) :
    ∃Q : Poly R,∀n, (Polynomial.evaluate (xp (2^n))).cast Q=
      (xp (n*w)*powK (units one dom n) w)*D n := by
  obtain ⟨P,_,rat,repr⟩:=num
  obtain ⟨Q,hQ⟩:=Star.poly_eval one dom P rat
  refine ⟨Q,fun n=>?_⟩
  have node:Star one dom (iterate A.elems.length θ n) (xp (2^n)) := by
    rw [iterate_power,size]
    have h:=(Star.thetaV one dom).pow one dom (2^n)
    change Star one dom _ (powK (xp 1) _) at h
    rwa [←BinaryFactors.x_pow,Nat.one_mul] at h
  have orig:=hQ node
  rw [repr] at orig
  have rep:=((ell_reversal one dom A size n).pow one dom w).mul one dom (pair n)
  have eq:=orig.functional one dom rep
  rwa [pow_mul,←BinaryFactors.x_pow] at eq

noncomputable def normalizedDegree (A : Alphabet K) (s n : Nat) : R :=
  finite one dom A s (n+1)+xp s*finite one dom A s n

theorem normalizedDegree_pair (A : Alphabet K) (size : A.elems.length=2) (s n : Nat) (sp : 0<s) :
    Star one dom (degree one dom A s n) (powK θ (n*s)*normalizedDegree one dom A s n) := by
  have eq:=degree_reversal one dom A size s n sp
  rwa [normalized_degree one dom A size] at eq

noncomputable def revDescending (A : Alphabet K) (N : Nat) : Word → R
  | []=>1
  | a::t=>degreeSum (fun n=> (powK θ (n*a)*normalizedDegree one dom A a n)*revDescending A n t) (N+1)

theorem revDescending_pair (A : Alphabet K) (size : A.elems.length=2) (N : Nat) (u : Word) (pos : Positive u) :
    Star one dom ((incl one dom).cast (Weak.descending A N u)) (revDescending one dom A N u) := by
  induction u generalizing N with
  | nil=>change Star one dom ((incl one dom).cast 1) 1;rw [(incl one dom).one];exact Star.oneV one dom
  | cons a u ih=>
    have each (n : Nat) : Star one dom ((incl one dom).cast (powerSum A n a*Weak.descending A n u))
        ((powK θ (n*a)*normalizedDegree one dom A a n)*revDescending one dom A n u) := by
      rw [(incl one dom).mul]
      exact (normalizedDegree_pair one dom A size a n (pos a (by simp))).mul one dom
        (ih n (fun i hi=>pos i (List.mem_cons_of_mem a hi)))
    let f:=fun n=>powerSum A n a*Weak.descending A n u
    let g:=fun n=>(powK θ (n*a)*normalizedDegree one dom A a n)*revDescending one dom A n u
    have sum (k : Nat) : Star one dom ((incl one dom).cast (degreeSum f k)) (degreeSum g k) := by
      induction k with
      | zero=>rw [degreeSum,(incl one dom).zero];exact Star.zeroV one dom
      | succ k ih=>rw [degreeSum,(incl one dom).add,degreeSum];exact ih.add one dom (each k)
    exact sum (N+1)

noncomputable def prefixFactor (A : Alphabet K) (P : Word) (n : Nat) : R :=
  xp (n*P.sum)*revDescending one dom A n P.reverse

theorem prefix_pair (A : Alphabet K) (size : A.elems.length=2) (P : Word) (pp : Positive P) (n : Nat) :
    Star one dom ((incl one dom).cast (Weak.inclusive A n P)) (powK θ (n*P.sum)*prefixFactor one dom A P n) := by
  unfold prefixFactor
  rw [←mul_assoc,show powK θ (n*P.sum)*xp (n*P.sum)=1 from theta_exponents one dom _,one_mul]
  exact revDescending_pair one dom A size n P.reverse (fun i hi=>pp i (List.mem_reverse.mp hi))

noncomputable def window (A : Alphabet K) (P : Word) (b c n : Nat) : R :=
  normalizedDegree one dom A b n*finite one dom A c n*prefixFactor one dom A P n

theorem window_pair (A : Alphabet K) (size : A.elems.length=2) (P : Word) (b c n : Nat)
    (pp : Positive P) (bp : 0<b) (cp : 0<c) :
    Star one dom ((incl one dom).cast (Weak.inclusive A n P*(powerSum A n b*cutoff (powerSum A) n [c])))
      (xp c*(powK θ (n*(P.sum+b+c))*window one dom A P b c n)) := by
  have pair:=(prefix_pair one dom A size P pp n).mul one dom
    ((normalizedDegree_pair one dom A size b n bp).mul one dom (singleton_reversal one dom A size n c cp))
  rw [(incl one dom).mul,(incl one dom).mul];change Star one dom _ _ at pair
  have tail : powK θ (n*c)*xp c*finite one dom A c n=powK θ ((n-1)*c)*finite one dom A c n := by
    cases n with
    | zero=>have eq:finite one dom A c 0=0:=(incl one dom).zero;rw [eq,mul_zero,mul_zero]
    | succ m=>rw [Nat.succ_mul m c,FieldMoments.pow_add,mul_assoc (powK θ (m*c)) (powK θ c) (xp c),show powK θ c*xp c=1 from theta_exponents one dom _,mul_one];rfl
  change Star one dom _ ((powK θ (n*P.sum)*prefixFactor one dom A P n)*
    ((powK θ (n*b)*normalizedDegree one dom A b n)*(powK θ ((n-1)*c)*finite one dom A c n))) at pair
  rw [←tail] at pair
  unfold window
  rw [Nat.mul_add,Nat.mul_add,FieldMoments.pow_add,FieldMoments.pow_add]
  apply Eq.mp _ pair
  congr 1;ac_rfl

theorem singleton_prefix (A : Alphabet K) (size : A.elems.length=2) {s : Nat} (sp : 0<s) (n : Nat) :
    prefixFactor one dom A [s] n=finite one dom A s (n+1) := by
  have p:=prefix_pair one dom A size [s] (by simpa [Positive] using sp) n
  have q:=singleton_reversal one dom A size (n+1) s sp
  have e:Weak.inclusive A n [s]=cutoff (powerSum A) (n+1) [s] := by
    change degreeSum (fun i=>powerSum A i s*1) (n+1)=_
    exact strict_step A s [] (n+1)
  rw [e] at p
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at p
  have eq:=p.functional one dom q
  have scaled:=congrArg (fun t:R=>xp (n*s)*t) eq
  change xp (n*s)*(powK θ (n*s)*_)=xp (n*s)*(powK θ (n*s)*_) at scaled
  simpa only [←mul_assoc,mul_comm (xp (n*s)) (powK θ (n*s)),show powK θ (n*s)*xp (n*s)=1 from theta_exponents one dom _,one_mul] using scaled

/-- The numerator of the actual mixed double cutoff follows from the weak
prefix periods and the mixed period itself. -/
theorem mixed_numerator (A : Alphabet K) (size : A.elems.length=2) (P : Word) (b c : Nat)
    (pp : Positive P) (bp : 0<b) (cp : 0<c)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P b [c]) :
    Numerator one dom (by omega : 1<A.elems.length) (P.sum+b+c)
      (degreeSum (fun n=>Weak.inclusive A n P*(powerSum A n b*cutoff (powerSum A) n [c]))) := by
  have hq:1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  have es:=EvenSingleton.singleton_eulerian one dom A prime_two sz hq cp (by rw [size];exact Nat.one_dvd _)
  have eN:=strict_cutoffs one dom A prime_two sz hq [c] (by simpa [Positive] using cp) (fun u T eq ne=>by
    cases u with
    | nil=>change [c]=T at eq;exact eq ▸ es
    | cons h u=>exact False.elim (ne (List.append_eq_nil_iff.mp (List.cons.inj eq).2.symm).2))
  have pN:=weak_cutoffs one dom A prime_two sz hq P pp pre
  have both:=product_numerator one dom A hq pN eN
  obtain ⟨x,lim,line⟩:=mix
  have eq : (fun n=>powerSum A n b*(Weak.inclusive A n P*cutoff (powerSum A) n [c]))=
      (fun n=>Weak.inclusive A n P*(powerSum A n b*cutoff (powerSum A) n [c])) := by
    funext n;ac_rfl
  have wt:b+(P.sum+[c].sum)=P.sum+b+c:=by simp;omega
  rw [←eq] at lim ⊢
  rw [←wt] 
  exact (extend one dom A prime_two sz hq bp both lim (by rw [wt];simpa using line)).1

noncomputable def firstDiff (A : Nat→R) : Nat→R
  | 0=>A 0
  | n+1=>A (n+1)+A n

theorem summation_by_parts (w : Nat) (f : Nat→R) (n : Nat) :
    degreeSum (fun i=>powK θ (i*w)*firstDiff one dom f i) (n+1)=
      degreeSum (fun i=>powK θ (i*w)*f i) (n+1)+powK θ w*degreeSum (fun i=>powK θ (i*w)*f i) n := by
  let D:=fun i=>degreeSum (fun j=>powK θ (j*w)*f j) i
  induction n with
  | zero=>simp only [degreeSum,firstDiff,mul_zero,add_zero]
  | succ n ih=>
    change degreeSum _ (n+1)+powK θ ((n+1)*w)*(f (n+1)+f n)=
      (D (n+1)+powK θ ((n+1)*w)*f (n+1))+powK θ w*(D n+powK θ (n*w)*f n)
    rw [ih,Nat.succ_mul,FieldMoments.pow_add];change
      (D (n+1)+powK θ w*D n)+(powK θ (n*w)*powK θ w)*(f (n+1)+f n)=_
    simp only [mul_add];ac_rfl

/-- For any positive weak prefix satisfying the period conditions, the
finite-place differences of its normalized mixed summands sum to zero.
The lower bound on every partial sum records the rate of convergence. -/
theorem mixed_finite_part (A : Alphabet K) (size : A.elems.length=2) (P : Word) (b c : Nat)
    (pp : Positive P) (bp : 0<b) (cp : 0<c)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P b [c]) :
    let w:=P.sum+b+c;let f:=window one dom A P b c
    ∃v:Int,∀n,Lower one dom (degreeSum (fun i=>powK θ (i*w)*firstDiff one dom f i) (n+1))
      (v+(2^n:Nat)-((n+1)*w:Nat)) := by
  let w:=P.sum+b+c
  let f:=window one dom A P b c
  let D:=fun n=>degreeSum (fun i=>powK θ (i*w)*f i) n
  let O:=fun n=>degreeSum (fun i=>Weak.inclusive A i P*(powerSum A i b*cutoff (powerSum A) i [c])) n
  have pair (n : Nat) : Star one dom ((incl one dom).cast (O n)) (xp c*D n) := by
    induction n with
    | zero=>change Star one dom ((incl one dom).cast 0) (xp c*0)
            rw [(incl one dom).zero,mul_zero];exact Star.zeroV one dom
    | succ n ih=>
      change Star one dom ((incl one dom).cast (O n+_)) (xp c*(D n+_))
      rw [(incl one dom).add,mul_add];exact ih.add one dom (window_pair one dom A size P b c n pp bp cp)
  obtain ⟨Q,qval⟩:=numerator_reversal one dom A size (mixed_numerator one dom A size P b c pp bp cp pre mix) pair
  obtain ⟨v,small⟩:=numerator_decay one dom A size w (fun i=>xp c*D i) Q qval
  refine ⟨v-c,fun n=>?_⟩
  rw [summation_by_parts]
  let z:=D (n+1)+powK θ w*D n
  have same:xp c*D (n+1)+powK θ w*(xp c*D n)=xp c*z:=by dsimp[z];rw [mul_add];ac_rfl
  have bound:=small n;rw [same] at bound
  by_cases nz:z=0
  · exact Or.inl nz
  obtain ⟨t,ord⟩:=fracOrder_exists one dom nz
  have le:=exact_le_lower one dom (fracOrder_mul one dom (xp_order one dom c) ord) bound
  exact Or.inr ⟨t,ord,by change v-c+(2^n:Nat)-((n+1)*w:Nat)≤t;omega⟩

end MZV.ThakurVisibility.BinaryPlace
