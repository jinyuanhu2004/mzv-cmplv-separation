import ThakurGaussKernel
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz CarlitzSubspace FieldMoments FiniteFieldAverage Joint
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a*b) := ⟨mul_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a*b) := ⟨mul_comm⟩
private local instance {T : Type w} [CutoffRing T] : Std.Associative (fun a b : T => a+b) := ⟨add_assoc⟩
private local instance {T : Type w} [CutoffRing T] : Std.Commutative (fun a b : T => a+b) := ⟨add_comm⟩

private theorem negadd (a b : R) : -(a+b)= -a + -b := by
  symm;apply neg_unique
  calc _ = (-a+a)+(-b+b) := by ac_rfl
       _ = _ := by rw [left_neg,left_neg,add_zero]

private theorem negsub (a b : R) : -(a-b)= -a+b := by rw [sub_eq_add_neg,negadd,negneg]

theorem kernel_sub {q : Nat} (F : Frobenius R q) (b : Nat→R) (d : Nat) (x y : R) :
    kernel q b d (x-y)=kernel q b d x-kernel q b d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [kernel,ih,pow_sub F,mul_sub,kernel,kernel]
    simp only [sub_eq_add_neg,negadd,negneg];ac_rfl

theorem kernel_scale (A : Alphabet K) (C : ScalarMap K R) (hq : 1<A.elems.length)
    (one : (1:K)≠0) (hd : DomainLaw K) (b : Nat→R) (d : Nat) (a : K) (x : R) :
    kernel A.elems.length b d (C.cast a*x)=C.cast a*kernel A.elems.length b d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [kernel,ih,pow_mul,←C.pow,fixed A hq one hd,kernel,mul_sub]
    congr 1;ac_rfl

private theorem trSub {α : Type w} (L : List α) (F G : α → R) :
    trace L (fun a => F a-G a)=trace L F-trace L G := by
  induction L with
  | nil => change 0=0-0;rw [sub_eq_add_neg,neg_zero,add_zero]
  | cons a L ih =>
    change F a-G a+trace L _=(F a+trace L F)-(G a+trace L G)
    rw [ih];simp only [sub_eq_add_neg,negadd];ac_rfl

private def mixedTrace (A : Alphabet K) (C : ScalarMap K R) (x b : R) (k n : Nat) :=
  trace A.elems (fun a => C.cast (powK a k)*powK (x-C.cast a*b) n)

private theorem mixed_step (A : Alphabet K) (C : ScalarMap K R) (x b : R) (k n : Nat) :
    mixedTrace A C x b k (n+1)=x*mixedTrace A C x b k n-b*mixedTrace A C x b (k+1) n := by
  unfold mixedTrace
  have h (a : K) : C.cast (powK a k)*powK (x-C.cast a*b) (n+1)=
      x*(C.cast (powK a k)*powK (x-C.cast a*b) n)-
      b*(C.cast (powK a (k+1))*powK (x-C.cast a*b) n) := by
    change C.cast (powK a k)*((x-C.cast a*b)*powK (x-C.cast a*b) n)=x*_ - b*(C.cast (a*powK a k)*_)
    rw [sub_mul,mul_sub,C.mul];congr 1 <;> ac_rfl
  rw [trace_congr _ _ _ (fun a _ => h a),trSub,trace_mul,trace_mul]

theorem top_shift (A : Alphabet K) (C : ScalarMap K R) (one : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (x b : R) :
    trace A.elems (fun a => powK (x-C.cast a*b) (A.elems.length-1))= -powK (-b) (A.elems.length-1) := by
  let e := A.elems.length-1
  have claim (n k : Nat) (le : k+n≤e) : mixedTrace A C x b k n=
      if k+n=e then -powK (-b) n else 0 := by
    induction n generalizing k with
    | zero =>
      change trace A.elems (fun a => C.cast (powK a k)*1)=_
      simp only [mul_one,trace_cast,Nat.add_zero,powK]
      change C.cast (moment A k)=_
      rw [moment_formula A hq one hd]
      by_cases eq : k=e
      · subst k;rw [if_pos ⟨by dsimp [e];omega,Nat.dvd_refl _⟩,if_pos rfl,C.neg,C.one]
      · have bad : ¬ (0<k ∧ A.elems.length-1∣k) := by intro h;have v := Nat.le_of_dvd h.1 h.2;change e≤k at v;omega
        rw [if_neg bad,if_neg eq,C.zero]
    | succ n ih =>
      rw [mixed_step,ih k (by omega),if_neg (by omega),mul_zero,ih (k+1) (by omega)]
      by_cases eq : k+(n+1)=e
      · rw [if_pos eq,if_pos (by omega),powK,sub_eq_add_neg,zero_add,neg_mul,mul_neg]
      · rw [if_neg eq,if_neg (by omega),mul_zero,sub_eq_add_neg,neg_zero,add_zero]
  have h := claim e 0 (by omega)
  simpa [mixedTrace,C.one,powK,one_mul] using h

def latticeTrace (A : Alphabet K) (C : ScalarMap K R) (b : Nat → R) : Nat → (R→R) → R → R
  | 0,F,z => F z
  | n+1,F,z => trace A.elems (fun a => latticeTrace A C b n F (z-C.cast a*b n))

def latticeTest (q : Nat) (b : Nat → R) : Nat → R → R
  | 0,_ => 1
  | n+1,z => powK (kernel q b n z) (q-1)*latticeTest q b n z

theorem invariant_factor (A : Alphabet K) (C : ScalarMap K R) (b : Nat → R)
    (F G : R→R) (n : Nat) (invar : ∀i,i<n → ∀a∈A.elems,∀z,G (z-C.cast a*b i)=G z) (z : R) :
    latticeTrace A C b n (fun y => G y*F y) z=G z*latticeTrace A C b n F z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change trace A.elems _=G z*trace A.elems _
    rw [←trace_mul]
    apply trace_congr;intro a am
    rw [ih (fun i hi => invar i (by omega)),invar n (by omega) a am]

theorem test_trace (A : Alphabet K) (C : ScalarMap K R) (one : (1:K)≠0) (hd : DomainLaw K)
    (F : Frobenius R A.elems.length) (b : Nat → R) (n : Nat) (z : R) :
    latticeTrace A C b n (latticeTest A.elems.length b n) z=normTrace A.elems.length b n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    let q := A.elems.length
    have shift (a : K) (z : R) (i : Nat) :
        kernel q b n (z-C.cast a*b i)=kernel q b n z-C.cast a*kernel q b n (b i) := by
      rw [kernel_sub F,kernel_scale A C F.size one hd]
    have factor (z : R) : latticeTrace A C b n (latticeTest q b (n+1)) z=
        powK (kernel q b n z) (q-1)*normTrace q b n := by
      change latticeTrace A C b n (fun v => powK (kernel q b n v) (q-1)*latticeTest q b n v) z=_
      rw [invariant_factor,ih]
      intro i hi a _ v
      rw [shift,kernel_vanish F.size b i n hi,mul_zero,sub_eq_add_neg,neg_zero,add_zero]
    change trace A.elems (fun a => latticeTrace A C b n (latticeTest q b (n+1)) (z-C.cast a*b n))=_
    rw [trace_congr _ _ _ (fun a _ => (factor (z-C.cast a*b n)).trans (by rw [shift,mul_comm])),
      trace_mul,top_shift A C one hd F.size,mul_comm]
    rfl

end MZV.ThakurGauss
