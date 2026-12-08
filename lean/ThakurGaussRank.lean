import ThakurGaussTrace

/-! Finite-field translation by a full lattice of positive-order
infinity series. Each traced direction contributes one positive
carry-free (q−1)-divisible packet to a surviving coefficient. -/
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz Packets PacketCoefficients FieldMoments
  FiniteFieldAverage CarlitzSubspace GeneralGrowth Joint
variable {K : Type u} {E : Type v} {R : Type w} [CutoffRing K] [CutoffRing E] [CutoffRing R]

private local instance {T : Type x} [CutoffRing T] : Std.Associative (fun a b : T => a*b) := ⟨mul_assoc⟩
private local instance {T : Type x} [CutoffRing T] : Std.Commutative (fun a b : T => a*b) := ⟨mul_comm⟩

private theorem cast_binom (C : ScalarMap K R) (s k : Nat) :
    C.cast (negBinom (K:=K) s k)=negBinom (K:=R) s k := by
  cases s with
  | zero => by_cases e : k=0 <;> simp [negBinom,e,C.zero,C.one]
  | succ s =>
    cases k with
    | zero => rw [binom_zero,binom_zero,C.one]
    | succ k => rw [negBinom,map_sub,cast_binom C s (k+1),cast_binom C (s+1) k];symm;rw [negBinom]
termination_by s+k
decreasing_by all_goals omega

private theorem trace_cf {α : Type x} (l : List α) (g : α → Series R) (i : Nat) :
    (trace l g).coeff i=trace l (fun a => (g a).coeff i) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg ((g a).coeff i+·) ih

theorem avg_scaled_power (A : Alphabet K) (C : ScalarMap K R) (b : R) (n t : Nat) :
    (trace A.elems (fun a => powK (translate (C.cast a*b)) t)).coeff n=
    if n≤t then C.cast (negBinom (n+1) (t-n)*moment A (t-n))*powK b (t-n) else 0 := by
  rw [trace_cf]
  by_cases h : n≤t
  · rw [if_pos h]
    let k := t-n
    have each (a : K) : (powK (translate (C.cast a*b)) t).coeff n=
        (negBinom (K:=R) (n+1) k*powK b k)*C.cast (powK a k) := by
      rw [shift_power_coeff,if_pos h,pow_mul,←C.pow]
      dsimp [k];ac_rfl
    rw [trace_congr _ _ _ (fun a _ => each a),trace_mul,trace_cast,C.mul,cast_binom]
    change (_*powK b k)*C.cast (moment A k)=(_*C.cast (moment A k))*powK b k
    ac_rfl
  · rw [if_neg h,trace_congr _ _ (fun _ => (0:R)) (fun a _ => (shift_power_coeff _ t n).trans (if_neg h))]
    exact FiniteFieldAverage.trace_zero _

def avg (A : Alphabet K) (C : ScalarMap K R) (b : R) (g : Nat → R) (M n : Nat) : R :=
  degreeSum (fun t => if n≤t then
      C.cast (negBinom (n+1) (t-n)*moment A (t-n))*(powK b (t-n)*g t) else 0) M

theorem average_translation (A : Alphabet K) (C : ScalarMap K R) (b : R) (g : Nat → R) (M n : Nat) :
    (trace A.elems (fun a => poly g M (translate (C.cast a*b)))).coeff n=avg A C b g M n := by
  induction M with
  | zero => rw [trace_cf];exact FiniteFieldAverage.trace_zero _
  | succ M ih =>
    rw [show (fun a : K => poly g (M+1) (translate (C.cast a*b)))=
        (fun a => poly g M (translate (C.cast a*b))+constants.cast (g M)*powK (translate (C.cast a*b)) M) from rfl,
      trace_add,trace_mul]
    change _+_= _+_
    rw [ih,show (constants.cast (g M)*trace A.elems (fun a => powK (translate (C.cast a*b)) M)).coeff n=
      g M*(trace A.elems (fun a => powK (translate (C.cast a*b)) M)).coeff n from
      (monomial_mul_coeff 0 (g M) _ n).trans (by rw [if_pos (Nat.zero_le _),Nat.sub_zero]),avg_scaled_power]
    congr 1;dsimp only
    by_cases h : n≤M
    · simp only [if_pos h];ac_rfl
    · simp only [if_neg h,mul_zero]

def iterAvg (A : Alphabet K) (C : ScalarMap K R) (M : Nat) (g : Nat → R) : List R → Nat → R
  | [] => g
  | x::xs => avg A C x (iterAvg A C M g xs) M

theorem sum_coeff (g : Nat → Series E) (N m : Nat) :
    (degreeSum g N).coeff m=degreeSum (fun i => (g i).coeff m) N := by
  induction N with
  | zero => rfl
  | succ N ih => exact congrArg (·+(g N).coeff m) ih

theorem avg_packet (A : Alphabet K) (C : ScalarMap K E) {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length) (eOne : (1:E)≠0) (ed : DomainLaw E)
    (b : Series E) (j : Nat) (ord : HasXOrder b j) (g : Nat → Series E) (M n m : Nat)
    (nz : (avg A (comp constants C) b g M n).coeff m≠0) :
    ∃ k u, 0<k ∧ A.elems.length-1∣k ∧ (∀ i,digit p n i+digit p k i<p) ∧
      n+k<M ∧ j*k+u≤m ∧ (g (n+k)).coeff u≠0 := by
  unfold avg at nz
  rw [sum_coeff] at nz
  obtain ⟨t,tm,term⟩ := degree_nz _ _ nz
  by_cases h : n≤t
  · rw [if_pos h] at term
    let k := t-n
    have active : negBinom (K:=K) (n+1) k*moment A k≠0 := by
      intro z
      change negBinom (K:=K) (n+1) (t-n)*moment A (t-n)=0 at z
      rw [z,(comp constants C).zero,zero_mul] at term;exact term rfl
    have bin : negBinom (K:=K) (n+1) k≠0 := fun e => active (by rw [e,zero_mul])
    have mom : 0<k ∧ A.elems.length-1∣k := by
      apply Classical.byContradiction;intro bad
      apply active;rw [moment_formula A hq one hd,if_neg bad,mul_zero]
    have carry := (negative_lucas hp ch one hd (a:=n+1) (by omega) k).mp bin
    have keep : g t≠0 := by intro e;rw [e,mul_zero,mul_zero] at term;exact term rfl
    obtain ⟨u,ou⟩ := exists_hasXOrder keep
    have high := hasXOrder_mul ed (pow_order eOne ed ord k) ou
    rw [CarlitzSubspace.series_pow] at high
    have bound : j*k+u≤m := by
      apply Nat.le_of_not_lt; intro lt
      have vanished := high.1 _ lt
      change (monomial 0 (C.cast _)*(powK b k*g t)).coeff m≠0 at term
      rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,vanished,mul_zero] at term
      exact term rfl
    exact ⟨k,u,mom.1,mom.2,by simpa using carry,by dsimp [k];omega,bound,by
      rw [show n+k=t by dsimp [k];omega];exact ou.2⟩
  · rw [if_neg h] at term;exact False.elim (term rfl)

/-- Every coefficient surviving d traces in successively valued
directions j+1,...,j+d forces the full offset-cost p-admissible packet
vector. The coefficient of the untraced polynomial at the right end
is retained. -/
theorem rank_packets (A : Alphabet K) (C : ScalarMap K E) {p : Nat} (hp : 1<p)
    (ch : HasCharacteristic p K) (one : (1:K)≠0) (hd : DomainLaw K)
    (hq : 1<A.elems.length) (eOne : (1:E)≠0) (ed : DomainLaw E)
    (xs : List (Series E)) (j : Nat) (orders : ∀i : Fin xs.length,HasXOrder xs[i] (j+i.val+1))
    (g : Nat → Series E) (M n m : Nat) (nz : (iterAvg A (comp constants C) M g xs n).coeff m≠0) :
    ∃ ks u,ks.length=xs.length ∧ admissible p A.elems.length (n+1) ks ∧
      offsetCost j ks+u≤m ∧ (g (n+ks.sum)).coeff u≠0 := by
  induction xs generalizing j n m with
  | nil => exact ⟨[],m,rfl,True.intro,by simp [offsetCost],by simpa using nz⟩
  | cons x xs ih =>
    have xo := orders ⟨0,by simp⟩
    change HasXOrder x (j+0+1) at xo
    obtain ⟨k,v,pk,dvk,carry,_,bound,surv⟩ :=
      avg_packet A C hp ch one hd hq eOne ed x (j+1) (by simpa using xo)
        (iterAvg A (comp constants C) M g xs) M n m nz
    have rest (i : Fin xs.length) : HasXOrder xs[i] (j+1+i.val+1) := by
      have t := orders i.succ
      change HasXOrder xs[i] (j+(i.val+1)+1) at t
      rwa [show j+(i.val+1)+1=j+1+i.val+1 by omega] at t
    obtain ⟨ks,u,kl,ok,cost,tail⟩ := ih (j+1) rest (n+k) v surv
    refine ⟨k::ks,u,by simp [kl],⟨⟨pk,dvk⟩,by simpa using carry,by
      rwa [show n+1+k=n+k+1 by omega]⟩,?_,?_⟩
    · change (j+1)*k+offsetCost (j+1) ks+u≤m;omega
    · simpa only [List.sum_cons,Nat.add_assoc] using tail

end MZV.ThakurGauss
