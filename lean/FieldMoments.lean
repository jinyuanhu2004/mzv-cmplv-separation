import ThakurSeries

/-! Power moments of the coefficient field, computed from its finite alphabet. -/
namespace MZV.FieldMoments

open CutoffRing Thakur
variable {K : Type u} [CutoffRing K]

def powK (a : K) : Nat → K
  | 0 => 1
  | n+1 => a*powK a n

def fieldSum (g : K → K) : List K → K
  | [] => 0
  | a::xs => g a + fieldSum g xs

def moment (A : Alphabet K) (k : Nat) : K := fieldSum (fun a => powK a k) A.elems

private def Domain (K : Type u) [CutoffRing K] := ∀ x y : K, x≠0 → y≠0 → x*y≠0

theorem pow_add (a : K) (m n : Nat) : powK a (m+n)=powK a m*powK a n := by
  induction m with
  | zero => simp [powK,mul_comm (1:K),mul_one]
  | succ m ih => rw [Nat.succ_add,powK,ih,powK,mul_assoc]

theorem pow_mul (a b : K) (k : Nat) : powK (a*b) k=powK a k*powK b k := by
  induction k with
  | zero => simp [powK,mul_one]
  | succ k ih =>
    simp only [powK,ih]
    letI : Std.Associative (fun x y : K => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : K => x*y) := ⟨mul_comm⟩
    ac_rfl

private theorem cancelAdd {a b c : K} (h : a+c=b+c) : a=b := by
  simpa only [add_assoc,add_neg,add_zero] using congrArg (fun x : K => x + -c) h

private theorem sub_add (a b : K) : a-b+b=a := by
  rw [sub_eq_add_neg,add_assoc,add_comm (-b),add_neg,add_zero]

private theorem eq_of_sub {a b : K} (h : a-b=0) : a=b := by
  have e := sub_add a b
  rw [h,zero_add] at e
  exact e.symm

private theorem mul_cancel (hd : Domain K) {a b c : K} (hc : c≠0) (h : a*c=b*c) : a=b := by
  by_cases d : a-b=0
  · exact eq_of_sub d
  · exfalso; apply hd _ _ d hc
    apply cancelAdd (c:=b*c)
    rw [←add_mul,sub_add,zero_add,h]

private theorem sum_perm (g : K → K) {xs ys : List K} (p : xs.Perm ys) :
    fieldSum g xs=fieldSum g ys := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [fieldSum,ih]
  | swap a b xs => simp only [fieldSum,←add_assoc,add_comm (g a) (g b)]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sum_map (g f : K → K) (xs : List K) :
    fieldSum g (xs.map f) = fieldSum (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,fieldSum,ih]


omit [CutoffRing K] in
private theorem perm_of_size {xs ys : List K} (nx : xs.Nodup)
    (inc : ∀ a∈xs, a∈ys) (len : xs.length=ys.length) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    obtain ⟨na,nn⟩ := List.nodup_cons.mp nx
    have m := inc a (List.mem_cons_self ..)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨m,ih nn ?_ ?_⟩
    · intro b hb
      have ne : b≠a := by intro e; subst b; exact na hb
      apply (List.mem_erase_of_ne ne).mpr
      exact inc b (List.mem_cons_of_mem a hb)
    · rw [List.length_erase_of_mem m,←len];simp

omit [CutoffRing K] in
/-- An injection of the finite alphabet into itself permutes its entries. -/
theorem map_perm (A : Alphabet K) (f : K → K) (inj : ∀ {a b}, f a=f b → a=b) :
    (A.elems.map f).Perm A.elems := by
  have nod : (A.elems.map f).Nodup :=
    List.pairwise_map.mpr (A.nodup.imp (fun h eq => h (inj eq)))
  exact perm_of_size nod (fun a _ => A.complete a) (by simp)


private def monicEval : List K → K → K
  | [], _ => 1
  | a::cs, x => a+x*monicEval cs x

private def quotient (b : K) : List K → List K
  | [] => []
  | [_] => []
  | _::a::cs => monicEval (a::cs) b :: quotient b (a::cs)

private theorem quotient_length (b : K) (a : K) (cs : List K) :
    (quotient b (a::cs)).length=cs.length := by
  induction cs generalizing a with
  | nil => rfl
  | cons x cs ih =>
    change (quotient b (x::cs)).length+1=cs.length+1
    rw [ih]

private theorem quotient_identity (a b x : K) (cs : List K) :
    monicEval (a::cs) x + b*monicEval (quotient b (a::cs)) x =
    monicEval (a::cs) b + x*monicEval (quotient b (a::cs)) x := by
  letI : Std.Associative (fun i j : K => i+j) := ⟨add_assoc⟩
  letI : Std.Commutative (fun i j : K => i+j) := ⟨add_comm⟩
  letI : Std.Associative (fun i j : K => i*j) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun i j : K => i*j) := ⟨mul_comm⟩
  induction cs generalizing a with
  | nil => simp only [monicEval,quotient,mul_one]; ac_rfl
  | cons c cs ih =>
    let L := c::cs
    let Q := monicEval (quotient b L) x
    change (a+x*monicEval L x)+b*(monicEval L b+x*Q) =
      (a+b*monicEval L b)+x*(monicEval L b+x*Q)
    calc
      _ = (a+b*monicEval L b)+x*(monicEval L x+b*Q) := by simp only [mul_add]; ac_rfl
      _ = _ := by rw [show monicEval L x+b*Q=monicEval L b+x*Q from ih c]

private theorem root_bound (hOne : (1:K)≠0) (hd : Domain K)
    (cs roots : List K) (nd : roots.Nodup) (hr : ∀ x∈roots, monicEval cs x=0) :
    roots.length≤cs.length := by
  induction roots generalizing cs with
  | nil => exact Nat.zero_le _
  | cons b roots ih =>
    have hb := hr b (List.mem_cons_self ..)
    cases cs with
    | nil => exact False.elim (hOne hb)
    | cons a cs =>
      obtain ⟨bn,nroots⟩ := List.nodup_cons.mp nd
      have bound := ih (quotient b (a::cs)) nroots (fun x hx => by
        have hh := quotient_identity a b x cs
        rw [hb,hr x (List.mem_cons_of_mem b hx),zero_add,zero_add] at hh
        apply Classical.byContradiction
        intro hn
        have e := mul_cancel hd hn hh
        exact bn (e ▸ hx))
      rw [quotient_length] at bound
      exact Nat.succ_le_succ bound

private noncomputable def others (A : Alphabet K) : List K := by
  classical
  exact A.elems.erase 0

private theorem others_data (A : Alphabet K) :
    (others A).Nodup ∧ (others A).length=A.elems.length-1 ∧
      (∀ x : K, x∈others A ↔ x≠0) ∧ A.elems.Perm (0::others A) := by
  classical
  have hz := A.complete (0:K)
  have perm : A.elems.Perm (0::others A) := List.perm_cons_erase hz
  obtain ⟨nozero,nd⟩ := List.nodup_cons.mp (perm.nodup A.nodup)
  refine ⟨nd,List.length_erase_of_mem hz,?_,perm⟩
  intro x
  constructor
  · intro h eq; subst x; exact nozero h
  · intro hn
    exact (List.mem_erase_of_ne hn).mpr (A.complete x)

private def prod : List K → K
  | [] => 1
  | a::xs => a*prod xs

private theorem prod_perm {xs ys : List K} (h : xs.Perm ys) : prod xs=prod ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [prod,ih]
  | swap a b xs => simp only [prod,←mul_assoc,mul_comm a b]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem prod_map (c : K) (xs : List K) :
    prod (xs.map (fun x => x*c)) = powK c xs.length * prod xs := by
  induction xs with
  | nil => simp [prod,powK,mul_one]
  | cons a xs ih =>
    simp only [List.map_cons,prod,ih,List.length_cons,powK]
    letI : Std.Associative (fun x y : K => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : K => x*y) := ⟨mul_comm⟩
    ac_rfl

private theorem prod_nonzero (hOne : (1:K)≠0) (hd : Domain K) (xs : List K)
    (h : ∀ a∈xs,a≠0) : prod xs≠0 := by
  induction xs with
  | nil => exact hOne
  | cons a xs ih => exact hd _ _ (h a (List.mem_cons_self ..)) (ih (fun x m => h x (List.mem_cons_of_mem a m)))

/-- Each nonzero element of a finite coefficient domain satisfies u^(q−1)=1. -/
theorem fermat (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {u : K} (hu : u≠0) :
    powK u (A.elems.length-1)=1 := by
  obtain ⟨nd,len,mem,_⟩ := others_data A
  have inj {x y : K} (h : x*u=y*u) := mul_cancel hd hu h
  have per : ((others A).map (fun x => x*u)).Perm (others A) :=
    perm_of_size (List.pairwise_map.mpr (nd.imp (fun ne e => ne (inj e))))
      (fun z hz => by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz; exact (mem _).mpr (hd _ _ ((mem x).mp hx) hu))
      (by simp)
  have e := prod_perm per
  rw [prod_map,len] at e
  apply mul_cancel hd (prod_nonzero hOne hd _ (fun a m => (mem a).mp m))
  simpa only [mul_comm (1:K),mul_one] using e

private theorem monic_powers (a : K) (n : Nat) :
    monicEval (List.replicate n (0:K)) a = powK a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,monicEval,powK,ih,zero_add]

private theorem detect_power (A : Alphabet K) (hOne : (1:K)≠0) (hd : Domain K)
    {r : Nat} (hr : 0<r) (hmax : r<A.elems.length-1) :
    ∃ u : K, u≠0 ∧ powK u r ≠ 1 := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨nd,len,mem,_⟩ := others_data A
  cases r with
  | zero => omega
  | succ r =>
    have b := root_bound hOne hd ((-1:K)::List.replicate r (0:K)) (others A) nd (fun x hx => by
      have he : powK x (r+1)=1 := Classical.byContradiction (fun hbad => h ⟨x,(mem x).mp hx,hbad⟩)
      change -1+x*monicEval _ x=0
      rw [monic_powers]
      change -1+powK x (r+1)=0
      rw [he,add_comm,add_neg])
    simp only [List.length_cons,List.length_replicate,len] at b
    omega


private theorem power_comp (a : K) (m n : Nat) : powK a (m*n)=powK (powK a m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,pow_add,ih,powK,mul_comm]

private theorem one_pow (n : Nat) : powK (1:K) n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powK,ih,mul_one]

theorem reduce_exponent (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) {u : K} (hu : u≠0) (k : Nat) :
    powK u k = powK u (k%(A.elems.length-1)) := by
  let e := A.elems.length-1
  calc
    powK u k = powK u (k%e + e*(k/e)) := congrArg _ (Nat.mod_add_div k e).symm
    _ = powK u (k%e) := by rw [pow_add,power_comp,fermat A hOne hd hu,one_pow,mul_one]

private theorem sum_mul (g : K→K) (c : K) (xs : List K) :
    fieldSum (fun x => g x*c) xs=fieldSum g xs*c := by
  induction xs with
  | nil => exact (zero_mul _).symm
  | cons a xs ih => simp only [fieldSum,ih,add_mul]

private theorem sum_plus (g f : K→K) (xs : List K) :
    fieldSum (fun x => g x+f x) xs=fieldSum g xs+fieldSum f xs := by
  induction xs with
  | nil => exact (add_zero _).symm
  | cons a xs ih =>
    simp only [fieldSum,ih]
    letI : Std.Associative (fun i j : K => i+j) := ⟨add_assoc⟩
    letI : Std.Commutative (fun i j : K => i+j) := ⟨add_comm⟩
    ac_rfl

private theorem sum_congr (xs : List K) (f g : K→K) (h : ∀ x∈xs,f x=g x) :
    fieldSum f xs=fieldSum g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [fieldSum,fieldSum,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem moment_zero (A : Alphabet K) : moment A 0=0 := by
  have P := map_perm A (fun x => x+1) (fun h => cancelAdd h)
  have eq := sum_perm (fun x => x) P
  rw [sum_map] at eq
  have plus := sum_plus (fun x : K => x) (fun _ => (1:K)) A.elems
  rw [plus] at eq
  change fieldSum (fun _ => (1:K)) A.elems=0
  apply cancelAdd (c:=fieldSum id A.elems)
  rw [add_comm,zero_add]
  exact eq

/-- The finite-field power-moment formula includes the zeroth exponent. -/
theorem moment_formula (A : Alphabet K) (hq : 1<A.elems.length) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (k : Nat) :
    moment A k = if 0<k ∧ A.elems.length-1 ∣ k then -1 else 0 := by
  classical
  by_cases k0 : k=0
  · subst k; simp [moment_zero]
  by_cases div : A.elems.length-1 ∣ k
  · rw [if_pos ⟨by omega,div⟩]
    obtain ⟨_,_,mem,perm⟩ := others_data A
    have ee := sum_perm (fun x => powK x k) perm
    have ez := sum_perm (fun _ : K => (1:K)) perm
    change moment A k = _ at ee
    have e0 : powK (0:K) k=0 := by
      cases k with
      | zero => contradiction
      | succ k => exact zero_mul _
    rw [ee,fieldSum,e0,zero_add]
    rw [sum_congr (others A) (fun x => powK x k) (fun _ => (1:K)) (fun x hx => by
      change powK x k=1
      rw [reduce_exponent A hOne hd ((mem x).mp hx),Nat.mod_eq_zero_of_dvd div];rfl)]
    have zz := moment_zero A
    change fieldSum (fun _ => (1:K)) A.elems = 0 at zz
    rw [ez,fieldSum] at zz
    apply cancelAdd (c:=(1:K))
    rw [add_comm _ (1:K),zz,add_comm,add_neg]
  · rw [if_neg (fun h => div h.2)]
    have pos : 0<k%(A.elems.length-1) :=
      Nat.pos_of_ne_zero (fun h => div (Nat.dvd_of_mod_eq_zero h))
    obtain ⟨u,hu,hpow⟩ := detect_power A hOne hd pos (Nat.mod_lt _ (by omega))
    have hne : powK u k≠1 := by rwa [reduce_exponent A hOne hd hu]
    have P := map_perm A (fun a => a*u) (fun h => mul_cancel hd hu h)
    have e := sum_perm (fun x => powK x k) P
    rw [sum_map,sum_congr _ _ (fun a => powK a k * powK u k) (fun a _ => pow_mul a u k),sum_mul] at e
    by_cases h : moment A k=0
    · exact h
    · exfalso; apply hne
      apply mul_cancel hd h
      rw [mul_comm (1:K),mul_one,mul_comm]
      exact e

end MZV.FieldMoments
