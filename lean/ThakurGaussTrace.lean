import ThakurGauss

/-! A finite-field trace bound for translation-invariant polynomials.
A nonzero z^s coefficient forces a positive q-even packet above s in
the shifted trace. The argument is purely polynomial. -/
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz Packets PacketCoefficients FieldMoments
  FiniteFieldAverage CarlitzSubspace Joint GeneralGrowth

variable {K : Type u} [CutoffRing K]
private local instance {R : Type v} [CutoffRing R] : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
private local instance {R : Type v} [CutoffRing R] : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩

def translate (a : K) : Series K := X 1-constants.cast a

theorem shift_power_coeff (a : K) (m n : Nat) :
    (powK (translate a) m).coeff n=
      if n≤m then negBinom (n+1) (m-n)*powK a (m-n) else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => change 1=(if 0≤0 then _ else _);rw [if_pos (by omega),Nat.sub_self,binom_zero,powK,mul_one]
    | succ n => rw [if_neg (by omega)];rfl
  | succ m ih =>
    rw [powK,translate,sub_mul]
    change (X 1*powK (translate a) m).coeff n-(monomial 0 a*powK (translate a) m).coeff n=_
    rw [monomial_mul_coeff,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
    cases n with
    | zero =>
      simp only [if_neg (by decide : ¬1≤0),if_pos (Nat.zero_le _),Nat.sub_zero,ih]
      have sign : negBinom (K:=K) 1 (m+1)= -negBinom 1 m := by
        rw [negBinom,show negBinom (K:=K) 0 (m+1)=0 from (by rw [negBinom,if_neg (by omega)]),
          sub_eq_add_neg,zero_add]
      rw [sign,powK,neg_mul,sub_eq_add_neg,zero_add];congr 1;ac_rfl
    | succ n =>
      rw [if_pos (by omega : 1≤n+1),Nat.add_sub_cancel,one_mul,ih,ih]
      by_cases order : n<m
      · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),
            Nat.succ_sub_succ,show m-n=(m-(n+1))+1 by omega]
        let k := m-(n+1)
        have rec : negBinom (K:=K) (n+1+1) (k+1)=negBinom (n+1) (k+1)-negBinom (n+1+1) k := by rw [negBinom]
        change negBinom (n+1) (k+1)*powK a (k+1)-a*(negBinom (n+1+1) k*powK a k)=negBinom (n+1+1) (k+1)*powK a (k+1)
        rw [rec,powK,sub_mul];congr 1;ac_rfl
      · by_cases e : n=m
        · subst n;rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),Nat.sub_self,Nat.sub_self,
            binom_zero,binom_zero,mul_zero,sub_eq_add_neg,neg_zero,add_zero]
        · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),mul_zero,sub_eq_add_neg,neg_zero,zero_add]

private theorem trace_coeff {α : Type v} (L : List α) (g : α → Series K) (n : Nat) :
    (trace L g).coeff n=trace L (fun a => (g a).coeff n) := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg ((g a).coeff n+·) ih

private theorem trace_zero {α : Type v} (L : List α) : trace L (fun _ => (0:K))=0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => change 0+trace xs (fun _ => (0:K))=0;rw [ih,add_zero]

theorem avg_power (A : Alphabet K) (n t : Nat) :
    (trace A.elems (fun a => powK (translate a) t)).coeff n=
    if n≤t then negBinom (n+1) (t-n)*moment A (t-n) else 0 := by
  rw [trace_coeff]
  by_cases le : n≤t
  · rw [if_pos le]
    rw [trace_congr _ _ (fun a => negBinom (K:=K) (n+1) (t-n)*powK a (t-n))
      (fun a _ => (shift_power_coeff a t n).trans (if_pos le)),trace_mul]
    congr 1
    let k := t-n
    have z (ls : List K) : trace ls (fun a => powK a k)=fieldSum (fun a => powK a k) ls := by
      induction ls with
      | nil => rfl
      | cons a ls ih => exact congrArg (powK a k+·) ih
    exact z _
  · rw [if_neg le]
    rw [trace_congr _ _ (fun _ => (0:K)) (fun a _ => (shift_power_coeff a t n).trans (if_neg le))]
    exact trace_zero _

theorem avg_top (A : Alphabet K) {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length) :
    ∃ v : K,v≠0 ∧ trace A.elems (fun a => powK (translate a) (A.elems.length-1))=monomial 0 v := by
  let e := A.elems.length-1
  let v := negBinom (K:=K) 1 e*moment A e
  refine ⟨v,hd _ _ ((negative_lucas hp ch one hd (a:=1) (by omega) e).mpr (fun i => by
    simp [digit];exact Nat.mod_lt _ (by omega))) ?_,?_⟩
  · rw [moment_formula A hq one hd,if_pos ⟨by dsimp [e];omega,Nat.dvd_refl _⟩]
    intro hz
    have h := congrArg Neg.neg hz
    rw [negneg,neg_zero] at h;exact one h
  · apply Series.ext;funext n
    rw [avg_power]
    cases n with
    | zero => rw [if_pos (Nat.zero_le _),Nat.sub_zero];rfl
    | succ n =>
      change (if n+1≤e then negBinom _ _*moment A _ else 0)=0
      split <;> rename_i h
      · rw [moment_formula A hq one hd,if_neg (by
          intro b;have ge := Nat.le_of_dvd b.1 b.2
          change e≤e-(n+1) at ge;omega),mul_zero]
      · rfl

def poly (g : Nat → K) (bound : Nat) (S : Series K) :=
  degreeSum (fun i => constants.cast (g i)*powK S i) bound

theorem shifted_sum (g : Nat→K) (M e : Nat) (x : Series K) :
    powK x e*poly g M x=degreeSum (fun i => constants.cast (g i)*powK x (i+e)) M := by
  induction M with
  | zero => exact mul_zero _
  | succ M ih =>
    change _*(_+_)=_+_
    unfold poly at ih
    rw [mul_add,ih];congr 1
    dsimp only;rw [pow_add];ac_rfl

private theorem lift_coeff (c : K) (s : Series K) (n : Nat) : (constants.cast c*s).coeff n=c*s.coeff n := by
  rw [show constants.cast c=monomial 0 c from rfl,monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]

theorem trace_poly (A : Alphabet K) (g : Nat → K) (M e n : Nat) :
    (trace A.elems (fun a => degreeSum (fun i => constants.cast (g i)*powK (translate a) (i+e)) M)).coeff n=
    degreeSum (fun i => g i*(if n≤i+e then negBinom (n+1) (i+e-n)*moment A (i+e-n) else 0)) M := by
  induction M with
  | zero =>
    change (trace A.elems (fun _ => (0:Series K))).coeff n=0
    rw [trace_coeff];exact trace_zero _
  | succ M ih =>
    rw [show (fun a : K => degreeSum (fun i => constants.cast (g i)*powK (translate a) (i+e)) (M+1))=
      (fun a => degreeSum (fun i => constants.cast (g i)*powK (translate a) (i+e)) M+
        constants.cast (g M)*powK (translate a) (M+e)) from rfl, trace_add,trace_mul]
    change _+_= _+_
    rw [ih,lift_coeff,avg_power]

/-- Packet extraction from one finite-field translation symmetry. -/
theorem translation_packet (A : Alphabet K) {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (hd : DomainLaw K) (hq : 1<A.elems.length)
    (g : Nat → K) (M n : Nat)
    (invariant : ∀a∈A.elems,poly g M (translate a)=poly g M (X 1))
    (survive : (poly g M (X 1)).coeff n≠0) :
    ∃ k,0<k ∧ A.elems.length-1∣k ∧ (∀i,digit p n i+digit p k i<p) ∧
      n+k<M+(A.elems.length-1) := by
  let e := A.elems.length-1
  obtain ⟨v,nv,eq⟩ := avg_top A hp ch one hd hq
  have lead : trace A.elems (fun a => powK (translate a) e*poly g M (translate a))=
      monomial 0 v * poly g M (X 1) := by
    calc _ = trace A.elems (fun a => poly g M (X 1)*powK (translate a) e) :=
          trace_congr _ _ _ (fun a ha => by rw [invariant a ha,mul_comm])
      _ = _ := by rw [trace_mul,eq,mul_comm]
  have cf := congrArg (fun t : Series K => t.coeff n) lead
  change (trace A.elems (fun a => powK (translate a) e*poly g M (translate a))).coeff n=(monomial 0 v*poly g M (X 1)).coeff n at cf
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero,
    trace_congr _ _ _ (fun a _ => shifted_sum g M e (translate a)),trace_poly] at cf
  have ex : ∃i,i<M ∧ g i*(if n≤i+e then negBinom (K:=K) (n+1) (i+e-n)*moment A (i+e-n) else 0)≠0 := by
    apply Classical.byContradiction
    intro no
    have all (i : Nat) (im : i<M) : g i*(if n≤i+e then negBinom (K:=K) (n+1) (i+e-n)*moment A (i+e-n) else 0)=0 :=
      Classical.byContradiction (fun ne => no ⟨i,im,ne⟩)
    have vanish {g' : Nat → K} (n : Nat) (h : ∀i,i<n → g' i=0) : degreeSum g' n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [degreeSum,ih (fun i hi => h i (by omega)),h n (by omega),add_zero]
    exact hd _ _ nv survive (cf.symm.trans (vanish M all))
  obtain ⟨i,im,nz⟩ := ex
  by_cases good : n≤i+e
  · rw [if_pos good] at nz
    have bin : negBinom (K:=K) (n+1) (i+e-n)≠0 := by intro h;rw [h,zero_mul,mul_zero] at nz;contradiction
    have mom : 0<i+e-n ∧ A.elems.length-1∣i+e-n := by
      apply Classical.byContradiction;intro nn
      rw [moment_formula A hq one hd,if_neg nn,mul_zero,mul_zero] at nz;contradiction
    exact ⟨_,mom.1,mom.2,by simpa using (negative_lucas hp ch one hd (by omega) _).mp bin,by dsimp [e] at *;omega⟩
  · rw [if_neg good,mul_zero] at nz;contradiction

end MZV.ThakurGauss
