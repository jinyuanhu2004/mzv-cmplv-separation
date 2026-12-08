import ThakurWeakPeriods
import BinaryFrobenius
import CarlitzCanonicalGaugeDescent

namespace MZV.Thakur.BinaryDescent
open CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FiniteFieldAverage Thakur.Binary
open MZV.Carlitz.Binary

abbrev S := Series (Fin 2)
private local instance : Std.Associative (fun a b : S=>a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : S=>a*b) := ⟨mul_comm⟩

private theorem sq_add (f g : S) : (f+g)*(f+g)=f*f+g*g := by
  have ch (t : S) : t+t=0 := by apply Series.ext;funext n;exact (by decide : ∀x:Fin 2,x+x=0) _
  rw [add_mul,mul_add,mul_add,mul_comm g f,add_assoc,←add_assoc (f*g),ch,zero_add]

private def trunc (f : S) : Nat→S
  | 0=>0
  | n+1=>trunc f n+monomial n (f.coeff n)

private theorem trunc_cf (f : S) (n i : Nat) : (trunc f n).coeff i=if i<n then f.coeff i else 0 := by
  induction n with
  | zero=>simp [trunc];rfl
  | succ n ih=>
    change (trunc f n).coeff i+(if i=n then f.coeff n else 0)=_
    rw [ih]
    by_cases e:i=n
    · subst i;simp [zero_add]
    · by_cases l:i<n <;> simp [e,l,show (i<n+1)↔i<n by omega,add_zero]

private theorem trunc_eq {f : S} {n : Nat} (bd : Bounded f n) : trunc f (n+1)=f := by
  apply Series.ext;funext i;rw [trunc_cf]
  by_cases l:i<n+1
  · rw [if_pos l]
  · rw [if_neg l,bd i (by omega)]

private theorem sp_add (F G : S) : spread 2 (F+G)=spread 2 F+spread 2 G := by
  apply Series.ext;funext n
  change (if n%2=0 then F.coeff (n/2)+G.coeff (n/2) else 0)=_+_
  by_cases e:n%2=0 <;> simp [spread,e,add_zero]

private theorem sp_mono (i : Nat) (c : Fin 2) : spread 2 (monomial i c)=monomial (2*i) c := by
  apply Series.ext;funext n
  change (if n%2=0 then (if n/2=i then c else 0) else 0)=if n=2*i then c else 0
  by_cases e:n=2*i
  · subst n;simp
  · by_cases z:n%2=0
    · rw [if_pos z,if_neg (by omega),if_neg e]
    · rw [if_neg z,if_neg e]

private theorem trunc_square (F : S) (n : Nat) : trunc F n*trunc F n=spread 2 (trunc F n) := by
  induction n with
  | zero=>
    rw [trunc,mul_zero];apply Series.ext;funext n
    change 0=(if n%2=0 then 0 else 0);split <;> rfl
  | succ n ih=>
    rw [trunc,sq_add,sp_add,ih,sp_mono,Analytic.mono_mul,
      show n+n=2*n by omega,(by decide : ∀c:Fin 2,c*c=c)]

theorem square_spread (F : S) : F*F=spread 2 F := by
  apply Series.ext;funext n
  have same (i : Nat) (li : i≤n) : (trunc F (n+1)).coeff i=F.coeff i := by rw [trunc_cf,if_pos (by omega)]
  have e:=congrArg (fun X:S=>X.coeff n) (trunc_square F (n+1))
  change (trunc F (n+1)*trunc F (n+1)).coeff n=(if n%2=0 then (trunc F (n+1)).coeff (n/2) else 0) at e
  rw [same (n/2) (by omega)] at e
  exact ((Analytic.Weak.agrees_ring n).mul same same n (Nat.le_refl _)).symm.trans e

private theorem dc_add (a b : S) : decimate 2 (a+b)=decimate 2 a+decimate 2 b := rfl

private theorem dc_mono (c : Fin 2) (F : S) (i : Nat) :
    decimate 2 (monomial i c*spread 2 F)=decimate 2 (monomial i c)*F := by
  have hm : decimate 2 (monomial i c)=if i%2=0 then monomial (i/2) c else 0 := by
    apply Series.ext;funext n
    change (if 2*n=i then c else 0)=_
    by_cases e:i%2=0
    · rw [if_pos e];change _=if n=i/2 then c else 0
      by_cases m:n=i/2
      · rw [if_pos (by omega),if_pos m]
      · rw [if_neg (by omega),if_neg m]
    · rw [if_neg e,if_neg (by omega)];rfl
  rw [hm];apply Series.ext;funext n
  change (monomial i c*spread 2 F).coeff (2*n)=_
  rw [monomial_mul_coeff]
  by_cases e:i%2=0
  · rw [if_pos e,monomial_mul_coeff]
    by_cases l:i≤2*n
    · rw [if_pos l,if_pos (by omega : i/2≤n)]
      change c*(if (2*n-i)%2=0 then F.coeff ((2*n-i)/2) else 0)=_
      rw [if_pos (by omega),show (2*n-i)/2=n-i/2 by omega]
    · rw [if_neg l,if_neg (by omega)]
  · rw [if_neg e,zero_mul]
    by_cases l:i≤2*n
    · rw [if_pos l];change c*(if (2*n-i)%2=0 then _ else 0)=0
      rw [if_neg (by omega),mul_zero]
    · rw [if_neg l];rfl

private theorem dc_product (d : S) {n : Nat} (bd : Bounded d n) (F : S) :
    decimate 2 (d*spread 2 F)=decimate 2 d*F := by
  have cut (k : Nat) : decimate 2 (trunc d k*spread 2 F)=decimate 2 (trunc d k)*F := by
    induction k with
    | zero=>rw [trunc,zero_mul,show decimate 2 (0:S)=0 from rfl,zero_mul]
    | succ k ih=>rw [trunc,add_mul,dc_add,dc_add,add_mul,ih,dc_mono]
  simpa only [trunc_eq bd] using cut (n+1)

/-- Frobenius descent for actual rational period ratios. Extracting the
even coefficients of the denominator preserves its unit constant. -/
theorem rational_square {F G : S} : Geometric.RationalMultiple (F*F) (G*G) ↔
    Geometric.RationalMultiple F G := by
  constructor
  · rintro ⟨D,P,d,p,bd,bp,unit,eq⟩
    refine ⟨decimate 2 D,decimate 2 P,d,p,(fun i hi=>bd (2*i) (by omega)),
      (fun i hi=>bp (2*i) (by omega)),unit,?_⟩
    rw [square_spread,square_spread] at eq
    simpa only [dc_product D bd,dc_product P bp] using congrArg (decimate 2) eq
  · rintro ⟨D,P,d,p,bd,bp,unit,eq⟩
    refine ⟨D*D,P*P,d+d,p+p,bounded_mul bd bd,bounded_mul bp bp,?_,?_⟩
    · rw [mul_constant,unit,mul_one]
    · calc _=(D*F)*(D*F) := by ac_rfl
           _=(P*G)*(P*G) := by rw [eq]
           _=_ := by ac_rfl

private theorem word_cutoff (A : Alphabet (Fin 2)) (w : List Nat) (D : Nat) :
    cutoff (powerSum A) D (w.map (2*·))=cutoff (powerSum A) D w*cutoff (powerSum A) D w := by
  induction w generalizing D with
  | nil=>exact (mul_one _).symm
  | cons a w ih=>
    induction D with
    | zero=>exact (mul_zero _).symm
    | succ D hd=>
      rw [List.map_cons] at hd
      rw [List.map_cons,cutoff_succ_cons,cutoff_succ_cons,hd,sq_add,powerSum_double,ih]
      congr 1;ac_rfl

theorem word_square (A : Alphabet (Fin 2)) (w : List Nat) (pos : WordCuts.Positive w) :
    zeta A (w.map (2*·))=zeta A w*zeta A w := by
  cases w with
  | nil=>exact (mul_one _).symm
  | cons a t=>
    apply Series.ext;funext n
    have v:=congrArg (fun X:S=>X.coeff n) (word_cutoff A (a::t) (n+1))
    change (cutoff (powerSum A) (n+1) ((a::t).map (2*·))).coeff n=_ at v
    change (cutoff (powerSum A) (n+1) ((a::t).map (2*·))).coeff n=_
    apply v.trans
    have st : Analytic.Weak.agrees n (cutoff (powerSum A) (n+1) (a::t)) (zeta A (a::t)) :=
      fun i hi=>zeta_coefficient_stable A t (pos a (by simp)) (by omega)
    exact (Analytic.Weak.agrees_ring n).mul st st n (by omega)

private theorem sum_double (w : List Nat) : (w.map (2*·)).sum=2*w.sum := by
  induction w with
  | nil=>rfl
  | cons a w ih=>simp [ih,Nat.mul_add]

theorem eulerian_square (A : Alphabet (Fin 2)) (size : A.elems.length=2)
    (w : List Nat) (pos : WordCuts.Positive w) : Weak.Eulerian A (w.map (2*·)) ↔ Weak.Eulerian A w := by
  unfold Weak.Eulerian
  rw [size];simp only [Nat.reduceSub,Nat.one_dvd,Nat.div_one,true_and]
  rw [word_square A w pos,sum_double,show 2*w.sum=w.sum+w.sum by omega,Analytic.pow_sum (a:=w.sum) (b:=w.sum)]
  exact rational_square

private theorem sum_sq (g : Nat→S) (N : Nat) :
    degreeSum (fun n=>g n*g n) N=degreeSum g N*degreeSum g N := by
  induction N with
  | zero=>exact (mul_zero _).symm
  | succ N ih=>rw [degreeSum,ih,degreeSum,sq_add]

theorem inclusive_square (A : Alphabet (Fin 2)) (P : List Nat) (N : Nat) :
    Weak.inclusive A N (P.map (2*·))=Weak.inclusive A N P*Weak.inclusive A N P := by
  have desc (w : List Nat) (D : Nat) : Weak.descending A D (w.map (2*·))=
      Weak.descending A D w*Weak.descending A D w := by
    induction w generalizing D with
    | nil=>exact (mul_one _).symm
    | cons a t ih=>
      simp only [List.map_cons,Weak.descending,powerSum_double,ih]
      rw [←sum_sq]
      congr 1;funext n;ac_rfl
  simpa only [Weak.inclusive,List.map_reverse] using desc P.reverse N

theorem binary_line (w : Nat) (F : S) : Jets.PeriodLine 2 (2*w) (F*F) ↔ Jets.PeriodLine 2 w F := by
  unfold Jets.PeriodLine
  simp only [Nat.reduceSub,Nat.one_dvd,Nat.div_one,true_and]
  rw [show 2*w=w+w by omega,Analytic.pow_sum,rational_square]
  have h : F*F=0 ↔ F=0 := by
    constructor
    · intro z
      by_cases e:F=0
      · exact e
      · exact False.elim (FieldFrobenius.series_domain (by decide : Joint.DomainLaw (Fin 2)) F F e e z)
    · intro z;rw [z,mul_zero]
  rw [h]

private theorem period_sequence {A B : Nat→S} {w : Nat} (seq : ∀n,B n=A n*A n)
    {X : S} (conv : Analytic.Weak.Limit A X) :
    (∃y,Analytic.Weak.Limit B y ∧ Jets.PeriodLine 2 (2*w) y) ↔
      (∃x,Analytic.Weak.Limit A x ∧ Jets.PeriodLine 2 w x) := by
  have sq : Analytic.Weak.Limit B (X*X) := by
    intro j;obtain ⟨L,l⟩:=conv j;refine ⟨L,?_⟩
    intro n hn;rw [seq]
    exact (Analytic.Weak.agrees_ring j).mul (l n hn) (l n hn)
  have unq {g : Nat→S} {s t : S} (h : Analytic.Weak.Limit g s) (b : Analytic.Weak.Limit g t) : s=t := by
    apply Series.ext;funext j;obtain ⟨N,n⟩:=h j;obtain ⟨M,m⟩:=b j
    exact (n (max N M) (Nat.le_max_left ..) j (Nat.le_refl _)).symm.trans
      (m _ (Nat.le_max_right ..) _ (Nat.le_refl _))
  constructor
  · rintro ⟨y,lim,line⟩;rw [unq lim sq] at line
    exact ⟨X,conv,(binary_line w X).mp line⟩
  · rintro ⟨x,lim,line⟩;rw [unq lim conv] at line
    exact ⟨X*X,sq,(binary_line w X).mpr line⟩

theorem weak_period_square (A : Alphabet (Fin 2)) (size : A.elems.length=2)
    (P : List Nat) (pos : WordCuts.Positive P) :
    (∃x,Analytic.Weak.Limit (fun n=>Weak.inclusive A n (P.map (2*·))) x ∧
      Jets.PeriodLine A.elems.length (P.map (2*·)).sum x) ↔
    (∃x,Analytic.Weak.Limit (fun n=>Weak.inclusive A n P) x ∧ Jets.PeriodLine A.elems.length P.sum x) := by
  rw [size,sum_double]
  exact period_sequence (inclusive_square A P) (Weak.inclusive_limit A P pos)

theorem mixed_period_square (A : Alphabet (Fin 2)) (size : A.elems.length=2)
    (P E : List Nat) (a : Nat) (pos : WordCuts.Positive P) (tail : WordCuts.Positive (a::E)) :
    Weak.MixedPeriod A (P.map (2*·)) (2*a) (E.map (2*·)) ↔ Weak.MixedPeriod A P a E := by
  unfold Weak.MixedPeriod
  rw [size,sum_double,sum_double,show 2*P.sum+2*a+2*E.sum=2*(P.sum+a+E.sum) by omega]
  apply period_sequence (X:=Analytic.Weak.sign P.length*Weak.mixedValue A P (a::E)) _ (Weak.mixed_limit A P E pos tail)
  intro n
  simp only [inclusive_square,powerSum_double,word_cutoff]
  rw [←sum_sq]
  congr 1;funext n;ac_rfl

theorem prefix_periods_descend (A : Alphabet (Fin 2)) (size : A.elems.length=2)
    (P : List Nat) (pos : WordCuts.Positive P) (both : Weak.PrefixPeriods A (P.map (2*·))) :
    Weak.PrefixPeriods A P := by
  intro U V split un
  have ue : U.map (2*·)≠[] := by simpa using un
  have up : WordCuts.Positive U := fun a m=>pos a (split ▸ List.mem_append_left _ m)
  apply (weak_period_square A size U up).mp
  exact both _ _ (by rw [split,List.map_append]) ue

end MZV.Thakur.BinaryDescent
