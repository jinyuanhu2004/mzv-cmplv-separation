import ThakurBinaryChartFactors
import ThakurGaussWords

namespace MZV.ThakurVisibility.BinaryChart
open Thakur CutoffRing FieldMoments FiniteFieldAverage CarlitzSubspace
open CarlitzInterpolation PacketCoefficients ThakurGauss
open Carlitz (monomial)
variable {T : Type u} [CutoffRing T]
private local instance {T : Type u} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type u} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type u} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type u} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

private theorem geom_split (x : T) (a b : Nat) :
    geometric x (a+b+1)=geometric x a+powK x (a+1)*geometric x b := by
  induction a with
  | zero=>simp [geometric,powK,mul_one]
  | succ a ih=>
    change geometric x (a+1+b+1)=1+x*geometric x a+powK x ((a+1)+1)*geometric x b
    rw [show a+1+b+1=(a+b+1)+1 by omega,geometric,ih,mul_add,powK,mul_assoc,add_assoc]
    simp only [powK,mul_assoc]

/-- Binary factors of a finite geometric reciprocal. The shifted version
lets later rows be separated from a fixed initial run. -/
def factors (x : T) (l : Nat) : Nat→T
  | 0=>1
  | n+1=>(1+powK x (2^l))*factors x (l+1) n

private theorem factors_snoc (x : T) (l n : Nat) :
    factors x l (n+1)=(1+powK x (2^(l+n)))*factors x l n := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>change _*factors x (l+1) (n+1)=_*(_*factors x (l+1) n)
               rw [ih,show l+1+n=l+(n+1) by omega];ac_rfl

theorem geometric_factors (x : T) (n : Nat) : geometric x (2^n-1)=factors x 0 n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have pos:=Nat.pow_pos (by decide : 0<2) (n:=n)
    rw [factors_snoc,Nat.zero_add,show 2^(n+1)-1=(2^n-1)+(2^n-1)+1 by rw [Nat.pow_succ];omega,
      geom_split,show 2^n-1+1=2^n by omega,ih,add_mul,one_mul]

def monomialSum (c : Nat→T) (l : Nat) : Nat→Series T
  | 0=>0
  | H+1=>monomialSum c l H+monomial (2^(H+l)) (powK (c H) (2^l))

private theorem mono_power (i : Nat) (c : T) (k : Nat) :
    powK (monomial i c) k=monomial (i*k) (powK c k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [powK,ih,Carlitz.Analytic.mono_mul,Nat.mul_succ,Nat.add_comm (i*k),powK]

theorem linear_power (fr : Frobenius (Series T) 2) (c : Nat→T) (H l : Nat) :
    powK (linear 2 (fun i=>constants.cast (c i)) (X 1) H) (2^l)=monomialSum c l H := by
  have split (u v : Series T) (m : Nat) : powK (u+v) (2^m)=powK u (2^m)+powK v (2^m) := by
    induction m with
    | zero=>simp [powK,mul_one]
    | succ m ih=>rw [Nat.pow_succ,←pow_iters,ih,fr.2,pow_iters,pow_iters]
  induction H with
  | zero=>
    change powK (0:Series T) (2^l)=0
    obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (Nat.pow_pos (by decide):0<2^l)
    rw [e,Nat.add_comm 1 n,powK,zero_mul]
  | succ H ih=>
    change powK (linear 2 _ _ H+constants.cast (c H)*iterate 2 (X 1) H) (2^l)=_
    rw [split,ih,iterate_power,Xpow,Nat.one_mul]
    have mono : constants.cast (c H)*X (2^H)=monomial (2^H) (c H) := by
      change monomial 0 _*monomial (2^H) 1=_;rw [Carlitz.Analytic.mono_mul,Nat.zero_add,mul_one]
    rw [mono,mono_power,←Nat.pow_add];rfl

def options (H l : Nat) : List Row := none::(List.range H).map (fun i=>some (i+l))

def plans (H l : Nat) : Nat→List (List Row)
  | 0=>[[]]
  | n+1=>(options H l).flatMap (fun s=>(plans H (l+1) n).map (s::·))

def amplitude (c : Nat→T) : Nat→List Row→T
  | _,[]=>1
  | l,none::w=>amplitude c (l+1) w
  | l,some t::w=>powK (c (t-l)) (2^l)*amplitude c (l+1) w

theorem trace_append {α : Type v} (U V : List α) (f : α→T) :
    trace (U++V) f=trace U f+trace V f := by
  induction U with
  | nil=>exact (zero_add _).symm
  | cons i U ih=>change f i+trace (U++V) f=_;rw [ih];exact (add_assoc ..).symm

private theorem trace_flat {α : Type v} {β : Type w} (W : List α) (G : α→List β) (f : β→T) :
    trace (W.flatMap G) f=trace W (fun v=>trace (G v) f) := by
  induction W with
  | nil=>rfl
  | cons i W ih=>rw [List.flatMap_cons,trace_append,ih];rfl

theorem trace_coefficient {α : Type v} (W : List α) (f : α→Series T) (i : Nat) :
    (trace W f).coeff i=trace W (fun a=>(f a).coeff i) := by
  induction W with
  | nil=>rfl
  | cons a W ih=>change (f a).coeff i+(trace W f).coeff i=_;rw [ih];rfl

private theorem row_trace (c : Nat→T) (l H : Nat) :
    trace (options H l) (fun opt=>match opt with
      | none=>(1:Series T) | some t=>monomial (2^t) (powK (c (t-l)) (2^l)))=
      1+monomialSum c l H := by
  change 1+trace ((List.range H).map _) _=_
  rw [trace_map];congr 1
  induction H with
  | zero=>rfl
  | succ H ih=>rw [List.range_succ,trace_append,ih];simp [trace,monomialSum,add_zero]

theorem factors_plans (fr : Frobenius (Series T) 2) (c : Nat→T) (H l n : Nat) :
    factors (linear 2 (fun i=>constants.cast (c i)) (X 1) H) l n=
      trace (plans H l n) (fun w=>monomial (mass w) (amplitude c l w)) := by
  induction n generalizing l with
  | zero=>change (1:Series T)=monomial 0 1+0;rw [add_zero];rfl
  | succ n ih=>
    rw [factors,linear_power fr,←row_trace,ih,plans,trace_flat,mul_comm (trace _ _) (trace _ _),←trace_mul]
    apply trace_congr;intro r _
    rw [trace_map,mul_comm,←trace_mul];apply trace_congr;intro w _
    cases r with
    | none=>change 1*monomial (mass w) (amplitude c (l+1) w)=_;rw [one_mul];rfl
    | some t=>change monomial (2^t) _*monomial (mass w) _=_;rw [Carlitz.Analytic.mono_mul];rfl

/-- Exact binary expansion of every actual interpolation coefficient as a
finite sum over Frobenius rows. Both cutoffs may be chosen arbitrarily large. -/
theorem interpolator_plans (fr : Frobenius (Series T) 2) (N : Nodes T 2) (y : T)
    (H L k : Nat) (kH : k<H) (kL : k<2^L) :
    interpolator N y k=trace (plans H 0 L) (fun w=>if mass w=k then amplitude (g N y) 0 w else 0) := by
  rw [interpolator_words (by decide) N y H (2^L-1) k (by omega) kH,←geometric_words,
    geometric_factors,factors_plans fr,trace_coefficient]
  apply trace_congr;intro w _
  change (if k=mass w then _ else 0)=(if mass w=k then _ else 0)
  by_cases e:k=mass w <;> simp [e,Eq.comm]

theorem plan_legal {H l n : Nat} {w : List Row} (h : w∈plans H l n) : w.length=n ∧ admissible l w := by
  induction n generalizing w l with
  | zero=>simp [plans] at h;subst w;exact ⟨rfl,trivial⟩
  | succ n ih=>
    rw [plans,List.mem_flatMap] at h
    obtain ⟨s,hs,hw⟩:=h;rw [List.mem_map] at hw
    obtain ⟨v,hv,rfl⟩:=hw
    obtain ⟨sz,legal⟩:=ih hv
    refine ⟨by simp [sz],?_⟩
    rcases List.mem_cons.mp hs with e|inMap
    · subst s;exact legal
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp inMap;exact ⟨by omega,legal⟩

theorem represents_all {n l H : Nat} {w : List Row} (len : w.length=n) (legal : admissible l w)
    (small : mass w<H) : w∈plans H l n := by
  induction w generalizing n l with
  | nil=>simp at len;subst n;simp [plans]
  | cons s w ih=>
    subst n
    change s::w∈plans H l (w.length+1)
    rw [plans,List.mem_flatMap]
    refine ⟨s,?_,List.mem_map.mpr ⟨w,ih rfl ?_ ?_,rfl⟩⟩
    · cases s with
      | none=>simp [options]
      | some t=>
        have tl:=legal.1
        have bound : t<H := by
          change 2^t+mass w<H at small;have :=Nat.lt_pow_self (n:=t) (by decide : 1<2);omega
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t-l,List.mem_range.mpr (by omega),by congr 1;omega⟩)
    · cases s with | none=>exact legal | some t=>exact legal.2
    · cases s with | none=>exact small | some t=>change 2^t+mass w<H at small;exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) small

private theorem seed (n l k : Nat) (small : k<2^n) :
    ∃w, w.length=n ∧ admissible l w ∧ mass w=2^l*k := by
  induction n generalizing l k with
  | zero=>
    have z:k=0:=by simpa using small
    exact ⟨[],rfl,trivial,by simp [mass,z]⟩
  | succ n ih=>
    have sm : k/2<2^n := by rw [Nat.pow_succ] at small;omega
    obtain ⟨w,len,leg,m⟩:=ih (l+1) (k/2) sm
    have digit:=Nat.mod_add_div k 2
    have ord:=congrArg (2^l*·) digit
    dsimp only at ord;rw [Nat.mul_add] at ord;rw [Nat.pow_succ,Nat.mul_assoc] at m
    by_cases ze:k%2=0
    · refine ⟨none::w,by simp [len],leg,?_⟩
      rw [ze,Nat.mul_zero,Nat.zero_add] at ord;exact m.trans ord
    · have oe : k%2=1:=by omega
      refine ⟨some l::w,by simp [len],⟨Nat.le_refl _,leg⟩,?_⟩
      rw [oe,Nat.mul_one] at ord;change 2^l+mass w=_;rw [m];exact ord

theorem minimum (d k n : Nat) (large : k<2^n) :
    ∃w, w.length=n ∧ mass w=k ∧ Minimal d 0 w := by
  obtain ⟨v,sz,leg,ma⟩:=seed n 0 k large
  simp only [Nat.pow_zero,Nat.one_mul] at ma
  let P:=fun t=>∃w,w.length=n ∧ admissible 0 w ∧ mass w=k ∧ expense d 0 w=t
  have first (t : Nat) (h : P t) : ∃v,P v ∧ ∀u,P u→v≤u := by
    induction t using Nat.strongRecOn with
    | ind t ih=>
      by_cases b:∃s,s<t ∧ P s
      · obtain ⟨s,st,sp⟩:=b;exact ih s st sp
      · refine ⟨t,h,?_⟩;intro u pu
        by_cases eq:u<t
        · exact False.elim (b ⟨_,eq,pu⟩)
        · omega
  obtain ⟨t,⟨w,sw,lw,mw,ew⟩,low⟩:=first (expense d 0 v) ⟨v,sz,leg,ma,rfl⟩
  refine ⟨w,sw,mw,lw,?_⟩
  intro v sv lv mv
  rw [ew];exact low _ ⟨v,sv.trans sw,lv,mv.trans mw,rfl⟩

end MZV.ThakurVisibility.BinaryChart
