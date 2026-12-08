import ThakurBinaryMixedSingleton
import ThakurBinaryIsolation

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

/-- The monomial x^z in the Laurent coefficient field, allowing signed orders. -/
noncomputable def signedPower (z : Int) : R :=
  if 0≤z then xp z.toNat else powK θ (-z).toNat

theorem signed_nat (n : Nat) : signedPower one dom n=xp n:=by simp [signedPower]
theorem signed_neg (n : Nat) : signedPower one dom (-(n:Int))=powK θ n:=by
  cases n with
  | zero=>exact (incl one dom).one
  | succ n=>rw [signedPower,if_neg (by omega)];simp

theorem signed_diff (m n : Nat) :
    signedPower one dom ((m:Int)-n)=powK θ n*xp m := by
  by_cases le:n≤m
  · obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le le;subst m
    rw [show ((n+j:Nat):Int)-(n:Int)=(j:Int) by omega,signed_nat,BinaryFactors.x_add,←mul_assoc,
      show powK θ n*xp n=1 from theta_exponents one dom _,one_mul]
  · obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le (show m≤n by omega);subst n
    rw [show (m:Int)-((m+j:Nat):Int)= -(j:Int) by omega,signed_neg,FieldMoments.pow_add]
    calc _=(powK θ m*xp m)*powK θ j := by rw [show powK θ m*xp m=1 from theta_exponents one dom _,one_mul]
         _=_ := by ac_rfl

theorem signed_add (i j : Int) :
    signedPower one dom (i+j)=signedPower one dom i*signedPower one dom j := by
  let a:=i.toNat;let b:=(-i).toNat;let c:=j.toNat;let d:=(-j).toNat
  have ei:i=(a:Int)-b:=by dsimp[a,b];omega
  have J:j=(c:Int)-d:=by dsimp[c,d];omega
  have S:i+j=((a+c:Nat):Int)-(b+d:Nat):=by omega
  rw [S,ei,J,signed_diff,signed_diff,signed_diff,FieldMoments.pow_add,BinaryFactors.x_add]
  ac_rfl

theorem signed_order (i : Int) : FractionOrder dom (signedPower one dom i) i := by
  by_cases p:0≤i
  · rw [show i=(i.toNat:Int) by omega,signed_nat];exact xp_order one dom _
  · rw [show i= -((-i).toNat:Int) by omega,signed_neg];exact theta_power_order one dom _

def removeInitial (f : Series K) (n : Nat) : Series K := ⟨fun j=>f.coeff (n+j)⟩

theorem restore_initial (f : Series K) (n : Nat) (ord : HasXOrder f n) :
    f=Carlitz.Analytic.X n*removeInitial f n := by
  apply Series.ext;funext i
  change f.coeff i=(monomial n 1*removeInitial f n).coeff i;rw [monomial_mul_coeff]
  by_cases p:n≤i
  · rw [if_pos p,one_mul];change f.coeff i=f.coeff (n+(i-n));congr 1;omega
  · rw [if_neg p];exact ord.1 _ (by omega)

noncomputable def normalizedSum (A : Alphabet K) (s n : Nat) : Series K :=
  removeInitial (powerSum A n s) (degreeOrder A one dom s n)

theorem weighted_degree (A : Alphabet K) {s : Nat} (sp : 0<s) (n k : Nat) :
    powK θ k*degree one dom A s n=
    signedPower one dom ((degreeOrder A one dom s n:Int)-k)*(incl one dom).cast (normalizedSum one dom A s n) := by
  rw [signed_diff,mul_assoc];unfold degree normalizedSum BinaryFactors.xpower
  rw [←(incl one dom).mul];congr 2;exact restore_initial _ _ (degreeOrder_spec A one dom sp n)

theorem embedded_lower (f : Series K) (n : Nat) :
    Lower one dom ((incl one dom).cast f) (n:Int) ↔ ∀j,j<n→f.coeff j=0 := by
  constructor
  · intro cut;by_cases z:f=0
    · intro j _;rw [z];rfl
    obtain ⟨v,ord⟩:=exists_hasXOrder z
    have le:=exact_le_lower one dom (embed_order one dom ord) cut
    exact fun j hj=>ord.1 j (by omega)
  · intro low;by_cases z:f=0
    · rw [z,(incl one dom).zero];exact Or.inl rfl
    obtain ⟨v,ord⟩:=exists_hasXOrder z;apply Or.inr
    exact ⟨v,embed_order one dom ord,by by_cases h:n≤v;exact Int.ofNat_le.mpr h;exact False.elim (ord.2 (low v (by omega)))⟩

theorem finite_near_one (A : Alphabet K) (size : A.elems.length=2) (s n L : Nat) (sp : 0<s)
    (bound : L≤after s 1) :
    Lower one dom (finite one dom A s (n+1)-1) L := by
  induction n with
  | zero=>
    change Lower one dom ((incl one dom).cast (cutoff (powerSum A) 1 [s])-1) _
    have id : cutoff (powerSum A) 1 [s]=1:=by change 0+powerSum A 0 s*1=1;rw [zero_add,powerSum_zero,one_mul]
    rw [id,(incl one dom).one,sub_eq_add_neg,add_neg];exact Or.inl rfl
  | succ n ih=>
    rw [finite_succ]
    have eq (a b:R) : a+b-1=(a-1)+b:=by simp only [sub_eq_add_neg];ac_rfl
    rw [eq];apply ih.add one dom
    have gr:=SheatsExchange.degree_growth A prime_two (f:=1) (by simpa using size) (by omega) one dom s sp
    have base:degreeOrder A one dom s 1=after s 1:=by rw [binary_cost A one dom size sp];change 0+after s 1=after s 1;omega
    have le : degreeOrder A one dom s 1≤degreeOrder A one dom s (n+1):=by
      cases n with
      | zero=>exact Nat.le_refl _
      | succ n=>exact Nat.le_of_lt (gr _ _ (by omega))
    exact Or.inr ⟨_,embed_order one dom (degreeOrder_spec A one dom sp (n+1)),by omega⟩

theorem norm_near_one (A : Alphabet K) (size : A.elems.length=2) (s n L : Nat) (sp : 0<s) (bound : L≤s) :
    Lower one dom (normalizedDegree one dom A s n-1) L := by
  have f:=finite_near_one one dom A size s n L sp (by have:=after_step s 0;change s<after s 1 at this;omega)
  change Lower one dom (finite one dom A s (n+1)+xp s*finite one dom A s n-1) _
  have eq (a b:R) : a+b-1=(a-1)+b:=by simp only [sub_eq_add_neg];ac_rfl
  rw [eq];apply f.add one dom
  cases n with
  | zero=>left;rw [show finite one dom A s 0=0 from (incl one dom).zero,mul_zero]
  | succ n=>exact Or.inr ⟨_,fracOrder_mul one dom (xp_order one dom s) (unit_finite one dom A s _ sp (Nat.succ_pos n)),by omega⟩

theorem unit_product (A : Alphabet K) (size : A.elems.length=2) {u v : R} {L : Nat}
    (hu : Lower one dom (u-1) L) (hv : Lower one dom (v-1) L) (uv : FractionOrder dom u 0) :
    Lower one dom (u*v-1) L := by
  have h:=(exact_lower one dom uv).mul one dom hv
  rw [Int.zero_add] at h
  have eq:u*v-1=(u-1)+u*(v-1):=by
    rw [mul_sub,mul_one];simp only [sub_eq_add_neg,neg_same one dom A size]
    calc _=(u+u)+(u*v+1) := by rw [char_two one dom A size,zero_add]
         _=_ := by ac_rfl
  rw [eq];exact hu.add one dom h

theorem divide_lower {u v : R} {n m : Int} (hu : FractionOrder dom u n) (h : Lower one dom (u*v) (n+m)) :
    Lower one dom v m := by
  by_cases z:v=0
  · exact Or.inl z
  obtain ⟨t,vo⟩:=fracOrder_exists one dom z
  exact Or.inr ⟨t,vo,by have:=exact_le_lower one dom (fracOrder_mul one dom hu vo) h;omega⟩

theorem norm_order (A : Alphabet K) {s : Nat} (sp : 0<s) (n : Nat) :
    FractionOrder dom ((incl one dom).cast (normalizedSum one dom A s n)) 0 := by
  apply embed_order one dom (k:=0)
  refine ⟨fun j h=>False.elim (Nat.not_lt_zero _ h),?_⟩
  change (powerSum A n s).coeff (degreeOrder A one dom s n+0)≠0
  rw [Nat.add_zero];exact (degreeOrder_spec A one dom sp n).2

theorem nearby_sum {A : Alphabet K} (_size : A.elems.length=2) {a b c d : R} {n : Int}
    (ac : Lower one dom (a+c) n) (bd : Lower one dom (b+d) n) :
    Lower one dom ((a+b)+(c+d)) n:=by
  have eq:(a+b)+(c+d)=(a+c)+(b+d):=by ac_rfl
  rw [eq];exact ac.add one dom bd

theorem remove_sum {A : Alphabet K} (size : A.elems.length=2) {x y : R} {n : Int}
    (xy : Lower one dom (x+y) n) (xlow : Lower one dom x n) : Lower one dom y n:=by
  have eq:x+(x+y)=y:=by rw [←add_assoc,char_two one dom A size,zero_add]
  rw [←eq];exact xlow.add one dom xy

theorem replace_jet (A : Alphabet K) (size : A.elems.length=2) {F U : R} {v : Int} {L : Nat}
    (fo : FractionOrder dom F v) (jet : Lower one dom (U-1) L) :
    Lower one dom (F*U+F) (v+L):=by
  have h:=(exact_lower one dom fo).mul one dom jet
  rw [mul_sub,mul_one,sub_eq_add_neg,neg_same one dom A size] at h
  exact h

theorem replace_two_jets (A : Alphabet K) (size : A.elems.length=2) {u v U V : R} {E : Int} {δ L : Nat}
    (eu : FractionOrder dom u E) (ev : FractionOrder dom v (E+δ)) (uU : Lower one dom (U-1) L)
    (vV : Lower one dom (V-1) L) :
    Lower one dom ((u*U+v*V)+(u+v)) (E+L) :=
  nearby_sum one dom size (replace_jet one dom A size eu uU)
    ((replace_jet one dom A size ev vV).mono one dom (by omega))

theorem pair_order_tie {x y u v : R} {E F : Int} {δ L : Nat} (dp : 0<δ) (lp : 0<L)
    (x0 : FractionOrder dom x E) (x1 : FractionOrder dom y (E+δ))
    (u0 : FractionOrder dom u F) (u1 : FractionOrder dom v (F+δ))
    (h : Lower one dom ((x+y)+(u+v)) (min E F+L)) : E=F := by
  have ea:=exact_add one dom x0 (Or.inr ⟨_,x1,by omega⟩)
  have eb:=exact_add one dom u0 (Or.inr ⟨_,u1,by omega⟩)
  rcases Int.lt_trichotomy E F with l|eq|r
  · have o:=exact_add one dom ea (Or.inr ⟨_,eb,by omega⟩)
    have e:=exact_le_lower one dom o h;rw [Int.min_eq_left (by omega)] at e;omega
  · exact eq
  · rw [add_comm] at h;have o:=exact_add one dom eb (Or.inr ⟨_,ea,by omega⟩)
    have e:=exact_le_lower one dom o h;rw [Int.min_eq_right (by omega)] at e;omega

theorem paired_jets (A : Alphabet K) (size : A.elems.length=2) {u u' v v' : Series K}
    {E F : Int} {δ L : Nat} (dp : 0<δ) (lp : 0<L)
    (uo : FractionOrder dom ((incl one dom).cast u) 0) (vo : FractionOrder dom ((incl one dom).cast v) 0)
    (u'o : FractionOrder dom ((incl one dom).cast u') 0) (v'o : FractionOrder dom ((incl one dom).cast v') 0)
    (uj : ∀i,i<L→u.coeff i=u'.coeff i) (vj : ∀i,i<L→v.coeff i=v'.coeff i)
    (both : Lower one dom
      ((signedPower one dom E*(incl one dom).cast u+signedPower one dom (E+δ)*(incl one dom).cast u')+
       (signedPower one dom F*(incl one dom).cast v+signedPower one dom (F+δ)*(incl one dom).cast v'))
      (min E F+L)) :
    E=F ∧ ∀i,i<L→u.coeff i=v.coeff i := by
  let P:=signedPower one dom
  let cast:Series K→R:=(incl one dom).cast
  have ft (x : Int) {t : Series K} (o : FractionOrder dom (cast t) 0) :
      FractionOrder dom (P x*cast t) x:=by simpa only [Int.add_zero] using fracOrder_mul one dom (signed_order one dom x) o
  have rank (x : Int) {s t : Series K} (a : FractionOrder dom (cast s) 0) (b : FractionOrder dom (cast t) 0) :
      FractionOrder dom (P x*cast s+P (x+δ)*cast t) x:=exact_add one dom (ft x a) (Or.inr ⟨_,ft _ b,by omega⟩)
  have e:=rank E uo u'o;have f:=rank F vo v'o
  have eq : E=F:=by
    rcases Int.lt_trichotomy E F with lt|eq|gt
    · have order:=exact_add one dom e (Or.inr ⟨_,f,by omega⟩)
      have h:=exact_le_lower one dom order both;rw [Int.min_eq_left (by omega)] at h;omega
    · exact eq
    · rw [add_comm] at both
      have order:=exact_add one dom f (Or.inr ⟨_,e,by omega⟩)
      have h:=exact_le_lower one dom order both;rw [Int.min_eq_right (by omega)] at h;omega
  subst F
  rw [Int.min_self,signed_add,signed_nat] at both
  have regroup : (P E*cast u+P E*xp δ*cast u')+(P E*cast v+P E*xp δ*cast v')=
      P E*((cast u+cast v)+xp δ*(cast u'+cast v')):=by simp only [mul_add];ac_rfl
  have raw:=divide_lower one dom (signed_order one dom E) (regroup ▸ both)
  have close (a b : Series K) (h:∀i,i<L→a.coeff i=b.coeff i) :
      Lower one dom (cast a+cast b) L:=by
    change Lower one dom ((incl one dom).cast a+(incl one dom).cast b) _
    rw [←(incl one dom).add];apply (embedded_lower one dom _ _).2
    intro i il;change a.coeff i+b.coeff i=0;rw [h i il]
    have ch:=(characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size)).vanishes
    have eq:(1:K)+1=0:=by simpa only [PacketCoefficients.natScalar,zero_add] using ch
    have r:=congrArg (fun x:K=>x*b.coeff i) eq;simpa only [add_mul,one_mul,zero_mul] using r
  let X:=cast u+cast v;let Y:=cast u'+cast v'
  have diff:Lower one dom (X+Y) L:=nearby_sum one dom size (close u u' uj) (close v v' vj)
  have shift:= (exact_lower one dom (xp_order one dom δ)).mul one dom diff
  have identity:(X+xp δ*Y)+(xp δ*(X+Y))=(1+xp δ)*X:=by
    rw [mul_add (xp δ) X Y,add_mul,one_mul]
    calc _=(X+xp δ*X)+(xp δ*Y+xp δ*Y) := by ac_rfl
         _=_ := by rw [char_two one dom A size,add_zero]
  have h:=raw.add one dom (shift.mono one dom (by omega : (L:Int)≤(δ:Int)+L))
  change Lower one dom ((X+xp δ*Y)+(xp δ*(X+Y))) (L:Int) at h;rw [identity] at h
  have hn:Lower one dom X L:=divide_lower one dom (one_plus_xp one dom dp) (by simpa using h)
  change Lower one dom ((incl one dom).cast u+(incl one dom).cast v) _ at hn
  rw [←(incl one dom).add] at hn
  refine ⟨rfl,fun i hi=>?_⟩
  have z:=(embedded_lower one dom _ _).1 hn i hi
  change u.coeff i+v.coeff i=0 at z
  have eqn:=congrArg (fun t:K=>t+v.coeff i) z
  have ch:=(characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size)).vanishes
  have two:(1:K)+1=0:=by simpa only [PacketCoefficients.natScalar,zero_add] using ch
  have vv:=congrArg (fun x:K=>x*v.coeff i) two
  simp only [add_mul,one_mul,zero_mul] at vv
  simpa only [add_assoc,vv,add_zero,zero_add] using eqn

end MZV.ThakurVisibility.BinaryPlace
