import CarlitzCanonicalCongruence
import ThakurOrdinaryNumerators

/-! Degree bounds, node specialization and ordinary lifting for the
canonical strict and complementary differences. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzResidues CarlitzPellarin ValueAlgebra Joint ThakurGauss
  OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic
variable {R : Type u} [CutoffRing R]

def windowPoly (q B : Nat) (T : R) (r : Nat) : Polynomial.Poly R :=
  window q B (Polynomial.consts.cast T) Polynomial.Z r

theorem window_coeffs (q B : Nat) (T : R) (r : Nat) :
    (windowPoly q B T r).val=window q B (Lift T) (CarlitzSubspace.X 1) r :=
  map_window Polynomial.incl q B _ _ r

theorem window_eval (q B : Nat) (T y : R) (r : Nat) :
    (Polynomial.evaluate y).cast (windowPoly q B T r)=window q B T y r := by
  rw [windowPoly,map_window,Polynomial.eval_const,Polynomial.eval_Z]

theorem bounded_window (q B : Nat) (T : R) (r : Nat) :
    Bounded (windowPoly q B T r).val (removed q B r) := by
  rw [window_coeffs]
  induction r with
  | zero => exact bounded_X 0
  | succ r ih =>
    rw [window_last,removed,Xpow,Nat.one_mul];apply bounded_mul ih
    intro n hn
    change (if n=0 then T else 0)-(if n=B*q^r then (1:R) else 0)=0
    rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]

theorem strictTerm_coeffs {q : Nat} (N : Nodes R q) (k g j : Nat) :
    (strictTermPoly N k g j).val=strictTerm (mapNodes constants N) (CarlitzSubspace.X 1) k g j := by
  change Polynomial.incl.cast (strictTermPoly N k g j)=_
  rw [strictTermPoly,map_strictTerm];rfl

def headBudget (q g k j : Nat) := q*j/(q-1)+g*ellDegree q k
theorem strictTerm_bounded {q : Nat} (hq : 1<q) (N : Nodes R q) (k g j : Nat) :
    Bounded (strictTermPoly N k g j).val (headBudget q g k j) := by
  rw [strictTerm_coeffs,strictTerm,←series_pow]
  exact bounded_mul (interpolator_bounded hq N j) (bounded_pow (special_bound N k) g)

theorem headBudget_cost {q t B g : Nat} (hq : 1<q) (k j : Nat) (bg : B=q^(k+1)*g) (head : j+1=t+g) :
    (q-1)*headBudget q g k j<q*t+B := by
  have pos : 0<q := by omega
  have bound : (q-1)*(q*j/(q-1))≤q*j := (Nat.mul_comm ..) ▸ Nat.div_mul_le_self .. 
  have exact : (q-1)*(g*ellDegree q k)+q*g=B := by
    rw [bg,show (q-1)*(g*ellDegree q k)=(q-1)*ellDegree q k*g by ac_rfl,
      ←Nat.add_mul,CarlitzInterpolation.ell_cost hq,Nat.pow_succ']
  have plus := congrArg (q*·) head
  change q*(j+1)=q*(t+g) at plus
  rw [Nat.mul_succ,Nat.mul_add] at plus
  rw [headBudget,Nat.mul_add];omega

private theorem scalarBound (c : R) {F : Series R} {m : Nat} (bd : Bounded F m) :
    Bounded (Lift c*F) m := fun i hi => by rw [lift_coeff,bd i hi,mul_zero]
private theorem minusBound {F G : Series R} {m : Nat} (a : Bounded F m) (b : Bounded G m) : Bounded (F-G) m := by
  intro i hi;change F.coeff i-G.coeff i=0;rw [a i hi,b i hi,sub_eq_add_neg,add_neg]

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "L" => Coefficient one dom
local instance : CutoffRing L := ambientRing one dom
private local instance : Std.Associative (fun a b : L => a*b) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b : L => a*b) := ⟨mul_comm⟩

theorem ordinary_of_normalized (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {w m : Nat} (pw : 0<w) (P : Polynomial.Poly L) (bP : Bounded P.val m)
    (rP : rationalCoefficients one dom P.val) (sub : (A.elems.length-1)*m<A.elems.length*w)
    (Xn : Nat→Series K) (v : Series K) (ev : ∀ n,(Polynomial.evaluate (iterate A.elems.length (theta one dom) n)).cast P=
      powK (ell (nodes one dom hq) n) w*(incl one dom).cast (Xn n))
    (lim : Analytic.Weak.Limit (degreeSum Xn) v) (per : Jets.PeriodLine A.elems.length w v) :
    Solves one dom A.elems.length w P.val := by
  let q := A.elems.length
  let I := incl one dom
  let N := nodes one dom hq
  have values (n : Nat) : I.cast (Xn n)=I.cast (degreeFactor q n w)*valueAt (iterate q (theta one dom) n) P.val m := by
    rw [←Polynomial.value_eq _ P bP]
    change _=I.cast _*(Polynomial.evaluate (iterate q (theta one dom) n)).cast P
    rw [ev n]
    change _=I.cast (seriesPow _ w)*(_*_)
    have uu : I.cast (invEll q n)*ell N n=1 := (mul_comm ..).trans (ell_inverse one dom A hp size hq n)
    rw [series_pow,I.pow,←mul_assoc,←pow_mul,uu,pow_one_base,one_mul]
  have fr:=Analytic.Geometric.frobenius_of_characteristic hp.1 (characteristic_of_prime_power A one dom hp size) dom
  exact lifting one dom hq size fr pw P.val bP rP sub Xn v values lim per

theorem strictForcing_rational {q : Nat} (hq : 1<q) {c d : L} (rc : IsRational dom c) (rd : IsRational dom d)
    (k l g h j i : Nat) : rationalCoefficients one dom (strictForcing (nodes one dom hq) c d k l g h j i).val := by
  let C := coefficients_closed one dom
  let N := nodes one dom hq
  have term (k g j : Nat) : rationalCoefficients one dom (strictTermPoly N k g j).val := by
    rw [strictTerm_coeffs];exact C.mul (interp_rational one dom hq j) (C.pow (special_rational one dom hq k) g)
  exact C.sub (C.mul (lift_rational one dom rc) (term k g j)) (C.mul (lift_rational one dom rd) (term l h i))

theorem complementary_rational {q : Nat} (hq : 1<q) (k l g h j i : Nat) :
    rationalCoefficients one dom (complementaryPolynomial (nodes one dom hq) k l g h j i).val := by
  let C := coefficients_closed one dom
  let N := nodes one dom hq
  have term (k g j : Nat) : rationalCoefficients one dom (companionPoly N k g j).val := by
    rw [companion_coeffs]
    exact C.mul (C.pow (special_rational one dom hq k) g)
      (C.add (cutoff_rational one dom hq (j+1)) (interp_rational one dom hq j))
  exact C.sub (term k g j) (term l h i)


/-- The strict difference and the complementary block of a singleton times a tail. -/
def strictResidual (A : Alphabet K) (a b : Nat) (u v : Word) (c : K) : Series K :=
  zeta A (a::u)-Lift c*zeta A (b::v)
def complementaryValue (A : Alphabet K) (a b : Nat) (J : Word) : Series K :=
  zeta A [a]*zeta A (b::J)-zeta A (a::b::J)

theorem strict_diff_limit (A : Alphabet K) (a b : Nat) (pa : 0<a) (pb : 0<b) (U V : Word) (c : K) :
    Weak.Limit (degreeSum (fun n=>powerSum A n a*cutoff (powerSum A) n U-
      Lift c*(powerSum A n b*cutoff (powerSum A) n V))) (strictResidual A a b U V c) := by
  intro j;refine ⟨j+1,fun n hn => ?_⟩
  rw [Kernel.dsum_sub,←Kernel.mul_dsum]
  change Weak.agrees j (cutoff (powerSum A) n (a::U)-Lift c*cutoff (powerSum A) n (b::V))
    (zeta A (a::U)-Lift c*zeta A (b::V))
  simp only [sub_eq_add_neg];apply (Weak.agrees_ring j).add
  · intro i hi;exact zeta_coefficient_stable A U pa (by omega)
  · apply (Weak.agrees_ring j).neg;apply (Weak.agrees_ring j).mul (fun _ _=>rfl)
    intro i hi;exact zeta_coefficient_stable A V pb (by omega)

private theorem complementary_agrees (A : Alphabet K) (a b : Nat) (pa : 0<a) (pb : 0<b) (J : Word)
    (N j : Nat) (hn : j<N) :
    Weak.agrees j (complementaryCutoff (powerSum A) N a b J) (complementaryValue A a b J) := by
  let S := powerSum A
  have part:=cutoff_product_partition S N a b J
  have eq : complementaryCutoff S N a b J=cutoff S N [a]*cutoff S N (b::J)-cutoff S N (a::b::J) := by
    rw [part,add_comm (cutoff S N (a::b::J)),sub_eq_add_neg,add_assoc,add_neg,add_zero]
  rw [eq,complementaryValue,sub_eq_add_neg,sub_eq_add_neg]
  apply (Weak.agrees_ring j).add
  · apply (Weak.agrees_ring j).mul
    · intro i hi;exact zeta_coefficient_stable A [] pa (by omega)
    · intro i hi;exact zeta_coefficient_stable A J pb (by omega)
  · apply (Weak.agrees_ring j).neg;intro i hi;exact zeta_coefficient_stable A (b::J) pa (by omega)

def complementBlock (A : Alphabet K) (a b : Nat) (J : Word) (n : Nat) :=
  (powerSum A n b*cutoff (powerSum A) (n+1) [a])*cutoff (powerSum A) n J

theorem complementary_diff_limit (A : Alphabet K) (a b c d : Nat) (pa : 0<a) (pb : 0<b)
    (pc : 0<c) (pd : 0<d) (J : Word) :
    Weak.Limit (degreeSum (fun n=>complementBlock A a b J n-complementBlock A c d J n))
      (complementaryValue A a b J-complementaryValue A c d J) := by
  intro j;refine ⟨j+1,fun n hn => ?_⟩
  rw [Kernel.dsum_sub];change Weak.agrees j (complementaryCutoff (powerSum A) n a b J-complementaryCutoff (powerSum A) n c d J) _
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (Weak.agrees_ring j).add (complementary_agrees A a b pa pb J n j (by omega))
    ((Weak.agrees_ring j).neg (complementary_agrees A c d pc pd J n j (by omega)))

theorem head_reduced_of_period (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h s t : Nat} (hg : ∃ d,g=p^d) (hh : ∃ d,h=p^d) (gh : g<h) (hb : h<B)
    (k l r j i : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h)
    (bs : B=A.elems.length*s) (ps : 0<s) (head : j+1=t+g) (head' : i+1=t+h) (lam : K)
    (per : let q:=A.elems.length;Jets.PeriodLine q (B*q^r+t) (strictResidual A (j+1) (i+1) (word q B g r) (word q B h r) lam)) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;let V := B*q^r;let T := powK θ V;
    ∃ c e : L,(powK θ g-T)*c=1 ∧ (powK θ h-T)*e=1 ∧
    ∃ F : Series L,Bounded F ((s+t)/(q-1)) ∧ spread q F=nodeFactor s T*(powK (nodeFactor 1 θ) t*F)+
        (strictForcing N c ((base one dom).cast lam*e) k l g h j i).val := by
  let q:=A.elems.length
  let θ:=theta one dom
  let N:=nodes one dom hq
  let V:=B*q^r
  let T:=powK θ V
  let d:=fixedProduct q B T θ r
  let I:=incl one dom
  let z:=(base one dom).cast lam
  let U:=word q B g r
  let W:=word q B h r
  let Xn:=fun n=>powerSum A n (j+1)*cutoff (powerSum A) n U-Lift lam*(powerSum A n (i+1)*cutoff (powerSum A) n W)
  obtain ⟨c,cinv,ce⟩:=actual_strict_term one dom A hp size hq hg k bg r j
  obtain ⟨e,einv,ee⟩:=actual_strict_term one dom A hp size hq hh l bh r i
  change ((powK θ g-T)*d)*c=1 at cinv
  change ((powK θ h-T)*d)*e=1 at einv
  let D := strictForcing N c (z*e) k l g h j i
  let P := windowPoly q B T (r+1)*D
  let m := max (headBudget q g k j) (headBudget q h l i)
  let b := removed q B (r+1)+m
  have bD : Bounded D.val m := by
    apply minusBound
    · exact scalarBound c (fun n hi => strictTerm_bounded hq N k g j n (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hi))
    · exact scalarBound (z*e) (fun n hi => strictTerm_bounded hq N l h i n (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hi))
  have bP : Bounded P.val b := bounded_mul (bounded_window q B T (r+1)) bD
  have cm : (q-1)*m<q*t+B := by
    have l₁:=headBudget_cost hq k j bg head;have r₁:=headBudget_cost hq l i bh head'
    dsimp [m];rcases Nat.le_total (headBudget q g k j) (headBudget q h l i) with le|le
    · rw [Nat.max_eq_right le];exact r₁
    · rw [Nat.max_eq_left le];exact l₁
  have cost := removed_weight hq B (r+1)
  change (q-1)*removed q B (r+1)+B=B*q^(r+1) at cost
  have step : B*q^(r+1)=q*V := by dsimp only [V];rw [Nat.pow_succ];ac_rfl
  rw [step] at cost
  have bound : (q-1)*b<q*(V+t) := by dsimp only [b];rw [Nat.mul_add,Nat.mul_add];omega
  let C:=rational_closed one dom
  let CS:=coefficients_closed one dom
  have rθ:=theta_rational one dom
  have rT:=C.pow rθ V
  have rd:=C.fixed_val q B rT rθ r
  have rc:=inverse_rational one dom (C.mul (C.sub (C.pow rθ g) rT) rd) cinv
  have re:=inverse_rational one dom (C.mul (C.sub (C.pow rθ h) rT) rd) einv
  have rz : IsRational dom z := embedded_rational one dom (show ValueAlgebra.Polynomial (Lift lam) from
    ⟨0,fun i hi=>if_neg (by omega)⟩)
  have rwin : rationalCoefficients one dom (windowPoly q B T (r+1)).val := by
    rw [window_coeffs];exact CS.window_val q B (lift_rational one dom rT) (variable_rational one dom 1) (r+1)
  have rat : rationalCoefficients one dom P.val := CS.mul rwin (strictForcing_rational one dom hq rc (C.mul rz re) k l g h j i)
  have bv : B≤V := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  have ev (n : Nat) : (Polynomial.evaluate (iterate q θ n)).cast P=powK (ell N n) (V+t)*I.cast (Xn n) := by
    let y:=iterate q θ n
    let L₀:=powK (ell N n) (V+t)
    let S:=I.cast (powerSum A n (j+1)*cutoff (powerSum A) n U)
    let S':=I.cast (powerSum A n (i+1)*cutoff (powerSum A) n W)
    let W₀:=window q B T y (r+1)
    have left := ce n
    have right := ee n
    change powK (ell N n) ((j+1)+(V-g))*S=W₀*(c*strictTerm N y k g j) at left
    change powK (ell N n) ((i+1)+(V-h))*S'=W₀*(e*strictTerm N y l h i) at right
    rw [show (j+1)+(V-g)=V+t by omega] at left
    rw [show (i+1)+(V-h)=V+t by omega] at right
    change (Polynomial.evaluate y).cast (windowPoly q B T (r+1)*D)=_
    rw [(Polynomial.evaluate y).mul,window_eval,show D=Polynomial.consts.cast c*strictTermPoly N k g j-
      Polynomial.consts.cast (z*e)*strictTermPoly N l h i from rfl,map_sub,(Polynomial.evaluate y).mul,(Polynomial.evaluate y).mul,
      Polynomial.eval_const,Polynomial.eval_const,strictTerm_eval,strictTerm_eval]
    change W₀*(c*strictTerm N y k g j-(z*e)*strictTerm N y l h i)=L₀*I.cast (_-_*_)
    rw [map_sub,I.mul (Lift lam),mul_sub,mul_sub]
    change W₀*(c*strictTerm N y k g j)-W₀*((z*e)*strictTerm N y l h i)=L₀*S-L₀*(z*S')
    rw [←left,show W₀*((z*e)*strictTerm N y l h i)=z*(W₀*(e*strictTerm N y l h i)) by ac_rfl,←right]
    dsimp only [L₀];congr 1;ac_rfl
  let H:=ordinary_of_normalized one dom A hp size hq (by omega : 0<V+t) P bP rat bound Xn _
    ev (strict_diff_limit A (j+1) (i+1) (by omega) (by omega) U W lam) per
  apply Exists.intro (d*c);apply Exists.intro (d*e)
  refine ⟨(mul_assoc ..).symm.trans cinv,(mul_assoc ..).symm.trans einv,?_⟩
  apply strict_gauge_reduction one dom A hp size hq hg k l r j i t bg bs ps c e z
  obtain ⟨F,bF,_,eq⟩:=H
  refine ⟨F,bF,?_⟩
  change spread q F=_+(windowPoly q B T (r+1)).val*D.val at eq
  rw [window_coeffs] at eq;exact eq


include one dom in
/-- Complementary lifting, including all finite and infinite node identities. -/
theorem separated_of_complementary_period (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h m t : Nat} (hg : ∃ z,g=p^z) (hh : ∃ z,h=p^z)
    (k l : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h) (gh : g<h) (hb : h<B)
    (r j i : Nat) (head : j+1=t+g) (head' : i+1=t+h) (eg : A.elems.length-1∣j+1)
    (eh : A.elems.length-1∣i+1) (pt : 0<t) (mB : m<B) (balance : A.elems.length*m=m+t+B)
    (u : Word) (pu : Positive u)
    (per : let q:=A.elems.length;let J:=suffix q B r;
      Jets.PeriodLine q (B*q^r+t) (complementaryValue A (j+1) (B-g) J-complementaryValue A (i+1) (B-h) J)) :
    zeta A (u++(j+1)::word A.elems.length B g r)≠zeta A (u++(i+1)::word A.elems.length B h r) := by
  let q:=A.elems.length
  let θ:=theta one dom
  let N:=nodes one dom hq
  let V:=B*q^r
  let T:=powK θ V
  let d:=fixedProduct q B T θ r
  let I:=incl one dom
  let J:=suffix q B r
  let D:=complementaryPolynomial N k l g h j i
  let Xn:=fun n=>complementBlock A (j+1) (B-g) J n-complementBlock A (i+1) (B-h) J n
  have powB : ∃ z,B=p^z := by
    obtain ⟨a,ea⟩:=hg;exact ⟨f*(k+1)+a,by rw [bg,size,ea,Nat.pow_add p (f*(k+1)) a,Nat.pow_mul]⟩
  obtain ⟨c,cinv,ce⟩:=suffix_polynomial one dom A hp size hq powB r
  change d*c=1 at cinv
  let Win:=windowPoly q (q*B) T r
  let P:=(Polynomial.consts.cast c*Win)*D
  let b:=removed q (q*B) r+(m+t)
  have bD : Bounded D.val (m+t) := by
    apply minusBound
    · exact fun n hi=>companion_bounded hq N k g j n (Nat.lt_of_le_of_lt (companion_degree hq balance k bg j head) hi)
    · exact fun n hi=>companion_bounded hq N l h i n (Nat.lt_of_le_of_lt (companion_degree hq balance l bh i head') hi)
  have bP : Bounded P.val b := bounded_mul (scalarBound c (bounded_window q (q*B) T r)) bD
  have bv : B≤V := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  have bound : (q-1)*b<q*(V+t) := by
    have cost:=removed_weight hq (q*B) r
    change (q-1)*removed q (q*B) r+q*B=q*B*q^r at cost
    rw [Nat.mul_assoc] at cost
    change (q-1)*removed q (q*B) r+q*B=q*V at cost
    have step (u : Nat) : (q-1)*u+u=q*u := by rw [←Nat.succ_mul];congr 1;dsimp [q];omega
    have Bq : B<q*B := by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right (show 1<q from hq) (by omega : 0<B)
    change q*m=m+t+B at balance
    dsimp only [b];rw [Nat.mul_add,Nat.mul_add,Nat.mul_add];have := step t;have := step m;omega
  let C:=rational_closed one dom
  let CS:=coefficients_closed one dom
  have rt:=theta_rational one dom
  have rT:=C.pow rt V
  have rc:=inverse_rational one dom (C.fixed_val q B rT rt r) cinv
  have rwin : rationalCoefficients one dom Win.val := by
    dsimp only [Win];rw [window_coeffs];exact CS.window_val q (q*B) (lift_rational one dom rT) (variable_rational one dom 1) r
  have rat : rationalCoefficients one dom P.val :=
    CS.mul (CS.mul (lift_rational one dom rc) rwin) (complementary_rational one dom hq k l g h j i)
  have values (n : Nat) : (Polynomial.evaluate (iterate q θ n)).cast P=powK (ell N n) (V+t)*I.cast (Xn n) := by
    let y:=iterate q θ n
    let E:=Polynomial.evaluate y
    let Aₙ:=I.cast (cutoff (powerSum A) n J)
    let Lₙ:=ell N n
    let WT:=window q (q*B) T y r
    have su:=ce n
    change powK Lₙ (V-B)*Aₙ=c*WT at su
    have comp (g k j : Nat) (pg : ∃ a,g=p^a) (hbg : B=q^(k+1)*g)
        (tg : j+1=t+g) (le : g<B) (dv : q-1∣j+1) :
        (c*WT)*companion N y k g j=powK Lₙ (V+t)*I.cast (complementBlock A (j+1) (B-g) J n) := by
      have h:=actual_companion_node one dom A hp size hq k g j n pg dv
      change companion N y k g j=powK Lₙ ((q^(k+1)*g-g)+(j+1))*I.cast _ at h
      rw [←hbg] at h
      rw [h,←su,complementBlock,I.mul _ (cutoff (powerSum A) n J),
        show V+t=(V-B)+((B-g)+(j+1)) by omega,FieldMoments.pow_add Lₙ (V-B) ((B-g)+(j+1))]
      dsimp only [Aₙ];ac_rfl
    change E.cast ((Polynomial.consts.cast c*Win)*D)=_
    rw [E.mul,E.mul,Polynomial.eval_const,show E.cast Win=WT from window_eval ..]
    change (c*WT)*E.cast (companionPoly N k g j-companionPoly N l h i)=powK Lₙ (V+t)*I.cast (_-_)
    rw [map_sub,show E.cast (companionPoly N k g j)=companion N y k g j from companion_eval ..,
      show E.cast (companionPoly N l h i)=companion N y l h i from companion_eval ..,
      map_sub,mul_sub,mul_sub,comp g k j hg bg head (by omega) eg,comp h l i hh bh head' hb eh]
  have sol:=ordinary_of_normalized one dom A hp size hq (by omega : 0<V+t) P bP rat bound Xn _ values
    (complementary_diff_limit A (j+1) (B-g) (i+1) (B-h) (by omega) (by omega) (by omega) (by omega) J) per
  apply separated_of_unreduced_mixed one dom A hp size hq hg hh k l bg bh gh hb r j i head head' eg eh pt mB balance u pu
  obtain ⟨F,bF,_,eq⟩:=sol
  refine ⟨c,cinv,F,bF,?_⟩
  change spread q F=_+(Lift c*(windowPoly q (q*B) T r).val)*D.val at eq
  rw [window_coeffs] at eq;exact eq


include one dom in
/-- Positive-offset equal-depth comparison from the two period-line statements.
The scalar, head bounds and divisibilities are consequences of the strict
statement; divisibilities can therefore be used to establish the complementary
statement. -/
theorem positive_of_periods (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (large : 2<A.elems.length) {B g h t : Nat} (hg : ∃ d,g=p^d) (hh : ∃ d,h=p^d)
    (k l : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h) (gh : g<h) (hb : h<B)
    (r j i : Nat) (pr : 0<r) (head : j+1=t+g) (head' : i+1=t+h) (pt : 0<t) (lam : K) (nz : lam≠0)
    (u : Word) (pu : Positive u)
    (strict : let q:=A.elems.length;Jets.PeriodLine q (B*q^r+t) (strictResidual A (j+1) (i+1) (word q B g r) (word q B h r) lam))
    (mixed : let q:=A.elems.length;let J:=suffix q B r;
      lam=1 → q-1∣(j+1) → q-1∣(i+1) →
      Jets.PeriodLine q (B*q^r+t) (complementaryValue A (j+1) (B-g) J-complementaryValue A (i+1) (B-h) J)) :
    zeta A (u++(j+1)::word A.elems.length B g r)≠scale lam (zeta A (u++(i+1)::word A.elems.length B h r)) := by
  let q:=A.elems.length
  let s:=q^k*g
  let T:=powK (theta one dom) (B*q^r)
  have hq : 1<q:=by dsimp[q];omega
  have bs : B=q*s := by dsimp [s];rw [bg];change q^(k+1)*g=q*(q^k*g);rw [Nat.pow_succ'];ac_rfl
  have ps : 0<s := by
    by_cases z : s=0
    · rw [z,Nat.mul_zero] at bs;omega
    · omega
  obtain ⟨c,e,ci,ei,F,bd,eq⟩:=head_reduced_of_period one dom A hp size hq hg hh gh hb k l r j i bg bh bs ps head head' lam strict
  have top : 2*B≤B*q^r := by
    have p : q≤q^r := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤r by omega)
    rw [Nat.mul_comm B];exact Nat.mul_le_mul_right B (by omega)
  have bud : (q-1)*((s+t)/(q-1))≤s+t := by rw [Nat.mul_comm];exact Nat.div_mul_le_self ..
  obtain ⟨scalar,_,_,tB⟩:=strict_head_bounds one dom A hp size hq hg hh bs top gh hb k l j i bg bh head head' lam nz c e ci ei pt bud F bd eq
  obtain ⟨eg,eh⟩:=strict_head_congruences one dom A hp size hq hg hh r (Nat.mul_comm B _) bs top gh hb k l j i bg bh head head' lam nz c e ci ei pt bud F bd eq
  have big : q-1∣B+t := by
    have Δ : q-1∣B-g := bg ▸ power_gap_div hq (k+1) g
    rw [head] at eg
    exact (show t+g+(B-g)=B+t by omega) ▸ Nat.dvd_add eg Δ
  let m := (B+t)/(q-1)
  have em : (q-1)*m=B+t := Nat.mul_div_cancel' big
  have bal : q*m=m+t+B := by
    have h : (q-1)*m+m=q*m := by rw [←Nat.succ_mul];congr 1;omega
    omega
  have mb : m<B := by
    apply Nat.lt_of_not_ge;intro le
    have x := Nat.mul_le_mul_left (q-1) le
    have y := Nat.mul_le_mul_right B (show 2≤q-1 by dsimp[q];omega)
    omega
  have res:=separated_of_complementary_period one dom A hp size hq hg hh k l bg bh gh hb r j i head head' eg eh pt mb bal u pu (mixed scalar eg eh)
  rw [scalar,show scale 1 (zeta A (u++(i+1)::word q B h r))=zeta A (u++(i+1)::word q B h r) by
    apply Series.ext;funext n;exact one_mul _];exact res

end MZV.CarlitzCanonical
