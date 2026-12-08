import ThakurTerminalScale
import ThakurOriginGauge
import ThakurGaussTheorem
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R :=ambientRing one hd

private theorem unsqueeze {q w k : Nat} (hq : 1<q) (g : Poly R) (bg : Bounded g.val k) (n:Int)
    (high : ChartBound one hd ((dilate (powK θ q)).cast (strictPolynomial one hd w g).val) (n-(q*w:Nat))) :
    ChartBound one hd ((dilate (powK θ q)).cast g.val) n := by
  let D:=dilate (powK θ q)
  by_cases z:D.cast g.val=0
  · change ChartBound one hd (D.cast g.val) n;rw [z];exact fun _=>Or.inl rfl
  obtain ⟨v,hv⟩:=least_chart_exists one hd (F:=D.cast g.val) (m:=k)
    (fun i hi=>by change powK (powK θ q) i*g.val.coeff i=0;rw [bg i hi,mul_zero]) z
  apply chart_mono one hd hv.bound
  have strict:=least_strict_chart one hd (w:=w) hq hv
  obtain ⟨j,ord⟩:=strict.attained
  rw [←strict_series one hd w g] at ord
  have lo:=exact_le_lower one hd ord (high j);omega

private theorem spread_into_origin {q : Nat} (g : Series R) (L : Int)
    (bd : ChartBound one hd ((dilate (powK θ q)).cast g) L) :
    ChartBound one hd ((dilate θ).cast (spread q g)) L := by
  intro i
  change Lower one hd (powK θ i*(if i%q=0 then g.coeff (i/q) else 0)) _
  by_cases d:i%q=0
  · rw [if_pos d]
    have ij : q*(i/q)=i:=by have:=Nat.mod_add_div i q;omega
    have h:=bd (i/q)
    change Lower one hd (powK (powK θ q) (i/q)*g.coeff (i/q)) _ at h
    rwa [pow_iters,ij] at h
  · rw [if_neg d,mul_zero];exact Or.inl rfl

/-- For a represented strict-difference gauge the forcing at its first
Taylor node has order at least L coefficientwise below the weight, when
the normalized positive-chart forcing has level L. Both first evaluations
vanish since the represented tails are nonempty. -/
theorem nested_coefficients_le {q w k : Nat} (hq : 1<q) (wk : (q-1)*k≤w)
    (g F : Poly R) (gb : Bounded g.val k)
    (sol : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (evalG : (Polynomial.evaluate (powK θ q)).cast (strictPolynomial one hd w g)=0)
    (L : Int) (force : ChartBound one hd ((dilate (powK θ q)).cast F.val) (L-(q*w:Nat))) :
    ∀i,i<w→Lower one hd (((firstChart one hd).cast F).coeff i) L := by
  have high:=(gauge_level_pos_le one hd hq (by omega) wk g F gb sol (L-(q*w:Nat)) (evalG ▸ Or.inl rfl) force).1
  have gB:=unsqueeze one hd hq g gb L high
  let T:=spreadPoly q g
  let G:=strictPolynomial one hd w g
  have bd:=spread_into_origin one hd g.val L gB
  have rw1 : T=G+F:=by apply Subtype.ext;change spread q g.val=G.val+F.val;rw [strict_series];exact sol
  have refl:=reflection_bound one hd (scaledPoly one hd θ T) bd
  let E:=firstChart one hd
  change ChartBound one hd (E.cast T) L at refl
  intro i li;have sm:=refl i
  rw [rw1,E.add] at sm
  change Lower one hd ((E.cast G).coeff i+(E.cast F).coeff i) L at sm
  rw [show (E.cast G).coeff i=0 from first_strict_vanish one hd g i li,zero_add] at sm;exact sm

theorem nested_coefficients {q w k : Nat} (hq : 1<q) (wk : w=(q-1)*k)
    (g F : Poly R) (gb : Bounded g.val k)
    (sol : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (evalG : (Polynomial.evaluate (powK θ q)).cast (strictPolynomial one hd w g)=0)
    (L : Int) (force : ChartBound one hd ((dilate (powK θ q)).cast F.val) (L-(q*w:Nat))) :
    ∀i,i<w→Lower one hd (((firstChart one hd).cast F).coeff i) L :=
  nested_coefficients_le one hd hq (Nat.le_of_eq wk.symm) g F gb sol evalG L force

theorem nested_from_gauge {q w : Nat} (hq : 1<q) (pw : 0<w)
    (F : Poly R) (sol : Solves one hd q w F.val) (zero : (Polynomial.evaluate θ).cast F=0)
    (L : Int) (force : ChartBound one hd ((dilate (powK θ q)).cast F.val) (L-(q*w:Nat))) :
    ∀i,i<w→Lower one hd (((firstChart one hd).cast F).coeff i) L := by
  obtain ⟨g,bg,_,eq⟩:=sol
  let k:=w/(q-1)
  let P : Poly R:=⟨g,k,bg⟩
  let G:=strictPolynomial one hd w P
  have e : spreadPoly q P=G+F := by apply Subtype.ext;change spread q g=G.val+F.val;rw [strict_series];exact eq
  let E:=Polynomial.evaluate θ
  let E':=Polynomial.evaluate (powK θ q)
  have at0 : E.cast G=0 := by
    change E.cast (powK (lin θ) w*P)=0
    rw [E.mul,E.pow,lin_eval,sub_eq_add_neg,add_neg,pow_zero_base pw,zero_mul]
  have ep:=congrArg E.cast e
  rw [show E.cast (spreadPoly q P)=E'.cast P from spreadPoly_eval (by omega) θ P,E.add,at0,zero,zero_add] at ep
  have z : E'.cast G=0 := by change E'.cast (powK (lin θ) w*P)=0;rw [E'.mul,ep,mul_zero]
  exact nested_coefficients_le one hd hq (k:=k) (by change (q-1)*(w/(q-1))≤w;rw [Nat.mul_comm];exact Nat.div_mul_le_self ..) P F bg eq z L force

theorem nested_of_solved {q w : Nat} (hq : 1<q) (pw : 0<w) (even : q-1∣w)
    (F : Poly R) (sol : Solves one hd q w F.val) (zero : (Polynomial.evaluate θ).cast F=0)
    (L : Int) (force : ChartBound one hd ((dilate (powK θ q)).cast F.val) (L-(q*w:Nat))) :
    ∀i,i<w→Lower one hd (((firstChart one hd).cast F).coeff i) L :=
  have _ := even
  nested_from_gauge one hd hq pw F sol zero L force

open BinaryFactors

private theorem first_window_bound {q B V : Nat} (r : Nat)
    (bound : ∀i,i<r→q*(B*q^i)≤V) :
    let x:=Lift (xpower one hd V);let T:=Lift (powK θ V)
    let y:=Lift (powK θ q)*X 1
    ChartBound one hd (powK x r*window q B T y r) 0 := by
  let x:=Lift (xpower one hd V)
  let T:=Lift (powK θ V)
  let y:=Lift (powK θ q)*X 1
  have xo : ChartBound one hd x (V:Int) := chart_monomial one hd
    (show FractionOrder hd (xpower one hd V) (V:Int) from
      ⟨X V,1,seriesOne one,V,0,(mono_initial one V).ord,one_order one,rfl,by omega⟩) 0
  have to : ChartBound one hd T (-(V:Int)):=chart_monomial one hd (theta_power_order one hd V) 0
  have yo : ChartBound one hd y (-(q:Int)) := by
    have b:=chart_mul one hd (chart_monomial one hd (theta_power_order one hd q) 0) (Reduction.scaleX one hd 1).integral
    simpa only [Int.add_zero] using b
  induction r with
  | zero=>change ChartBound one hd (1*1) 0;rw [mul_one];exact (Reduction.oneR one hd).integral
  | succ r ih=>
    let j:=B*q^r
    have le :=bound r (by omega)
    have yp:=chart_pow one hd yo j
    rw [Int.neg_mul,←Int.natCast_mul] at yp
    have le' : -(V:Int)≤-((q*j:Nat):Int):=by dsimp [j];omega
    have sub:=chart_add one hd to (chart_neg one hd (chart_mono one hd yp le'))
    change ChartBound one hd (T-powK y j) (-(V:Int)) at sub
    have fresh:=chart_mul one hd xo sub
    have both:=chart_mul one hd (ih (fun i il=>bound i (by omega))) fresh
    rw [show (V:Int)+(-(V:Int))=0 by omega,Int.zero_add] at both
    change ChartBound one hd (powK x (r+1)*window q B T y (r+1)) 0
    have balance (a b c d : Series R) : (a*b)*(c*d)=(b*c)*(a*d) := by
      letI : Std.Associative (fun x y:Series R=>x*y):=⟨mul_assoc⟩
      letI : Std.Commutative (fun x y:Series R=>x*y):=⟨mul_comm⟩
      ac_rfl
    rw [powK,window_last,balance];exact both

private theorem first_window {q B : Nat} (hq : 1<q) (r : Nat) :
    let V:=B*q^r;let x:=Lift (xpower one hd V);let T:=Lift (powK θ V);let y:=Lift (powK θ q)*X 1
    ChartBound one hd (powK x (r+1)*window q B T y (r+1)) ((V:Int)-(q*V:Nat)) := by
  let V:=B*q^r
  let x:=Lift (xpower one hd V)
  let T:=Lift (powK θ V)
  let y:=Lift (powK θ q)*X 1
  have lower:=first_window_bound one hd r (B:=B) (V:=V) (fun i il=>by
    have e:=Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega:0<q) (show i+1≤r by omega))
    rw [Nat.pow_succ'] at e;dsimp [V];rwa [Nat.mul_left_comm] at e)
  have xo : ChartBound one hd x (V:Int) := chart_monomial one hd
    (show FractionOrder hd (xpower one hd V) (V:Int) from
      ⟨X V,1,seriesOne one,V,0,(mono_initial one V).ord,one_order one,rfl,by omega⟩) 0
  have yo : ChartBound one hd y (-(q:Int)) := by
    simpa only [Int.add_zero] using chart_mul one hd (chart_monomial one hd (theta_power_order one hd q) 0) (Reduction.scaleX one hd 1).integral
  have yp:=chart_pow one hd yo V
  rw [Int.neg_mul,←Int.natCast_mul] at yp
  have vo : V≤q*V:=Nat.le_mul_of_pos_left _ (by omega)
  have to :=chart_mono one hd (chart_monomial one hd (theta_power_order one hd V) 0)
    (show -((q*V:Nat):Int)≤-(V:Int) by omega)
  have factor:=chart_mul one hd xo (chart_add one hd to (chart_neg one hd yp))
  have all:=chart_mul one hd lower factor
  rw [Int.zero_add] at all
  change ChartBound one hd (powK x (r+1)*window q B T y (r+1)) _
  have balance (a b c d : Series R) : (a*b)*(c*d)=(b*c)*(a*d) := by
    letI : Std.Associative (fun x y:Series R=>x*y):=⟨mul_assoc⟩
    letI : Std.Commutative (fun x y:Series R=>x*y):=⟨mul_comm⟩
    ac_rfl
  rw [powK,window_last,balance];exact all

theorem canonical_first_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (gb : g<B) (r : Nat) (P : Poly R)
    (rep : Represents one hd hq (B*A.elems.length^r-g) (fun n=>cutoff (powerSum A) n (word A.elems.length B g r)) P) :
    let q:=A.elems.length;let V:=B*q^r
    ChartBound one hd ((dilate (powK θ q)).cast P.val) (((V-B:Nat):Int)-(q*(V-g):Nat)) := by
  let q:=A.elems.length
  let V:=B*q^r
  let T:=powK θ V
  let x:=xpower one hd V
  let N:=nodes one hd hq
  let D:=dilate (powK θ q)
  let W:=windowPoly q B T (r+1)
  let H:=strictTermPoly N k g 0
  obtain ⟨c,inv,eq⟩:=canonical_representative one hd A hp size hq hg k bg r P rep
  change P=Polynomial.consts.cast c*(W*H) at eq
  have sc:=(normalized_scalar one hd hq gb r c inv).actual one hd
  have win:=first_window one hd (B:=B) hq r
  have head:=first_strict_part one hd hq k 0 bg
  have all:=chart_mul one hd sc (chart_mul one hd win head)
  have wh : D.cast W.val=window q B (Lift T) (Lift (powK θ q)*X 1) (r+1) := by
    dsimp only [W];rw [window_coeffs,map_window,dilate_lift,dilate_x]
  change ChartBound one hd (Lift (c*powK T (r+1))*(powK (Lift x) (r+1)*
    window q B (Lift T) (Lift (powK θ q)*X 1) (r+1)*D.cast H.val)) _ at all
  rw [←wh] at all
  have sca : powK (Lift T) (r+1)*powK (Lift x) (r+1)=1 := by
    rw [←pow_mul,←constants.mul,show T*x=1 from theta_exponents one hd V,constants.one,pow_one_base]
  have balance (a b c d e : Series R) : (a*b)*(c*d*e)=(b*c)*(a*(d*e)) := by
    letI : Std.Associative (fun x y:Series R=>x*y):=⟨mul_assoc⟩
    letI : Std.Commutative (fun x y:Series R=>x*y):=⟨mul_comm⟩
    ac_rfl
  rw [show Lift (c*powK T (r+1))=Lift c*powK (Lift T) (r+1) by rw [←constants.pow,←constants.mul],
    balance,sca,one_mul] at all
  rw [eq];change ChartBound one hd (D.cast (Lift c*(W.val*H.val))) _
  rw [D.mul,D.mul,dilate_lift]
  have vb : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  have qg : q*g≤B:=by rw [bg,Nat.pow_succ,Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have gv:g≤V:=by omega
  apply chart_mono one hd all
  change ((V-B:Nat):Int)-(q*(V-g):Nat)≤0+((V:Int)-(q*V:Nat)+(-((q-1)*0:Nat)-((B-q*g:Nat):Int)))
  rw [Nat.mul_sub,Int.ofNat_sub vb,Int.ofNat_sub qg,Int.ofNat_sub (Nat.mul_le_mul_left q gv),Nat.mul_zero];omega

private theorem finite_poly_frob (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) :
    Frobenius (Poly R) p := by
  let ch:=scalar_characteristic one hd (characteristic_of_prime_power A one hd hp size)
  let D:=ambient_domain one hd
  refine ⟨hp.1,fun x y=>Subtype.ext ?_⟩
  change Polynomial.incl.cast (powK (x+y) p)=Polynomial.incl.cast (powK x p+powK y p)
  rw [Polynomial.incl.pow,Polynomial.incl.add,
    FieldFrobenius.pow_add_prime hp.1 (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain D),
    Polynomial.incl.add,Polynomial.incl.pow,Polynomial.incl.pow]

/-- Factorization at the actual first node together with its first Taylor
coefficient, stated directly for every representing cutoff polynomial. -/
theorem canonical_first_factor (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (r : Nat) (P : Poly R)
    (rep : Represents one hd hq (B*A.elems.length^r-g) (fun n=>cutoff (powerSum A) n (word A.elems.length B g r)) P) :
    let q:=A.elems.length;let v:=B*q^r
    ∃Q,P=powK (lin θ) v*Q ∧
      (powK θ g-powK θ v)*(Polynomial.evaluate θ).cast Q=powK (-1:R) r := by
  let q:=A.elems.length
  let v:=B*q^r
  let T:=powK θ v
  let N:=nodes one hd hq
  let H:=strictTermPoly N k g 0
  let W:=windowPoly q B T r
  let E:=Polynomial.evaluate θ
  let C:=@Polynomial.consts R _
  obtain ⟨c,inv,eq⟩:=canonical_representative one hd A hp size hq hg k bg r P rep
  let Q:=C.cast c*(W*H)
  have pv : ∃j,v=p^j := by
    obtain ⟨j,gj⟩:=hg
    exact ⟨f*(k+1)+j+f*r,by dsimp [v,q];rw [bg,gj,size,Nat.pow_add p (f*(k+1)+j) (f*r),Nat.pow_add p (f*(k+1)) j,Nat.pow_mul,Nat.pow_mul]⟩
  have bin : C.cast T-powK Polynomial.Z v=powK (lin θ) v := by
    obtain ⟨j,eqv⟩:=pv
    dsimp only [T];rw [eqv,C.pow,lin];simpa only [iterate_power] using (iter_sub (finite_poly_frob one hd A hp size) j (C.cast θ) Polynomial.Z).symm
  have hh : E.cast H=1 := by
    rw [show E.cast H=strictTerm N θ k g 0 from strictTerm_eval ..,zero_special,
      show specialPolynomial N k θ=1 from (specialPolynomial_node N k 0).trans (by change 1*1=1;rw [mul_one]),pow_one_base]
  have wend : windowPoly q B T (r+1)=W*(C.cast T-powK Polynomial.Z v) := window_last .. 
  refine ⟨Q,?_,?_⟩
  · change P=C.cast c*(windowPoly q B T (r+1)*H) at eq;rw [eq,wend,bin]
    dsimp only [Q]
    letI : Std.Associative (fun x y:Poly R=>x*y):=⟨mul_assoc⟩
    letI : Std.Commutative (fun x y:Poly R=>x*y):=⟨mul_comm⟩
    ac_rfl
  · change (powK θ g-T)*E.cast (C.cast c*(W*H))=_
    rw [E.mul,E.mul,hh,mul_one,Polynomial.eval_const,show E.cast W=window q B T θ r from window_eval ..,window_fixed]
    letI : Std.Associative (fun x y:R=>x*y):=⟨mul_assoc⟩
    letI : Std.Commutative (fun x y:R=>x*y):=⟨mul_comm⟩
    rw [show (powK θ g-T)*(c*(powK (-1:R) r*fixedProduct q B T θ r))=
      powK (-1:R) r*(((powK θ g-T)*fixedProduct q B T θ r)*c) by ac_rfl,inv,mul_one]

/-- In Taylor coordinates the first potentially nonzero coefficient of
a product with (θ−y)^v is exactly θ^v times the value of its cofactor. -/
theorem first_factor_value (P Q : Poly R) (v : Nat) (eq : P=powK (lin θ) v*Q) :
    ((firstChart one hd).cast P).coeff v=powK θ v*(Polynomial.evaluate θ).cast Q := by
  let E:=firstChart one hd
  change (E.cast P).coeff v=_
  rw [eq,E.mul,E.pow,first_linear,pow_mul,Xpow,Nat.one_mul,mul_comm (powK (Lift θ) v) (X v),
    mul_assoc,monomial_mul_coeff,if_pos (Nat.le_refl _),Nat.sub_self,one_mul,←constants.pow,lift_coeff,
    first_constant]

theorem chart_head_one (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (j : Nat) : (Polynomial.evaluate θ).cast (headPoly one hd hq j)=1 := by
  rw [head_at];have e:=actual_interpolation one hd A hp size hq 0 j
  change interpolator (nodes one hd hq) θ j=powK (1:R) (j+1)*(incl one hd).cast (powerSum A 0 (j+1)) at e
  rw [pow_one_base,powerSum_zero,(incl one hd).one,one_mul] at e;exact e

private theorem reciprocal_identity {V g : Nat} (gv : g<V) (b : R) (c : K)
    (norm : (powK θ g-powK θ V)*b=(base one hd).cast c) :
    powK θ V*b=(incl one hd).cast (Lift (-c)*reciprocalGap (V-g)) := by
  let T:=powK θ V
  let G:=powK θ g
  let I:=incl one hd
  let gap:=reciprocalGap (K:=K) (V-g)
  let G':=I.cast gap
  let d:=I.cast (1-X (V-g))
  have prod : d*G'=1:=by dsimp only [d,G'];rw [←I.mul,reciprocalGap_unit _ (by omega),I.one]
  have shift : T*I.cast (X (V-g))=G := by
    have e : T=G*powK θ (V-g):=by change powK θ V=powK θ g*powK θ (V-g);rw [←FieldMoments.pow_add,show g+(V-g)=V by omega]
    rw [e,mul_assoc,theta_exponents,mul_one]
  have td : T*d=T-G := by dsimp only [d];rw [map_sub,I.one,mul_sub,mul_one,shift]
  have flipped : T-G= -(G-T) := by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  have rel : T*b*G'*d=T*b := by rw [mul_assoc (T*b),mul_comm G',prod,mul_one]
  letI : Std.Associative (fun x y:R=>x*y):=⟨mul_assoc⟩
  letI : Std.Commutative (fun x y:R=>x*y):=⟨mul_comm⟩
  change T*b=I.cast (Lift (-c)*gap)
  rw [←rel,show T*b*G'*d=(T*d)*b*G' by ac_rfl,td,flipped,neg_mul,norm,I.mul,show I.cast (Lift (-c))= -(base one hd).cast c from (base one hd).neg _]

theorem canonical_head_coefficient (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (hg : ∃j,g=p^j) (k : Nat) (bg : B=A.elems.length^(k+1)*g)
    (gb : g<B) (r j : Nat) (P : Poly R)
    (rep : Represents one hd hq (B*A.elems.length^r-g) (fun n=>cutoff (powerSum A) n (word A.elems.length B g r)) P) :
    let V:=B*A.elems.length^r
    ((firstChart one hd).cast (headPoly one hd hq j*P)).coeff V=
      (incl one hd).cast (Lift (-powK (-1:K) r)*reciprocalGap (V-g)) := by
  let V:=B*A.elems.length^r
  let H:=headPoly one hd hq j
  let E:=Polynomial.evaluate θ
  obtain ⟨Q,fac,norm⟩:=canonical_first_factor one hd A hp size hq hg k bg r P rep
  have ef : H*P=powK (lin θ) V*(H*Q):=by rw [fac,←mul_assoc,mul_comm H,mul_assoc]
  have hc:= first_factor_value one hd (H*P) (H*Q) V ef
  have head : E.cast H=1:=chart_head_one one hd A hp size hq j
  change _=powK θ V*E.cast (H*Q) at hc;rw [E.mul,head,one_mul] at hc
  have BV : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  exact hc.trans (reciprocal_identity one hd (by omega : g<V) (E.cast Q) (powK (-1:K) r)
    (by rw [(base one hd).pow,(base one hd).neg,(base one hd).one];exact norm))

theorem embedded_lower_bound (F : Series K) {n : Nat} (nz : F.coeff n≠0) {v : Int}
    (lo : Lower one hd ((incl one hd).cast F) v) : v≤(n:Int) := by
  have nF:F≠0:=fun z=>nz (congrArg (fun s : Series K=>s.coeff n) z)
  obtain ⟨j,ord⟩:=exists_hasXOrder nF
  have bound : j≤n:=Nat.le_of_not_gt (fun lt=>nz (ord.1 n lt))
  have oo : FractionOrder hd ((incl one hd).cast F) (j:Int):=
    ⟨F,1,seriesOne one,j,0,ord,one_order one,rfl,by omega⟩
  have small:=exact_le_lower one hd oo lo;omega

/-- A lower bound on a difference of two signed reciprocal gaps cannot
exceed the smaller gap. Its coefficient at the smaller gap detects this
directly, regardless of agreement of the constant terms. -/
theorem reciprocal_gap_bound (a b : K) (na : a≠0) (nb : b≠0) {v m n : Nat}
    (pm : 0<m) (pn : 0<n) (mn : m≠n)
    (low : Lower one hd ((incl one hd).cast (Lift a*reciprocalGap m-Lift b*reciprocalGap n)) (v:Int)) :
    v≤min m n := by
  let F:=Lift a*reciprocalGap m-Lift b*reciprocalGap n
  have coeff (t : Nat) : F.coeff t=a*(if m∣t then 1 else 0)-b*(if n∣t then 1 else 0) := by
    change (Lift a*reciprocalGap m).coeff t-(Lift b*reciprocalGap n).coeff t=_
    rw [lift_coeff,lift_coeff];rfl
  by_cases lt:m<n
  · rw [Nat.min_eq_left (Nat.le_of_lt lt)]
    have nz : F.coeff m≠0 := by rw [coeff,if_pos (Nat.dvd_refl _),if_neg (fun d=>Nat.not_le.mpr lt (Nat.le_of_dvd pm d)),mul_one,mul_zero,sub_eq_add_neg,neg_zero,add_zero];exact na
    have :=embedded_lower_bound one hd F nz low;omega
  · have nm:n<m:=by omega
    rw [Nat.min_eq_right (Nat.le_of_lt nm)]
    have nz : F.coeff n≠0 := by
      rw [coeff,if_neg (fun d=>Nat.not_le.mpr nm (Nat.le_of_dvd pn d)),if_pos (Nat.dvd_refl _),mul_zero,mul_one,sub_eq_add_neg,zero_add]
      intro z;exact nb ((negneg b).symm.trans ((congrArg Neg.neg z).trans neg_zero))
    have :=embedded_lower_bound one hd F nz low;omega

theorem head_first_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k : Nat) :
    let q:=A.elems.length
    ChartBound one hd ((dilate (powK θ q)).cast (headPoly one hd hq k).val)
      ((degreeOrder A one hd (k+1) 1:Int)-(q*(k+1):Nat)) := by
  dsimp only
  rw [head_val,chart_dilation]
  have rich:=all_charts one hd A hp size hq 1 k
  have ee : ellDegree A.elems.length 1=A.elems.length := by change A.elems.length^1+0=A.elems.length;simp
  rw [ee] at rich;exact rich

theorem origin_scalar (c : R) : (firstChart one hd).cast (Polynomial.consts.cast c)=Lift c := by
  change (reflectPoly one hd).cast ((scaleMap one hd θ).cast (Polynomial.consts.cast c))=_
  rw [scale_const];exact subst_const .. 

/-- Explicit first-node bound for two actual canonical tails of arbitrary
depth, at a common terminal scale but with different deficits. -/
theorem canonical_nested_bound (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B C g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r s a b : Nat) (bg : B=A.elems.length^(k+1)*g) (ch : C=A.elems.length^(l+1)*h)
    (gb : g<B) (hc : h<C) (ne : g≠h) (scale : B*A.elems.length^r=C*A.elems.length^s)
    (wt : a+1+(B*A.elems.length^r-g)=b+1+(C*A.elems.length^s-h))
    (above : B*A.elems.length^r<a+1+(B*A.elems.length^r-g)) (even : A.elems.length-1∣a+1+(B*A.elems.length^r-g))
    (lam : K) (nz : lam≠0)
    (line : Analytic.Jets.PeriodLine A.elems.length (a+1+(B*A.elems.length^r-g))
      (strictResidual A (a+1) (b+1) (word A.elems.length B g r) (word A.elems.length C h s) lam)) :
    let q:=A.elems.length;let V:=B*q^r
    min (degreeOrder A one hd (a+1) 1+(V-B)) (degreeOrder A one hd (b+1) 1+(V-C))≤min (V-g) (V-h) := by
  let q:=A.elems.length
  let V:=B*q^r
  let U:=word q B g r
  let W:=word q C h s
  let w:=a+1+(V-g)
  let nu:=degreeOrder A one hd
  let L:=min (nu (a+1) 1+(V-B)) (nu (b+1) 1+(V-C))
  let I:=incl one hd
  let z:=(base one hd).cast lam
  obtain ⟨P,rp⟩:=canonical_numerator one hd A hp size hq hg k bg r
  obtain ⟨Q,rq⟩:=canonical_numerator one hd A hp size hq hh l ch s
  let F:=headPoly one hd hq a*P-Polynomial.consts.cast z*(headPoly one hd hq b*Q)
  obtain ⟨gauge,zero⟩:=strict_difference_gauge one hd A hp size hq a b U W lam P Q rp rq wt line
  let D:=dilate (powK θ q)
  have bb:=canonical_first_bound one hd A hp size hq hg k bg gb r P rp
  have cb:=canonical_first_bound one hd A hp size hq hh l ch hc s Q rq
  have aa:=chart_mul one hd (head_first_bound one hd A hp size hq a) bb
  have cc:=chart_mul one hd (head_first_bound one hd A hp size hq b) cb
  let T:=(L:Int)-(q*w:Nat)
  have bd1 : ChartBound one hd (D.cast ((headPoly one hd hq a).val*P.val)) T := by
    rw [D.mul];apply chart_mono one hd aa
    have low:=Nat.min_le_left (nu (a+1) 1+(V-B)) (nu (b+1) 1+(V-C))
    change (L:Int)-(q*(a+1+(V-g)):Nat)≤((nu (a+1) 1:Int)-(q*(a+1):Nat))+(((V-B:Nat):Int)-(q*(V-g):Nat))
    change L≤_ at low;rw [Nat.mul_add];omega
  have bd2 : ChartBound one hd (D.cast ((headPoly one hd hq b).val*Q.val)) T := by
    rw [D.mul];apply chart_mono one hd cc
    have low:=Nat.min_le_right (nu (a+1) 1+(V-B)) (nu (b+1) 1+(V-C))
    change L≤_ at low
    rw [←scale] at wt
    change w=b+1+(V-h) at wt
    change (L:Int)-(q*w:Nat)≤((nu (b+1) 1:Int)-(q*(b+1):Nat))+(((C*q^s-C:Nat):Int)-(q*(C*q^s-h):Nat))
    change B*q^r=C*q^s at scale
    rw [←scale,wt,Nat.mul_add];change (L:Int)-((q*(b+1)+q*(V-h):Nat):Int)≤
      ((nu (b+1) 1:Int)-(q*(b+1):Nat))+(((V-C:Nat):Int)-(q*(V-h):Nat));omega
  have zc:=chart_monomial one hd (constant_order one hd nz) 0
  have wc:=chart_mul one hd zc bd2
  rw [Int.zero_add] at wc
  have forcing : ChartBound one hd (D.cast F.val) T := by
    change ChartBound one hd (D.cast ((headPoly one hd hq a).val*P.val-Lift z*((headPoly one hd hq b).val*Q.val))) _
    rw [map_sub,D.mul (Lift z),show D.cast (Lift z)=Lift z from dilate_lift ..,sub_eq_add_neg];exact chart_add one hd bd1 (chart_neg one hd wc)
  have nested:=nested_of_solved one hd hq (by omega:0<w) even F gauge (zero (by simp [U,word]) (by simp [W,word])) L forcing V above
  have ca:=canonical_head_coefficient one hd A hp size hq hg k bg gb r a P rp
  have cc':=canonical_head_coefficient one hd A hp size hq hh l ch hc s b Q rq
  rw [←scale] at cc'
  let E:=firstChart one hd
  change Lower one hd ((E.cast (headPoly one hd hq a*P-Polynomial.consts.cast z*(headPoly one hd hq b*Q))).coeff V) (L:Int) at nested
  rw [map_sub,E.mul (Polynomial.consts.cast z) _,origin_scalar] at nested
  change Lower one hd ((E.cast (headPoly one hd hq a*P)).coeff V-(Lift z*E.cast (headPoly one hd hq b*Q)).coeff V) _ at nested
  rw [lift_coeff,ca,cc'] at nested
  change Lower one hd (I.cast (Lift (-powK (-1:K) r)*reciprocalGap (V-g)) - I.cast (Lift lam)*I.cast (Lift (-powK (-1:K) s)*reciprocalGap (V-h))) _ at nested
  rw [←I.mul,←map_sub,←mul_assoc (Lift lam),←constants.mul] at nested
  have signNonzero (n : Nat) : -powK (-1:K) n≠0 := by
    have ng {a : K} (na : a≠0) : -a≠0:=fun z=>na ((negneg a).symm.trans ((congrArg Neg.neg z).trans neg_zero))
    apply ng
    induction n with
    | zero=>exact one
    | succ n ih=>exact hd _ _ (ng one) ih
  have vb : B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have vc : C≤V:=by rw [show V=C*q^s from scale];exact Nat.le_mul_of_pos_right C (Nat.pow_pos (by dsimp[q];omega))
  exact reciprocal_gap_bound one hd _ _ (signNonzero r) (hd _ _ nz (signNonzero s)) (by omega:0<V-g) (by omega:0<V-h)
    (show V-g≠V-h by omega) nested

end MZV.ThakurGauss
