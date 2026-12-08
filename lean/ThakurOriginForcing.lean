import ThakurOriginGauge
import ThakurCanonicalOrigin
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R :=ambientRing one hd

private theorem spread_cost {q k : Nat} (hq : 1<q) (g : Series R) (bd : Bounded g k)
    {v : Int} (ord : ChartBound one hd ((dilate θ).cast g) v) :
    ChartBound one hd ((dilate θ).cast (spread q g)) (v-((q-1)*k:Nat)) := by
  intro i
  change Lower one hd (powK θ i*(if i%q=0 then g.coeff (i/q) else 0)) _
  by_cases dv : i%q=0
  · rw [if_pos dv]
    let j:=i/q
    by_cases ok : j≤k
    · have ij : i=(q-1)*j+j := by rw [←Nat.succ_mul,show (q-1).succ=q by omega];dsimp only [j];have:=Nat.mod_add_div i q;omega
      have u:=theta_power_order one hd ((q-1)*j)
      have z:=(show Lower one hd (powK θ ((q-1)*j)) _ from Or.inr ⟨_,u,Int.le_refl _⟩).mul one hd (ord j)
      change Lower one hd (powK θ i*g.coeff j) _
      rw [ij,FieldMoments.pow_add,mul_assoc]
      apply z.mono one hd
      have :=Nat.mul_le_mul_left (q-1) ok;omega
    · rw [bd (i/q) (by change k<j;omega),mul_zero];exact Or.inl rfl
  · rw [if_neg dv,mul_zero];exact Or.inl rfl

private theorem origin_subcritical {q w k : Nat} (hq : 1<q) (wk : (q-1)*k<w) (g F : Poly R)
    (bg : Bounded g.val k) (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (bd : ChartBound one hd ((dilate θ).cast F.val) 0) :
    AgreeAt one hd ((firstChart one hd).cast (strictPolynomial one hd w g)) (-((firstChart one hd).cast F)) 0 := by
  let D:=dilate θ
  let G:=strictPolynomial one hd w g
  have id : D.cast (spread q g.val)=D.cast G.val+D.cast F.val := by
    rw [eq,D.add,strict_series]
  have gO : ChartBound one hd (D.cast g.val) (w:Int) := by
    by_cases z:D.cast g.val=0
    · rw [z];exact fun _=>Or.inl rfl
    · obtain ⟨v,gv⟩:=least_chart_exists one hd (F:=D.cast g.val)
        (m:=k) (fun i hi=>by change powK θ i*g.val.coeff i=0;rw [bg i hi,mul_zero]) z
      apply chart_mono one hd gv.bound
      by_cases ok : (w:Int)≤v
      · exact ok
      · have hsp:=spread_cost one hd hq g.val bg gv.bound
        have hD : ChartBound one hd (D.cast G.val) (v-w+1) := by
          have bound:=chart_add one hd (chart_mono one hd hsp (show v-w+1≤v-((q-1)*k:Nat) by omega))
            (chart_neg one hd (chart_mono one hd bd (show v-w+1≤0 by omega)))
          change ChartBound one hd (D.cast (spread q g.val)+ -D.cast F.val) _ at bound
          rw [id,add_assoc,add_neg,add_zero] at bound;exact bound
        have pθ : powK θ 1=θ:=by rw [powK,powK,mul_one]
        have src : LeastChart one hd ((dilate (powK θ 1)).cast g.val) v:=by rw [pθ];exact gv
        have gl:=least_strict_chart_pos one hd (w:=w) (by decide:0<1) src
        rw [pθ,Nat.one_mul,←strict_series one hd w g] at gl
        obtain ⟨j,exactj⟩:=gl.attained
        have impossible:=exact_le_lower one hd exactj (hD j);omega
  have small:=chart_mono one hd (spread_cost one hd hq g.val bg gO) (show 1≤(w:Int)-((q-1)*k:Nat) by omega)
  let P:=scaledPoly one hd θ G
  let Q:=scaledPoly one hd θ F
  have close : AgreeAt one hd P.val (-Q).val 0 := by
    change ChartBound one hd (D.cast G.val- -D.cast F.val) 1
    rw [sub_eq_add_neg,negneg,←id];exact small
  have final:=reflection_agrees one hd P (-Q) close
  rw [(reflectPoly one hd).neg] at final;exact final

/-- Origin divisibility of the first-chart forcing for all positive
weights, including weights outside the Eulerian congruence class. -/
theorem origin_forcing_small {q w : Nat} (hq : 1<q) (pw : 0<w) (F : Poly R)
    (gauge : OrdinaryGauge.Solves one hd q w F.val)
    (bd : ChartBound one hd ((dilate θ).cast F.val) 0) (zero : (Polynomial.evaluate θ).cast F=0) :
    ∀i,i<w→Lower one hd (((firstChart one hd).cast F).coeff i) 1 := by
  obtain ⟨g,bg,_,eq⟩:=gauge
  let k:=w/(q-1)
  let P : Poly R:=⟨g,k,bg⟩
  have close : AgreeAt one hd ((firstChart one hd).cast (strictPolynomial one hd w P))
      (-((firstChart one hd).cast F)) 0 := by
    by_cases wk:w=(q-1)*k
    · exact (origin_gauge one hd hq pw wk P F bg eq bd).2 zero
    · have le : (q-1)*k≤w:=by rw [Nat.mul_comm];exact Nat.div_mul_le_self .. 
      exact origin_subcritical one hd hq (by omega:(q-1)*k<w) P F bg eq bd
  intro i lt
  have z:=close i
  change Lower one hd (((firstChart one hd).cast (strictPolynomial one hd w P)).coeff i- -(((firstChart one hd).cast F).coeff i)) 1 at z
  rwa [first_strict_vanish one hd P i lt,sub_eq_add_neg,negneg,zero_add] at z

open OrdinaryGauge WordCuts

private theorem head_term_data (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (k : Nat) {t : Nat} (S : Nat→Series K) (P : Poly R)
    (rep : Represents one hd hq t S P) :
    let q:=A.elems.length;let w:=k+1+t;let F:=headPoly one hd hq k*P
    ∃b,Bounded F.val b ∧ rationalCoefficients one hd F.val ∧ (q-1)*b<q*w ∧
      ∀n,(Polynomial.evaluate (iterate q θ n)).cast F=
        powK (ell (nodes one hd hq) n) w*(incl one hd).cast (powerSum A n (k+1)*S n) := by
  let q:=A.elems.length
  refine ⟨q*k/(q-1)+q*t/(q-1),?_,?_,?_,?_⟩
  · apply Analytic.bounded_mul _ rep.1;rw [head_val];exact interpolator_bounded hq _ k
  · apply (coefficients_closed one hd).mul _ rep.2.1;rw [head_val];exact interp_rational one hd hq k
  · have le (m : Nat) : (q-1)*(q*m/(q-1))≤q*m := by rw [Nat.mul_comm];exact Nat.div_mul_le_self ..
    change (q-1)*(q*k/(q-1)+q*t/(q-1))<q*(k+1+t)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_succ];have:=le k;have:=le t;change 1<q at hq;omega
  · intro n
    let E:=Polynomial.evaluate (iterate q θ n)
    let I:=incl one hd
    let L:=ell (nodes one hd hq) n
    change E.cast (headPoly one hd hq k*P)=_
    rw [E.mul,head_at,actual_interpolation one hd A hp size hq,rep.2.2,FieldMoments.pow_add (m:=k+1),I.mul]
    letI : Std.Associative (fun a b:R=>a*b):=⟨mul_assoc⟩
    letI : Std.Commutative (fun a b:R=>a*b):=⟨mul_comm⟩
    have four (a b c d : R) : (a*b)*(c*d)=(a*c)*(b*d) := by ac_rfl
    exact four _ _ _ _

/-- The difference of represented Thakur head-times-tail summands has a
bounded rational gauge as soon as the strict residual lies on its period line. -/
theorem strict_difference_with_nodes (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (j i : Nat) {t u : Nat} (U V : Word) (c : K) (P Q : Poly R)
    (rp : Represents one hd hq t (fun n=>cutoff (powerSum A) n U) P)
    (rq : Represents one hd hq u (fun n=>cutoff (powerSum A) n V) Q)
    (wt : j+1+t=i+1+u)
    (per : Analytic.Jets.PeriodLine A.elems.length (j+1+t) (strictResidual A (j+1) (i+1) U V c)) :
    let F:=headPoly one hd hq j*P-Polynomial.consts.cast ((base one hd).cast c)*(headPoly one hd hq i*Q)
    Solves one hd A.elems.length (j+1+t) F.val ∧
    ∀n,(Polynomial.evaluate (iterate A.elems.length θ n)).cast F=
      powK (ell (nodes one hd hq) n) (j+1+t)*(incl one hd).cast
        (powerSum A n (j+1)*cutoff (powerSum A) n U-Lift c*(powerSum A n (i+1)*cutoff (powerSum A) n V)) := by
  let q:=A.elems.length
  let F:=headPoly one hd hq j*P
  let G:=headPoly one hd hq i*Q
  let z:=(base one hd).cast c
  let W:=F-Polynomial.consts.cast z*G
  let Xn:=fun n=>powerSum A n (j+1)*cutoff (powerSum A) n U-Lift c*(powerSum A n (i+1)*cutoff (powerSum A) n V)
  obtain ⟨b,bF,rF,cF,nF⟩:=head_term_data one hd A hp size hq j _ P rp
  obtain ⟨d,bG,rG,cG,nG⟩:=head_term_data one hd A hp size hq i _ Q rq
  have bound : Bounded W.val (max b d) := by
    intro l lt;change F.val.coeff l-(Lift z*G.val).coeff l=0
    rw [lift_coeff,bF _ (Nat.lt_of_le_of_lt (Nat.le_max_left ..) lt),bG _ (Nat.lt_of_le_of_lt (Nat.le_max_right ..) lt),
      mul_zero,sub_eq_add_neg,add_neg]
  have rz : IsRational hd z := embedded_rational one hd (show ValueAlgebra.Polynomial (Lift c) from ⟨0,fun l hi=>if_neg (by omega)⟩)
  have rat := (coefficients_closed one hd).sub rF ((coefficients_closed one hd).mul (lift_rational one hd rz) rG)
  have cost : (q-1)*max b d<q*(j+1+t) := by
    rcases Nat.le_total b d with e|e
    · rw [Nat.max_eq_right e,wt];exact cG
    · rw [Nat.max_eq_left e];exact cF
  have node (n : Nat) : (Polynomial.evaluate (iterate q θ n)).cast W=
      powK (ell (nodes one hd hq) n) (j+1+t)*(incl one hd).cast (Xn n) := by
    let E:=Polynomial.evaluate (iterate q θ n)
    let I:=incl one hd
    change E.cast (F-Polynomial.consts.cast z*G)=_*I.cast (_-_*_)
    rw [map_sub,E.mul (Polynomial.consts.cast z) G,show E.cast (Polynomial.consts.cast z)=z from Polynomial.eval_const ..,show E.cast F=_ from nF n,show E.cast G=_ from nG n,map_sub,I.mul (Lift c),mul_sub,wt]
    congr 1
    change z*(_*_) = _*(z*_)
    rw [←mul_assoc,mul_comm z _,mul_assoc]
  refine ⟨ordinary_of_normalized one hd A hp size hq (by omega:0<j+1+t) W bound rat cost Xn _
    node (strict_diff_limit A _ _ (by omega) (by omega) _ _ _) per,node⟩

theorem strict_difference_gauge (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (j i : Nat) {t u : Nat} (U V : Word) (c : K) (P Q : Poly R)
    (rp : Represents one hd hq t (fun n=>cutoff (powerSum A) n U) P)
    (rq : Represents one hd hq u (fun n=>cutoff (powerSum A) n V) Q)
    (wt : j+1+t=i+1+u)
    (per : Analytic.Jets.PeriodLine A.elems.length (j+1+t) (strictResidual A (j+1) (i+1) U V c)) :
    let F:=headPoly one hd hq j*P-Polynomial.consts.cast ((base one hd).cast c)*(headPoly one hd hq i*Q)
    Solves one hd A.elems.length (j+1+t) F.val ∧
    (U≠[] → V≠[] → (Polynomial.evaluate θ).cast F=0) := by
  let Xn:=fun n=>powerSum A n (j+1)*cutoff (powerSum A) n U-Lift c*(powerSum A n (i+1)*cutoff (powerSum A) n V)
  obtain ⟨sol,node⟩:=strict_difference_with_nodes one hd A hp size hq j i U V c P Q rp rq wt per
  refine ⟨sol,?_⟩
  intro nu nv
  have e:=node 0
  have z0 (a:Nat) (I:Word) (ni:I≠[]) : powerSum A 0 a*cutoff (powerSum A) 0 I=0 := by
    cases I with
    | nil=>exact False.elim (ni rfl)
    | cons h I=>exact mul_zero _
  have x0 : Xn 0=0 := by dsimp only [Xn];rw [z0 _ _ nu,z0 _ _ nv,mul_zero,sub_eq_add_neg,add_neg]
  change _=powK _ _*(incl one hd).cast (Xn 0) at e
  rw [x0,(incl one hd).zero,mul_zero] at e;exact e

private theorem coeff_const {T : Type v} [CutoffRing T] {L : Type w} [CutoffRing L] (f : ScalarMap T L) (a : T) :
    (coefficientMap f).cast (Polynomial.consts.cast a)=Polynomial.consts.cast (f.cast a) := Subtype.ext (BaseChange.mono f 0 a)

theorem coeff_lin {T : Type v} [CutoffRing T] {L : Type w} [CutoffRing L] (f : ScalarMap T L) (a : T) :
    (coefficientMap f).cast (lin a)=lin (f.cast a) := by
  rw [lin,map_sub,coeff_const,coefficientMap_Z];rfl

private theorem root_mapped {T : Type v} [CutoffRing T] {L : Type w} [CutoffRing L] (f : ScalarMap T L)
    (P : Poly T) (n : Nat) (h : HasRoot P 1 n) : HasRoot ((coefficientMap f).cast P) 1 n := by
  obtain ⟨Q,rfl⟩:=h
  exact ⟨_,by rw [(coefficientMap f).mul,(coefficientMap f).pow,coeff_lin,f.one]⟩

private theorem eval_mapped_one {T : Type v} [CutoffRing T] {L : Type w} [CutoffRing L] (f : ScalarMap T L) (P : Poly T) :
    (Polynomial.evaluate (1:L)).cast ((coefficientMap f).cast P)=f.cast ((Polynomial.evaluate (1:T)).cast P) := by
  apply poly_maps_equal (comp (Polynomial.evaluate (1:L)) (coefficientMap f)) (comp f (Polynomial.evaluate (1:T)))
  · intro a;change (Polynomial.evaluate (1:L)).cast ((coefficientMap f).cast (Polynomial.consts.cast a))=f.cast ((Polynomial.evaluate (1:T)).cast (Polynomial.consts.cast a))
    rw [coeff_const,Polynomial.eval_const,Polynomial.eval_const]
  · change (Polynomial.evaluate (1:L)).cast ((coefficientMap f).cast Polynomial.Z)=f.cast ((Polynomial.evaluate (1:T)).cast Polynomial.Z)
    rw [coefficientMap_Z,Polynomial.eval_Z,Polynomial.eval_Z,f.one]

theorem reflect_lin : (reflectPoly one hd).cast (lin (1:R))=X 1 := by
  let E:=reflectPoly one hd
  change E.cast (Polynomial.consts.cast 1-Polynomial.Z)=_
  rw [map_sub,show E.cast (Polynomial.consts.cast (1:R))=1 from (subst_const ..).trans constants.one,
    show E.cast Polynomial.Z=1-X 1 from subst_Z ..]
  have minus (x y : Series R) : -(x-y)=y-x := by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  rw [sub_eq_add_neg,minus,add_comm,sub_plus]

/-- Lift the coefficientwise origin estimate back to honest polynomial
divisibility over the finite constant field, and hence over its ambient field. -/
theorem forcing_root {q w : Nat} (hq : 1<q) (pw : 0<w) (F : Poly R) (M : Poly K)
    (gauge : Solves one hd q w F.val) (zero : (Polynomial.evaluate θ).cast F=0)
    (red : Reduction one hd ((dilate θ).cast F.val) ((coefficientMap (base one hd)).cast M).val) :
    HasRoot ((coefficientMap (base one hd)).cast M) 1 w := by
  let B:=base one hd
  let D:=coefficientMap B
  let E:=reflectPoly one hd
  let G:=scaledPoly one hd θ F
  have small:=origin_forcing_small one hd hq pw F gauge (red.actual one hd) zero
  have close:=reflection_agrees one hd G (D.cast M) red.same
  apply root_mapped
  by_cases mz : M=0
  · exact ⟨0,by rw [mz,mul_zero]⟩
  obtain ⟨m,U,mu,un⟩:=exists_root_order (1:K) M mz
  by_cases low : w≤m
  · exact root_lower (show HasRoot M 1 m from ⟨U,mu⟩) low
  · have atM:=close m
    have atF:=small m (by omega)
    change Lower one hd ((E.cast G).coeff m-(E.cast (D.cast M)).coeff m) 1 at atM
    change Lower one hd ((E.cast G).coeff m) 1 at atF
    have smallM:= (atM.neg one hd).add one hd atF
    have swap (a b : R) : -(a-b)+a=b := by
      have r : -(a-b)=b-a:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
      rw [r,sub_plus]
    rw [swap] at smallM
    have mval : (E.cast (D.cast M)).coeff m=B.cast ((Polynomial.evaluate (1:K)).cast U) := by
      rw [mu,D.mul,D.pow,coeff_lin,B.one,E.mul,E.pow,reflect_lin,Xpow,Nat.one_mul,monomial_mul_coeff,
        if_pos (Nat.le_refl _),Nat.sub_self,one_mul,reflect_constant,eval_mapped_one]
    rw [mval] at smallM
    have exactM:=constant_order one hd un
    have absurd:=exact_le_lower one hd exactM smallM;omega

end MZV.ThakurGauss


