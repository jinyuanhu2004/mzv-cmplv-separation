import CarlitzCanonicalHeadBounds
import CarlitzCanonicalRootInfinity

/-! The first-node head polynomials are rational functions of x^(q−1).
Their orders and the complementary forcing determine the congruence of the two heads. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzResidues CarlitzPellarin ValueAlgebra Joint ThakurGauss
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- A fraction with numerator and denominator supported in multiples of e. -/
def GridFraction (e : Nat) (z : Coefficient one dom) : Prop :=
  ∃ a b : Series K, ∃ nb : b≠0, supported e 0 a ∧ supported e 0 b ∧ z=frac dom a b nb

namespace GridFraction
variable {e : Nat} {z w : Coefficient one dom}

theorem embed {a : Series K} (ha : supported e 0 a) : GridFraction one dom e ((incl one dom).cast a) :=
  ⟨a,1,seriesOne one,ha,support_one _,rfl⟩
theorem zero : GridFraction one dom e (0:Coefficient one dom) := embed one dom (fun _ _ => rfl)
theorem unit : GridFraction one dom e (1:Coefficient one dom) := embed one dom (support_one _)

theorem mono {n : Nat} (div : e∣n) : GridFraction one dom e ((incl one dom).cast (X n)) := by
  apply embed;intro m pm
  change (if m=n then (1:K) else 0)=0
  exact if_neg (fun eq => pm ((congrArg (·%e) eq).trans ((Nat.mod_eq_zero_of_dvd div).trans (Nat.zero_mod e).symm)))

theorem mul (ha : GridFraction one dom e z) (hb : GridFraction one dom e w) :
    GridFraction one dom e (z*w) := by
  obtain ⟨a,b,nb,sa,sb,rfl⟩ := ha
  obtain ⟨c,d,nd,sc,sd,rfl⟩ := hb
  exact ⟨a*c,b*d,FieldFrobenius.series_domain dom _ _ nb nd,support_mul sa sc,support_mul sb sd,rfl⟩

theorem add (ha : GridFraction one dom e z) (hb : GridFraction one dom e w) :
    GridFraction one dom e (z+w) := by
  obtain ⟨a,b,nb,sa,sb,rfl⟩ := ha
  obtain ⟨c,d,nd,sc,sd,rfl⟩ := hb
  exact ⟨a*d+c*b,b*d,FieldFrobenius.series_domain dom _ _ nb nd,
    support_add (support_mul sa sd) (support_mul sc sb),support_mul sb sd,rfl⟩

theorem neg (ha : GridFraction one dom e z) : GridFraction one dom e (-z) := by
  obtain ⟨a,b,nb,sa,sb,rfl⟩ := ha
  refine ⟨-a,b,nb,?_,sb,rfl⟩
  intro i hi;change -a.coeff i=0;rw [sa i hi,neg_zero]

theorem sub (ha : GridFraction one dom e z) (hb : GridFraction one dom e w) :
    GridFraction one dom e (z-w) := by rw [sub_eq_add_neg];exact add one dom ha (neg one dom hb)

theorem inv (ha : GridFraction one dom e z) (prod : z*w=1) : GridFraction one dom e w := by
  obtain ⟨a,b,nb,sa,sb,rfl⟩ := ha
  have na : a≠0 := by
    intro az;rw [(frac_zero_iff one dom _ _ nb).mpr az,show ValueAlgebra.embed (K:=K) one dom 0=(0:Coefficient one dom) from rfl,zero_mul] at prod
    exact fracOrder_nonzero one dom (fracOrder_one one dom) prod.symm
  let u : Coefficient one dom := frac dom b a na
  let v : Coefficient one dom := frac dom a b nb
  change v*w=1 at prod
  have invu : v*u=(1:Coefficient one dom) := by
    apply Quotient.sound;change (a*b)*1=(1:Series K)*(b*a);rw [mul_one,one_mul,mul_comm]
  refine ⟨b,a,na,sb,sa,?_⟩
  change w=u
  calc
    w = (v*u)*w := by rw [invu,one_mul]
    _ = (v*w)*u := by rw [mul_assoc,mul_comm u w,←mul_assoc]
    _ = u := by rw [prod,one_mul]

theorem pow (ha : GridFraction one dom e z) (n : Nat) : GridFraction one dom e (powK z n) := by
  induction n with
  | zero => exact unit one dom
  | succ n ih => exact mul one dom ha ih

theorem sum (a : Nat → Coefficient one dom) (n : Nat) (ha : ∀ i,i<n → GridFraction one dom e (a i)) :
    GridFraction one dom e (degreeSum a n) := by
  induction n with
  | zero => exact zero one dom
  | succ n ih => exact add one dom (ih (fun i h => ha i (by omega))) (ha n (by omega))

theorem theta {n : Nat} (div : e∣n) : GridFraction one dom e (powK (CarlitzInterpolationAmbient.theta one dom) n) :=
  inv one dom (mono one dom div) ((mul_comm _ _).trans (theta_exponents one dom n))

theorem order_neg {n : Nat} (hz : GridFraction one dom e z) (ord : FractionOrder dom z (-(n:Int))) : e∣n := by
  obtain ⟨a,b,nb,sa,sb,rfl⟩ := hz
  have na : a≠0 := fun h => fracOrder_nonzero one dom ord ((frac_zero_iff one dom _ _ nb).mpr h)
  obtain ⟨i,oi⟩ := exists_hasXOrder na
  obtain ⟨j,oj⟩ := exists_hasXOrder nb
  have v := order_unique ord (show FractionOrder dom (frac dom a b nb) ((i:Int)-(j:Int)) from
    ⟨a,b,nb,i,j,oi,oj,rfl,rfl⟩)
  have div (r : Nat) (a : Series K) (h : supported e 0 a) (ord : HasXOrder a r) : e∣r := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases congr : r%e=0
    · exact congr
    · exact False.elim (ord.2 (h r (by simpa only [Nat.zero_mod] using congr)))
  have diff : n=j-i := by omega
  exact diff ▸ Nat.dvd_sub (div _ _ sb oj) (div _ _ sa oi)
end GridFraction


theorem first_bracket_grid {q : Nat} (hq : 1<q) :
    GridFraction one dom (q-1) (powK (bracket q (theta one dom) 1) (q-1)) := by
  let θ := theta one dom
  let I := incl one dom
  have qr : powK θ q=θ*powK θ (q-1) := by
    change powK θ q=powK θ ((q-1)+1);congr 1;omega
  have shift : powK θ q*I.cast (X (q-1))=θ := by rw [qr,mul_assoc,theta_exponents,mul_one]
  have factor : bracket q θ 1=powK θ q*(1-I.cast (X (q-1))) := by
    change powK θ q-θ=_;rw [mul_sub,mul_one,shift]
  change GridFraction one dom (q-1) (powK (bracket q θ 1) (q-1))
  rw [factor,pow_mul,pow_iters]
  exact GridFraction.mul one dom (GridFraction.theta one dom (Nat.dvd_mul_left _ _))
    (GridFraction.pow one dom (GridFraction.sub one dom (GridFraction.unit one dom)
      (GridFraction.mono one dom (Nat.dvd_refl _))) _)

theorem g_first_grid (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (i : Nat) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
    GridFraction one dom (q-1) (g N (powK θ q) i) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let F := (ambient_frobenius one dom A hp size hq).1
  let b := bracket q θ 1
  change GridFraction one dom (q-1) (g N (iterate q N.t 1) i)
  cases i with
  | zero =>
    change GridFraction one dom (q-1) (1*1);rw [one_mul];exact GridFraction.unit one dom
  | succ i =>
    rw [g_node F]
    cases i with
    | zero =>
      have v : b*N.inv 0=1 := N.unit 0
      change GridFraction one dom (q-1) (((N.inv 0*powK 1 q)*powK 1 q)*powK (-b*1) q)
      rw [pow_one_base,mul_one,mul_one,mul_one,pow_neg F,mul_neg]
      have qr : powK b q=b*powK b (q-1) := by
        change powK b q=powK b ((q-1)+1);congr 1;dsimp [q];omega
      rw [qr,←mul_assoc,mul_comm (N.inv 0) b,v,one_mul]
      exact GridFraction.neg one dom (first_bracket_grid one dom hq)
    | succ i =>
      rw [coeff,if_neg (by omega : ¬i+1+1≤1),zero_mul]
      exact GridFraction.zero one dom

theorem head_first_grid (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (j : Nat) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
    GridFraction one dom (q-1) (interpolator N (powK θ q) j) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  change GridFraction one dom (q-1) (interpolator N (powK θ q) j)
  induction j using Nat.strongRecOn with
  | ind k ih =>
    rw [interpolator]
    split
    · exact GridFraction.unit one dom
    · apply GridFraction.sum;intro i _
      split
      · rename_i h
        exact GridFraction.mul one dom (g_first_grid one dom A hp size hq i) (ih _ (by omega))
      · exact GridFraction.zero one dom

theorem strict_first_grid (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g : Nat} (gb : g<B) (hg : ∃ d,g=p^d) (k j : Nat)
    (bg : B=A.elems.length^(k+1)*g) :
    let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
    GridFraction one dom (q-1) (strictTerm N (powK θ q) k g j) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let y := powK θ q
  have cal := actual_interpolation one dom A hp size hq 1 (B-g-1)
  change interpolator N y (B-g-1)=_ at cal
  rw [show B-g-1+1=B-g by omega] at cal
  have spec := normalized_polynomial one dom A hp size hq hg k 1
  rw [←bg] at spec
  change powK (ell N 1) (B-g)*(incl one dom).cast (powerSum A 1 (B-g))=powK (specialPolynomial N k y) g at spec
  change GridFraction one dom (q-1) (interpolator N y j*powK (specialPolynomial N k y) g)
  rw [←spec,←cal]
  exact GridFraction.mul one dom (head_first_grid one dom A hp size hq _) (head_first_grid one dom A hp size hq _)


theorem power_gap_div {q : Nat} (hq : 1<q) (n d : Nat) : q-1∣q^n*d-d := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := q^n*d
    have da : d≤a := by apply Nat.le_mul_of_pos_left;exact Nat.pow_pos (by omega)
    have expand : q^(n+1)*d=a+(q-1)*a := by
      rw [Nat.pow_succ,Nat.mul_comm (q^n) q,Nat.mul_assoc]
      change q*a=a+(q-1)*a
      calc
        q*a = ((q-1)+1)*a := by congr 1;omega
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [expand,show a+(q-1)*a-d=(a-d)+(q-1)*a by omega]
    exact Nat.dvd_add ih (Nat.dvd_mul_right _ _)

theorem scaled_inverse_grid {q g V : Nat} (lt : g<V) (dv : q-1∣V-g) (c : Coefficient one dom)
    (inv : (powK (theta one dom) g-powK (theta one dom) V)*c=1) :
    GridFraction one dom (q-1) (powK (theta one dom) V*c) := by
  let I := incl one dom
  let θ := theta one dom
  let S := reciprocalGap (K:=K) (V-g)
  have h : GridFraction one dom (q-1) (I.cast S) := by
    apply GridFraction.embed;intro i hi
    change (if V-g∣i then (1:K) else 0)=0
    exact if_neg (fun di => hi ((Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv di)).trans (Nat.zero_mod _).symm))
  have sign : powK (-1:Coefficient one dom) (1+1)=1 := by
    change (-1:Coefficient one dom)*((-1)*1)=1;rw [mul_one,neg_mul,mul_neg,mul_one,negneg]
  have norm := normalized_root one dom lt 1 c (inv.trans sign.symm)
  rw [sign,neg_mul,one_mul,neg_mul] at norm
  change -(powK θ V*c)=I.cast S at norm
  rw [show powK θ V*c= -(I.cast S) by rw [←norm,negneg]]
  exact GridFraction.neg one dom h
theorem strict_head_congruences (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h s V m t : Nat} (hg : ∃ d,g=p^d) (hh : ∃ d,h=p^d) (r : Nat) (vbase : V=A.elems.length^r*B) (bs : B=A.elems.length*s) (BV : 2*B≤V)
    (gh : g<h) (hb : h<B) (k l j i : Nat) (bg : B=A.elems.length^(k+1)*g) (bh : B=A.elems.length^(l+1)*h)
    (head : j+1=t+g) (head' : i+1=t+h) (lam : K) (nz : lam≠0) (c e : Coefficient one dom)
    (cinv : (powK (theta one dom) g-powK (theta one dom) V)*c=1)
    (einv : (powK (theta one dom) h-powK (theta one dom) V)*e=1) (pt : 0<t)
    (budget : (A.elems.length-1)*m≤s+t) (F : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      spread q F=nodeFactor s (powK θ V)*(powK (nodeFactor 1 θ) t*F)+
        (strictForcing N c ((base one dom).cast lam*e) k l g h j i).val) :
    (A.elems.length-1)∣(j+1) ∧ (A.elems.length-1)∣(i+1) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let y := powK θ q
  let T := powK θ V
  let U := strictTerm N y k g j
  let W := strictTerm N y l h i
  obtain ⟨_,ord⟩ := first_difference one dom A hp size hq bs BV gh hb k l j i bg bh head head' lam nz c e cinv einv pt budget F bd gauge
  have dv0 : q-1∣V-B := vbase ▸ power_gap_div hq r B
  have dg0 : q-1∣B-g := bg ▸ power_gap_div hq (k+1) g
  have dh0 : q-1∣B-h := bh ▸ power_gap_div hq (l+1) h
  have dg : q-1∣V-g := (show V-B+(B-g)=V-g by omega) ▸ Nat.dvd_add dv0 dg0
  have dh : q-1∣V-h := (show V-B+(B-h)=V-h by omega) ▸ Nat.dvd_add dv0 dh0
  have cgrid := scaled_inverse_grid one dom (by omega : g<V) dg c cinv
  have egrid := scaled_inverse_grid one dom (by omega : h<V) dh e einv
  have Ugrid := strict_first_grid one dom A hp size hq (by omega : g<B) hg k j bg
  have Wgrid := strict_first_grid one dom A hp size hq hb hh l i bh
  have all : GridFraction one dom (q-1) (T*(c*U-e*W)) := by
    rw [mul_sub,←mul_assoc,←mul_assoc]
    exact GridFraction.sub one dom (GridFraction.mul one dom cgrid Ugrid) (GridFraction.mul one dom egrid Wgrid)
  change FractionOrder dom (c*U-e*W) ((V:Int)-h-(q*t:Nat)) at ord
  have prod := fracOrder_mul one dom (theta_power_order one dom V) ord
  have eq : -(V:Int)+((V:Int)-h-(q*t:Nat))= -((h+q*t:Nat):Int) := by omega
  have total := GridFraction.order_neg one dom all (eq ▸ prod)
  have qt : q*t=t+(q-1)*t := by
    calc
      q*t = ((q-1)+1)*t := by congr 1;dsimp [q];omega
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have bx : q-1∣t+h := by
    rw [qt,show h+(t+(q-1)*t)=t+h+(q-1)*t by omega] at total
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr total
  have ghdiv : q-1∣h-g := (show (V-g)-(V-h)=h-g by omega) ▸ Nat.dvd_sub dg dh
  have ax : q-1∣t+g := (show (t+h)-(h-g)=t+g by omega) ▸ Nat.dvd_sub bx ghdiv
  exact ⟨head ▸ ax,head' ▸ bx⟩

end MZV.CarlitzCanonical
