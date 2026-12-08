import CarlitzCanonicalHead

namespace MZV.CarlitzCanonical
open CarlitzPellarin CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient ValueAlgebra Joint

def suffix (q B : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => (q*B-B)::suffix q (q*B) r

def word (q B g r : Nat) := (B-g)::suffix q B r

def window {R : Type u} [CutoffRing R] (q B : Nat) (T y : R) : Nat → R
  | 0 => 1
  | r+1 => (T-powK y B)*window q (q*B) T y r

def fixedProduct {R : Type u} [CutoffRing R] (q B : Nat) (T t : R) : Nat → R
  | 0 => 1
  | r+1 => (powK t B-T)*fixedProduct q (q*B) T t r

private theorem window_snoc {R : Type u} [CutoffRing R] (q B : Nat) (T y : R) (r : Nat) :
    window q B T y (r+1)=window q B T y r*(T-powK y (B*q^r)) := by
  induction r generalizing B with
  | zero => simp only [window,Nat.pow_zero,Nat.mul_one,mul_one,one_mul]
  | succ r ih =>
    change (T-powK y B)*window q (q*B) T y (r+1)=((T-powK y B)*window q (q*B) T y r)*_
    rw [ih,mul_assoc,Nat.pow_succ,show q*B*q^r=B*(q^r*q) by ac_rfl]

private theorem window_shift {R : Type u} [CutoffRing R] (q B : Nat) (T y : R) (r : Nat) :
    window q B T (powK y q) r=window q (q*B) T y r := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih => simp only [window,pow_iters,ih]

variable {K : Type u} [CutoffRing K]
section Ambient
variable (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

private theorem scale_closed {p f q B : Nat} (eq : q=p^f) (hb : ∃ j,B=p^j) (r : Nat) :
    ∃ i,B*q^r=p^i := by
  obtain ⟨j,rfl⟩ := hb
  exact ⟨j+f*r,by rw [eq,Nat.pow_add,Nat.pow_mul]⟩

private theorem transfer (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g r : Nat} (hb : ∃ j,B=p^j) (hg : ∃ j,g=p^j)
    (ratio : ∃ k,B=A.elems.length^k*g) (bg : g≤B)
    (tail : ∀ n, let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r);
      fixedProduct q B T t r*powK (ell (nodes one dom hq) n) (B*q^r-B)*
        (incl one dom).cast (cutoff (powerSum A) n (suffix q B r)) =
      window q (q*B) T (iterate q t n) r) (n : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r);
    (powK t g-T)*fixedProduct q B T t r*powK (ell (nodes one dom hq) n) (B*q^r-g)*
      (incl one dom).cast (cutoff (powerSum A) n (word q B g r)) =
    window q B T (iterate q t n) (r+1)*normalized one dom A hq n (B-g) := by
  let q := A.elems.length
  let t := theta one dom
  let V := B*q^r
  let T := powK t V
  let z := powK t g
  let d := fixedProduct q B T t r
  let I := incl one dom
  let N := nodes one dom hq
  let C := (z-T)*d
  let H (i : Nat) := normalized one dom A hq i (B-g)
  let y (i : Nat) := iterate q t i
  let U (i : Nat) := I.cast (cutoff (powerSum A) i (word q B g r))
  let J (i : Nat) := I.cast (cutoff (powerSum A) i (suffix q B r))
  let S (i : Nat) := I.cast (powerSum A i (B-g))
  let L := ell N
  have vb : B≤V := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<q))
  letI : Std.Associative (fun x y : Coefficient one dom => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one dom => x*y) := ⟨mul_comm⟩
  change C*powK (L n) (V-g)*U n=window q B T (y n) (r+1)*H n
  induction n with
  | zero =>
    have u0 : U 0=0 := I.zero
    rw [u0,mul_zero,window_snoc]
    have yt : y 0=t := rfl
    rw [yt,show powK t (B*q^r)=T from rfl,sub_eq_add_neg,add_neg,mul_zero,zero_mul]
  | succ n ih =>
    let b := -bracket q t (n+1)
    let s := B-g
    let w := V-g
    let v := V-B
    let oldW := window q (q*B) T (y n) r
    let Y := powK (y n) B
    have cap : v+s=w := by dsimp [s,v,w];omega
    have pre : C*powK (L n) w*U (n+1)=H n*((z-Y)*oldW) := by
      have cut : U (n+1)=U n+S n*J n := by
        change I.cast (cutoff (powerSum A) (n+1) ((B-g)::suffix q B r))=_
        rw [cutoff_succ_cons,I.add,I.mul];rfl
      have small : d*powK (L n) v*J n=oldW := tail n
      have high : powK (L n) s*S n=H n := rfl
      have newEq : C*powK (L n) w*(S n*J n)=(z-T)*(H n*oldW) := by
        rw [←cap,FieldMoments.pow_add,←high,←small]
        dsimp only [C]
        ac_rfl
      rw [cut,mul_add,ih,newEq]
      change ((T-Y)*oldW)*H n+(z-T)*(H n*oldW)=_
      calc
        _ = ((z-T)+(T-Y))*(H n*oldW) := by rw [add_mul];rw [add_comm];ac_rfl
        _ = _ := by rw [sub_chain];ac_rfl
    have win : window q B T (y (n+1)) (r+1)=oldW*powK b V := by
      rw [window_snoc]
      change window q B T (powK (y n) q) r*(T-powK (y (n+1)) V)=_
      rw [window_shift]
      have same : b=t-y (n+1) := by symm;apply neg_unique;rw [bracket,sub_chain,sub_eq_add_neg,add_neg]
      rw [same,pow_sub_scale one dom A hp size (scale_closed size hb r)]
    have factor : powK b g*H (n+1)=(z-Y)*H n := head_step one dom A hp size hq hg ratio n
    have pV : powK b V=powK b w*powK b g := by rw [←FieldMoments.pow_add];congr 1;dsimp [w];omega
    have step : L (n+1)=b*L n := rfl
    rw [step,pow_mul,win,pV]
    change C*(powK b w*powK (L n) w)*U (n+1)=_
    calc
      _ = powK b w*(C*powK (L n) w*U (n+1)) := by ac_rfl
      _ = (oldW*(powK b w*powK b g))*H (n+1) := by
        rw [pre]
        calc
          _ = (oldW*powK b w)*((z-Y)*H n) := by ac_rfl
          _ = _ := by rw [←factor];ac_rfl

/-- The pure suffix of the canonical family, with all constants in the
cleared identity retained. Its empty member has cutoff one. -/
theorem suffix_cutoff (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B : Nat} (hb : ∃ j,B=p^j) (r n : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r);
    fixedProduct q B T t r*powK (ell (nodes one dom hq) n) (B*q^r-B)*
      (incl one dom).cast (cutoff (powerSum A) n (suffix q B r)) =
      window q (q*B) T (iterate q t n) r := by
  let q := A.elems.length
  induction r generalizing B n with
  | zero =>
    change 1*powK _ (B*q^0-B)*(incl one dom).cast 1=1
    rw [Nat.pow_zero,Nat.mul_one,Nat.sub_self,powK,(incl one dom).one,mul_one,mul_one]
  | succ r ih =>
    have next : ∃ j,q*B=p^j := by
      obtain ⟨j,e⟩ := hb
      exact ⟨f+j,by change A.elems.length*B=_;rw [size,e,Nat.pow_add]⟩
    have le : B≤q*B := Nat.le_mul_of_pos_left _ (by omega)
    have eq : q*B*q^r=B*q^(r+1) := by rw [Nat.pow_succ];ac_rfl
    have tr := transfer one dom A hp size hq (B:=q*B) (g:=B) (r:=r) next hb
      ⟨1,by rw [Nat.pow_one]⟩ le (fun m => ih next m) n
    dsimp only at tr ⊢
    change _*_*(incl one dom).cast (cutoff (powerSum A) n (word q (q*B) B r))=_
    rw [show normalized one dom A hq n (q*B-B)=1 from pure_head one dom A hp size hq hb n,mul_one] at tr
    change (powK (theta one dom) B-powK (theta one dom) (q*B*q^r))*_*_*_=_ at tr
    rw [eq] at tr
    exact tr

/-- Actual arbitrary-depth canonical Thakur cutoff. Writing
v=Bq^r, T=θ^v and y_n=θ^(q^n), its denominator-cleared product is
(θ^g−T)∏_{j<r}(θ^(Bq^j)−T)·ℓ_n^(v−g)F_n(E)
=∏_{j≤r}(T−y_n^(Bq^j))·ℓ_n^(B−g)S_n(B−g). -/
theorem canonical_cutoff (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {g B : Nat} (hg : ∃ j,g=p^j) (ratio : ∃ k,B=A.elems.length^k*g)
    (r n : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r);
    (powK t g-T)*fixedProduct q B T t r*powK (ell (nodes one dom hq) n) (B*q^r-g)*
      (incl one dom).cast (cutoff (powerSum A) n (word q B g r)) =
    window q B T (iterate q t n) (r+1)*normalized one dom A hq n (B-g) := by
  obtain ⟨k,ek⟩ := ratio
  have le : g≤B := ek ▸ Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hb : ∃ i,B=p^i := by
    obtain ⟨j,ej⟩ := hg
    exact ⟨f*k+j,by rw [ek,ej,size,Nat.pow_add,Nat.pow_mul]⟩
  exact transfer one dom A hp size hq hb hg ⟨k,ek⟩ le (fun m => suffix_cutoff one dom A hp size hq hb r m) n

/-- The one-letter normalized product as a polynomial in the independent
node y. Its q^k−1 version has k−1 factors. -/
def specialPolynomial {R : Type v} [CutoffRing R] {q : Nat} (N : Nodes R q) (k : Nat) (y : R) :=
  product q (powK y q) N.t k*invL N k

theorem specialPolynomial_node {R : Type v} [CutoffRing R] {q : Nat} (N : Nodes R q) (k n : Nat) :
    specialPolynomial N k (iterate q N.t n)=standardHead N (k+1) n := by
  let x := product q (iterate q N.t (n+1)) N.t k
  let y := product q (iterate q N.t (k+1)) N.t n
  have e1 : ell N n*x=ell N (n+k) := product_ell N n k
  have e2 : ell N k*y=ell N (n+k) := by rw [Nat.add_comm n k];exact product_ell N k n
  have eq := congrArg (fun v:R => v*(invL N n*invL N k)) (e1.trans e2.symm)
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  change x*invL N k=y*invL N n
  calc
    _ = (ell N n*invL N n)*(x*invL N k) := by rw [unit_ell,one_mul]
    _ = (ell N n*x)*(invL N n*invL N k) := by ac_rfl
    _ = (ell N k*y)*(invL N n*invL N k) := eq
    _ = (ell N k*invL N k)*(y*invL N n) := by ac_rfl
    _ = _ := by rw [unit_ell,one_mul]

theorem normalized_polynomial (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) {g : Nat} (hg : ∃ j,g=p^j) (k n : Nat) :
    normalized one dom A hq n (A.elems.length^(k+1)*g-g) =
      powK (specialPolynomial (nodes one dom hq) k (iterate A.elems.length (theta one dom) n)) g := by
  obtain ⟨j,rfl⟩ := hg
  rw [show A.elems.length^(k+1)*p^j-p^j=(A.elems.length^(k+1)-1)*p^j by rw [Nat.sub_mul,Nat.one_mul],
    normalized_scale one dom A hp size hq,actual_special one dom A hp size hq]
  exact congrArg (powK · (p^j)) (specialPolynomial_node (nodes one dom hq) k n).symm

theorem unit_gap (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {a b : Nat} (ha : ∃ j,a=p^j) (ratio : ∃ n,b=A.elems.length^(n+1)*a) :
    ∃ v, (powK (theta one dom) a-powK (theta one dom) b)*v=1 := by
  obtain ⟨n,rfl⟩ := ratio
  let q := A.elems.length
  let N := nodes one dom hq
  let t := N.t
  let x := bracket q t (n+1)
  have eq : powK t a-powK t (q^(n+1)*a)= -powK x a := by
    have h := pow_sub_scale one dom A hp size ha (iterate q t (n+1)) t
    change powK x a=powK (iterate q t (n+1)) a-powK t a at h
    rw [iterate_power,pow_iters] at h
    apply neg_unique
    rw [h,sub_chain,sub_eq_add_neg,add_neg]
  refine ⟨-powK (N.inv n) a,?_⟩
  change (powK t a-powK t (q^(n+1)*a))*(-powK (N.inv n) a)=1
  rw [eq,neg_mul,mul_neg,negneg,←pow_mul,show x*N.inv n=1 from N.unit n,pow_one_base]

theorem unit_product {R : Type v} [CutoffRing R] {a b : R} (ha : ∃ u,a*u=1)
    (hb : ∃ v,b*v=1) : ∃ w,(a*b)*w=1 := by
  obtain ⟨u,hu⟩ := ha;obtain ⟨v,hv⟩ := hb
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  exact ⟨u*v,by rw [show a*b*(u*v)=(a*u)*(b*v) by ac_rfl,hu,hv,mul_one]⟩

theorem fixed_unit (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B : Nat} (hb : ∃ j,B=p^j) (r : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r);
    ∃ v, fixedProduct q B T t r*v=1 := by
  let q := A.elems.length
  induction r generalizing B with
  | zero => exact ⟨1,mul_one _⟩
  | succ r ih =>
    have hh : ∃ j,q*B=p^j := by
      obtain ⟨j,ej⟩ := hb;exact ⟨f+j,by change A.elems.length*B=_;rw [ej,size,Nat.pow_add]⟩
    have eq : q*B*q^r=B*q^(r+1) := by rw [Nat.pow_succ];ac_rfl
    apply unit_product
    · exact unit_gap one dom A hp size hq hb ⟨r,Nat.mul_comm ..⟩
    · have e := ih hh
      change ∃ v,fixedProduct q (q*B) (powK (theta one dom) (q*B*q^r)) (theta one dom) r*v=1 at e
      rw [eq] at e;exact e

/-- All fixed denominators in the canonical cutoff are units at every
permitted scale. -/
theorem canonical_unit (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {g B : Nat} (hg : ∃ j,g=p^j) (k : Nat) (ratio : B=A.elems.length^(k+1)*g) (r : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r);
    ∃ v, ((powK t g-T)*fixedProduct q B T t r)*v=1 := by
  let q := A.elems.length
  have hb : ∃ i,B=p^i := by
    obtain ⟨j,ej⟩ := hg;exact ⟨f*(k+1)+j,by rw [ratio,ej,size,Nat.pow_add p (f*(k+1)) j,Nat.pow_mul]⟩
  apply unit_product
  · apply unit_gap one dom A hp size hq hg
    refine ⟨k+r,?_⟩
    rw [ratio,show k+r+1=k+1+r by omega,Nat.pow_add q (k+1) r];ac_rfl
  · exact fixed_unit one dom A hp size hq hb r

/-- A single explicit polynomial in y interpolates the full normalized
canonical cutoff. The constant c is the inverse of the fixed denominator,
and is independent of the cutoff degree n. -/
theorem canonical_polynomial_cutoff (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {g B : Nat} (hg : ∃ j,g=p^j) (k : Nat) (ratio : B=A.elems.length^(k+1)*g)
    (r : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r); let N := nodes one dom hq;
    ∃ c, ((powK t g-T)*fixedProduct q B T t r)*c=1 ∧ ∀ n,
      powK (ell N n) (B*q^r-g)*(incl one dom).cast (cutoff (powerSum A) n (word q B g r))=
      c*(window q B T (iterate q t n) (r+1)*powK (specialPolynomial N k (iterate q t n)) g) := by
  let q := A.elems.length
  let t := theta one dom
  let T := powK t (B*q^r)
  let N := nodes one dom hq
  let C := (powK t g-T)*fixedProduct q B T t r
  obtain ⟨c,hc⟩ := canonical_unit one dom A hp size hq hg k ratio r
  refine ⟨c,hc,?_⟩
  intro n
  let L := powK (ell N n) (B*q^r-g)
  let U := (incl one dom).cast (cutoff (powerSum A) n (word q B g r))
  have result := canonical_cutoff one dom A hp size hq hg ⟨k+1,ratio⟩ r n
  have norm : normalized one dom A hq n (B-g)=powK (specialPolynomial N k (iterate q t n)) g := by
    rw [ratio];exact normalized_polynomial one dom A hp size hq hg k n
  change C*L*U=window q B T (iterate q t n) (r+1)*normalized one dom A hq n (B-g) at result
  rw [norm, mul_assoc C] at result
  change L*U=c*(window q B T (iterate q t n) (r+1)*_)
  rw [←result,←mul_assoc,mul_comm c C,hc,one_mul]

end Ambient
end MZV.CarlitzCanonical
