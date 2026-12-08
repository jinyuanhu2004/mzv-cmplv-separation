import Canonical
import CarlitzCanonicalSeparation

/-! The canonical cutoff quotient and descent to the finite complementary identity. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace
  CarlitzInterpolation CarlitzInterpolationAmbient ValueAlgebra Joint GeneralGrowth WordCuts

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- The common factor C in the cutoff quotient is independent of the deficit.
The identity is in ordinary theta coordinates and includes the degree-zero cutoffs. -/
theorem cutoff_ratio (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B : Nat} (hb : ∃ j,B=p^j) (r n : Nat) :
    let q := A.elems.length; let t := theta one dom; let T := powK t (B*q^r); let Xn := powK t (B*q^n);
    let I := incl one dom;
    ∃ C, ∀ g, (∃ j,g=p^j) → (∃ k,B=q^k*g) → g≤B →
      I.cast (cutoff (powerSum A) (n+1) (word q B g r))*(powK t g-T)=
        C*I.cast (powerSum A n (B-g))*(powK t g-Xn) := by
  let q := A.elems.length
  let t := theta one dom
  let N := nodes one dom hq
  let V := B*q^r
  let T := powK t V
  let Xn := powK t (B*q^n)
  let I := incl one dom
  let y := iterate q t (n+1)
  let D := fixedProduct q B T t r
  let L := ell N (n+1)
  let cur := t-y
  let M := D*powK L (V-B)*powK cur B
  let W := window q B T y (r+1)
  letI : Std.Associative (fun x y : Coefficient one dom => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one dom => x*y) := ⟨mul_comm⟩
  have Lunit (i : Nat) : powK L i*powK (invL N (n+1)) i=1 :=
    (pow_mul L _ i).symm.trans ((congrArg (powK · i) (unit_ell N (n+1))).trans (pow_one_base i))
  have cu : cur= -(bracket q t (n+1)) := by
    apply neg_unique;rw [bracket,sub_chain,sub_eq_add_neg,add_neg]
  have curU : cur*(-N.inv n)=1 := by rw [cu,neg_mul,mul_neg,negneg];exact N.unit n
  obtain ⟨dm,dunit⟩ := fixed_unit one dom A hp size hq hb r
  have Cunit : ∃ w,M*w=1 := unit_product (unit_product ⟨dm,dunit⟩ ⟨_,Lunit _⟩)
    ⟨powK (-N.inv n) B,by rw [←pow_mul,curU,pow_one_base]⟩
  obtain ⟨c,ic⟩ := Cunit
  refine ⟨c*W,fun g hg ratio bg => ?_⟩
  let z := powK t g
  let U := I.cast (cutoff (powerSum A) (n+1) (word q B g r))
  let S (i : Nat) := I.cast (powerSum A i (B-g))
  have bv : B≤V := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  have raw := canonical_cutoff one dom A hp size hq hg ratio r (n+1)
  change (z-T)*D*powK L (V-g)*U=W*(powK L (B-g)*S (n+1)) at raw
  have split : powK L (V-g)=powK L (V-B)*powK L (B-g) := by rw [←FieldMoments.pow_add];congr 1;omega
  rw [split] at raw
  have cancel : ((z-T)*D*powK L (V-B)*U)*powK L (B-g)=(W*S (n+1))*powK L (B-g) := by
    calc
      _ = (z-T)*D*(powK L (V-B)*powK L (B-g))*U := by ac_rfl
      _ = _ := raw.trans (by ac_rfl)
  have re := congrArg (·*powK (invL N (n+1)) (B-g)) cancel
  change (_*powK L (B-g))*_=(_*powK L (B-g))*_ at re
  simp only [mul_assoc _ (powK L (B-g)),Lunit,mul_one] at re
  have step := denominator_step one dom A hp size hq hg ratio bg n
  change powK cur B*S (n+1)=(z-powK (iterate q t n) B)*S n at step
  rw [iterate_power,pow_iters,Nat.mul_comm (q^n) B] at step
  have both : M*(U*(z-T))=W*S n*(z-Xn) := by
    calc
      _ = ((z-T)*D*powK L (V-B)*U)*powK cur B := by change (D*_*_)*_=_;ac_rfl
      _ = (W*S (n+1))*powK cur B := congrArg (·*powK cur B) re
      _ = W*(powK cur B*S (n+1)) := by ac_rfl
      _ = _ := by rw [step];ac_rfl
  change U*(z-T)=c*W*S n*(z-Xn)
  calc
    _ = c*(M*(U*(z-T))) := by rw [←mul_assoc,mul_comm c M,ic,one_mul]
    _ = _ := by rw [both];ac_rfl

private theorem embedded_bin {j v : Nat} (le : j≤v) :
    (incl one dom).cast (unitBin (v-j))=
    -((incl one dom).cast (X v))*(powK (theta one dom) j-powK (theta one dom) v) := by
  let I := incl one dom
  let t := theta one dom
  change I.cast (1-X (v-j))= -(I.cast (X v))*(powK t j-powK t v)
  have xp : I.cast (X v)*powK t v=1 := by rw [mul_comm,theta_exponents]
  rw [map_sub,I.one,neg_mul,mul_sub,shifted_theta one dom le,xp]
  apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

include one dom

/-- The individual cutoff quotients imply the finite binomial comparison
needed in canonical_tail_separation using just the complementary head identity
at the same degree. -/
theorem cutoff_cross (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sg : ∃ k,B=A.elems.length^k*g) (sh : ∃ k,B=A.elems.length^k*h) (gb : g≤B) (hb : h≤B)
    (r n a b : Nat) (heads : powerSum A n (B-g)*cutoff (powerSum A) (n+1) [a]=
      powerSum A n (B-h)*cutoff (powerSum A) (n+1) [b]) :
    let q := A.elems.length; let V := B*q^r; let W := B*q^n;
    (cutoff (powerSum A) (n+1) [b]*cutoff (powerSum A) (n+1) (word q B h r))*
      (unitBin (V-h)*unitBin (W-g))=
    (cutoff (powerSum A) (n+1) [a]*cutoff (powerSum A) (n+1) (word q B g r))*
      (unitBin (W-h)*unitBin (V-g)) := by
  let q := A.elems.length
  let V := B*q^r
  let W := B*q^n
  let I := incl one dom
  let t := theta one dom
  let T := powK t V
  let Xn := powK t W
  let z (j : Nat) := powK t j
  let U j := I.cast (cutoff (powerSum A) (n+1) (word q B j r))
  let S j := I.cast (powerSum A n (B-j))
  let H j := I.cast (cutoff (powerSum A) (n+1) [j])
  have powB : ∃ j,B=p^j := by
    obtain ⟨i,ei⟩ := sg;obtain ⟨j,ej⟩ := hg;exact ⟨f*i+j,by rw [ei,ej,size,Nat.pow_add,Nat.pow_mul]⟩
  obtain ⟨C,all⟩ := cutoff_ratio one dom A hp size hq powB r n
  have gq : U g*(z g-T)=C*S g*(z g-Xn) := all g hg sg gb
  have hq' : U h*(z h-T)=C*S h*(z h-Xn) := all h hh sh hb
  have eq : S g*H a=S h*H b := by rw [←I.mul,←I.mul,heads]
  letI : Std.Associative (fun x y : Coefficient one dom => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Coefficient one dom => x*y) := ⟨mul_comm⟩
  have cross : H b*U h*((z h-T)*(z g-Xn))=H a*U g*((z h-Xn)*(z g-T)) := by
    calc
      _ = H b*(U h*(z h-T))*(z g-Xn) := by ac_rfl
      _ = (S h*H b)*(C*((z h-Xn)*(z g-Xn))) := by rw [hq'];ac_rfl
      _ = H a*(C*S g*(z g-Xn))*(z h-Xn) := by rw [←eq];ac_rfl
      _ = _ := by rw [←gq];ac_rfl
  have bv : B≤V := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  have bw : B≤W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  apply embed_injective one dom
  change I.cast ((_ * _) * (unitBin (V-h)*unitBin (W-g)))=I.cast ((_ * _) * (unitBin (W-h)*unitBin (V-g)))
  simp only [I.mul]
  change H b*U h*((incl one dom).cast (unitBin (V-h))*(incl one dom).cast (unitBin (W-g)))=
    H a*U g*((incl one dom).cast (unitBin (W-h))*(incl one dom).cast (unitBin (V-g)))
  rw [embedded_bin one dom (Nat.le_trans hb bv),embedded_bin one dom (Nat.le_trans gb bw),
    embedded_bin one dom (Nat.le_trans hb bw),embedded_bin one dom (Nat.le_trans gb bv)]
  change H b*U h*((-(I.cast (X V))*(z h-T))*(-(I.cast (X W))*(z g-Xn)))=
    H a*U g*((-(I.cast (X W))*(z h-Xn))*(-(I.cast (X V))*(z g-T)))
  calc
    _ = (H b*U h*((z h-T)*(z g-Xn)))*((-(I.cast (X V)))*(-(I.cast (X W)))) := by ac_rfl
    _ = _ := by rw [cross];ac_rfl

/-- An arbitrary common prefix is separated once the finite complementary
head identity has been obtained. All other hypotheses of the abstract
canonical descent are now verified from actual Thakur power sums. -/
theorem separated_of_complement (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h a b : Nat} (hg : ∃ j,g=p^j) (hh : ∃ j,h=p^j)
    (sg : ∃ k,B=A.elems.length^k*g) (sh : ∃ k,B=A.elems.length^k*h) (gh : g<h) (hb : h<B)
    (r : Nat) (u : Word) (pu : Positive u) (pa : 0<a) (pb : 0<b)
    (heads : ∀ n,powerSum A n (B-g)*cutoff (powerSum A) (n+1) [a]=
      powerSum A n (B-h)*cutoff (powerSum A) (n+1) [b]) :
    zeta A (u++a::word A.elems.length B g r)≠zeta A (u++b::word A.elems.length B h r) := by
  let q := A.elems.length
  let v := degreeOrder A one dom
  have bv : B≤B*q^r := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by dsimp [q];omega))
  have pB : 0<B := by omega
  have grow := SheatsExchange.degree_growth A hp size hq one dom
  have spos : ∀ m C,0<C → Positive (suffix q C m) := by
    intro m
    induction m with
    | zero => intro C pc x hx;simp [suffix] at hx
    | succ m ih =>
      intro C pc x hx
      have inc : C<q*C := by simpa using Nat.mul_lt_mul_of_pos_right (show 1<q from hq) pc
      rcases List.mem_cons.mp hx with hx|hx
      · rw [hx];omega
      · exact ih _ (by omega) x hx
  have positive : Positive (u++a::(B-g)::suffix q B r) := by
    intro x hx;rcases List.mem_append.mp hx with hx|hx
    · exact pu x hx
    · rcases List.mem_cons.mp hx with ax|hx
      · exact ax ▸ pa
      · rcases List.mem_cons.mp hx with bx|hx
        · rw [bx];omega
        · exact spos r B pB x hx
  apply canonical_tail_separation A one dom a b (B-g) (B-h) g h (B*q^r) (suffix q B r) u (fun D => B*q^(D-1))
    gh (by omega) pa pb pu v (fun s hs d => degreeOrder_spec A one dom (positive s hs) d)
    (fun s hs => grow s (positive s hs)) _ heads
  · intro D len
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D≠0)
    exact cutoff_cross one dom A hp size hq hg hh sg sh (by omega) (by omega) r n a b (heads n)
  · intro D len
    rw [suffix_length] at len
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_of_lt hq (by omega)) pB

end MZV.CarlitzCanonical
