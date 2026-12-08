import ThakurModelSymbol
import ThakurOriginForcing
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} {E:Type v} {T:Type w} [CutoffRing K] [CutoffRing E] [CutoffRing T]

def leadAt (z:E) (q d:Nat):Nat→E
  | 0=>1
  | i+1=>((if q^(d+1)≤q^(i+1) then 1 else 0)-
       (if q^(i+1)≤q^(d+1) then powK z q else 0))*powK (leadAt z q d i) q

theorem map_leadAt (F:ScalarMap E T) (z:E) (q d i:Nat):F.cast (leadAt z q d i)=leadAt (F.cast z) q d i:=by
  induction i with
  | zero=>exact F.one
  | succ i ih=>
    simp only [leadAt,F.mul,map_sub,F.pow,ih];split <;> split <;> simp only [F.one,F.zero,F.pow]

theorem leadAt_X (q d i:Nat) : leadAt (X (K:=E) 1) q d i=leadG q d i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [leadAt,leadG,ih,Xpow,Nat.one_mul];rfl

theorem map_sym (V:ScalarMap E T) (C:ScalarMap K E) (q d k n:Nat) (h:Nat→E):
    V.cast (sym C q d k n h)=sym (comp V C) q d k n (fun i=>V.cast (h i)):=by
  have sums (g:Nat→E) (m:Nat):V.cast (degreeSum g m)=degreeSum (fun i=>V.cast (g i)) m:=by
    induction m with
    | zero=>exact V.zero
    | succ m ih=>rw [degreeSum,V.add,ih];rfl
  have word (w:List Nat):V.cast (wordValue h w)=wordValue (fun i=>V.cast (h i)) w:=by
    induction w with
    | nil=>exact V.one
    | cons i w ih=>rw [wordValue,V.mul,ih];rfl
  unfold sym;rw [sums];apply degree_eq;intro i _;split
  · rw [V.mul,word];rfl
  · exact V.zero

noncomputable def chartLayerPoly (K:Type u) [CutoffRing K] (q d k v:Nat):Poly K:=
  sym Polynomial.consts q d k v (leadAt Polynomial.Z q d)

theorem eval_layer (C:ScalarMap K E) (z:E) (q d k v:Nat) :
    (substitute C z).cast (chartLayerPoly K q d k v)=sym C q d k v (leadAt z q d) := by
  rw [chartLayerPoly,map_sym]
  have e (F G:ScalarMap K E) (eq:∀x,F.cast x=G.cast x) : F=G:=by cases F;cases G;congr 1;exact funext eq
  rw [show comp (substitute C z) Polynomial.consts=C from e _ _ (subst_const C z)]
  simp only [map_leadAt,subst_Z]

variable (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R:=ambientRing one hd

theorem layer_normalization (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {d:Nat} (pd:0<d) (k:Nat):
    let q:=A.elems.length;let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
    let h:=ellDegree q d*(k+1)-degreeOrder A one hd (k+1) d
    degreeOrder A one hd (k+1) d=d*(k+1)+v+gamma q d ∧
      ellDegree q d*(k+1)=degreeOrder A one hd (k+1) d+h ∧ gamma q d*k=h+v := by
  let q:=A.elems.length
  have ff:0<f:=by by_cases z:f=0;rw [size,z,Nat.pow_zero] at hq;omega;omega
  have cap:=head_bound one hd A hp size hq (size ▸ SheatsExchange.finite_unique_minimum hp.1 ff) (by omega:0<k+1) pd
  obtain ⟨i,oi⟩:=(all_charts_exact one hd A hp size hq d k).1.attained
  have floor:=exact_le_lower one hd oi (baseline one hd hq d k i)
  have E:ellDegree q d*(k+1)=d*(k+1)+gamma q d*k+gamma q d:=by rw [←gamma_ellDegree hq,Nat.add_mul,Nat.mul_succ (gamma q d)];omega
  change -(gamma q d*k:Nat)≤(degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat) at floor
  dsimp only;change degreeOrder A one hd (k+1) d≤ellDegree q d*(k+1) at cap
  change degreeOrder A one hd (k+1) d=d*(k+1)+(degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d))+gamma q d ∧
    ellDegree q d*(k+1)=degreeOrder A one hd (k+1) d+(ellDegree q d*(k+1)-degreeOrder A one hd (k+1) d) ∧
    gamma q d*k=(ellDegree q d*(k+1)-degreeOrder A one hd (k+1) d)+(degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d))
  omega

theorem actual_layer_poly (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {d:Nat} (pd:0<d) (k:Nat):
    let q:=A.elems.length;let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
    let h:=ellDegree q d*(k+1)-degreeOrder A one hd (k+1) d
    Reduction one hd (Lift (xpower one hd h)*chart one hd hq d k)
      ((coefficientMap (base one hd)).cast (chartLayerPoly K q d k v)).val := by
  let q:=A.elems.length
  let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
  let h:=ellDegree q d*(k+1)-degreeOrder A one hd (k+1) d
  let C:=comp constants (base one hd)
  obtain ⟨_,eq,cv⟩:=layer_normalization one hd A hp size hq pd k
  have red:=actual_layer one hd A hp size hq d k h v eq cv
  have mapEq:(comp Polynomial.incl (coefficientMap (base one hd)))=substitute C (X 1):=by
    have ext (F G:ScalarMap (Poly K) (Series R)) (eq:∀P,F.cast P=G.cast P):F=G:=by cases F;cases G;congr 1;exact funext eq
    apply ext;apply poly_maps_equal
    · intro a;rw [subst_const];exact BaseChange.mono _ 0 a
    · rw [subst_Z];change Polynomial.incl.cast ((coefficientMap _).cast Polynomial.Z)=_;rw [coefficientMap_Z];rfl
  change Reduction one hd _ ((comp Polynomial.incl (coefficientMap (base one hd))).cast _)
  rw [mapEq,eval_layer,funext (leadAt_X (E:=R) q d)];exact red

end MZV.ThakurGauss
