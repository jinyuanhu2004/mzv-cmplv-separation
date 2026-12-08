import ThakurUnitSymbol
import ThakurUnequalCap
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open PacketCoefficients Packets GeneralGrowth BinaryFactors
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} [CutoffRing K]
private local instance {S:Type w} [CutoffRing S]:Std.Associative (fun a b:S=>a*b) := ⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S]:Std.Commutative (fun a b:S=>a*b) := ⟨mul_comm⟩

private theorem cancel_symbol {E:Type v} [CutoffRing E] (hd:DomainLaw E) {a b c:E} (na:a≠0) (eq:a*b=a*c):b=c:=by
  by_cases z:b-c=0
  · rw [←sub_plus b c,z,zero_add]
  · exact False.elim (hd a _ na z (by rw [mul_sub,eq,sub_eq_add_neg,add_neg]))

private theorem nzpow {E:Type v} [CutoffRing E] (one:(1:E)≠0) (hd:DomainLaw E) {z:E} (nz:z≠0) (k:Nat):powK z k≠0:=by
  induction k with
  | zero=>exact one
  | succ k ih=>exact hd _ _ nz ih

private theorem uv_data (one:(1:K)≠0) (hd:DomainLaw K) {q:Nat} (hq:1<q):
    let u:=1-X (K:=K) 1;let x:=unitInverse u
    u.coeff 0=1 ∧ x.coeff 0=1 ∧ u*x=1 ∧ ∀i,unitWeights q u x i≠0 := by
  let u:=1-X (K:=K) 1;let x:=unitInverse u
  have u0:u.coeff 0=1:=by change 1-(0:K)=1;rw [sub_eq_add_neg,neg_zero,add_zero]
  have x0:x.coeff 0=1:=unitInverseCoeff.eq_1 u
  have un:=unit_inverse u0
  have eo:=seriesOne one;have ed:=FieldFrobenius.series_domain hd
  have xn:x≠0:=by intro z;apply one;exact x0.symm.trans (congrArg (fun a:Series K=>a.coeff 0) z)
  let e:=q-1
  have top:=last_power (1:K) (1:Series K) (m:=0)
    (fun i hi=>show (if i=0 then (1:K) else 0)=0 from if_neg (by omega)) (show (1:Series K).coeff 0≠0 from one) e
  rw [Nat.zero_add,mul_one] at top
  have dn:1-powK u e≠0:=by
    intro z
    have eq:1=powK u e:=by rw [←sub_plus (1:Series K) (powK u e),z,zero_add]
    apply top
    change (powK u e).coeff e=0
    rw [←eq];change (if e=0 then (1:K) else 0)=0;exact if_neg (by dsimp[e];omega)
  refine ⟨u0,x0,un,?_⟩
  intro j
  apply ed _ _ (nzpow eo ed (nzpow eo ed xn q) (q^j))
  cases j with
  | zero=>exact eo
  | succ j=>exact nzpow eo ed dn _

private theorem center_layer (L:Poly K) (w:Series K) (w0:w.coeff 0=1) :
    ((substitute constants w).cast L).coeff 0=(Polynomial.evaluate (1:K)).cast L := by
  apply poly_maps_equal (comp constantTerm (substitute constants w)) (Polynomial.evaluate (1:K))
  · intro a;change constantTerm.cast ((substitute constants w).cast (Polynomial.consts.cast a))=_
    rw [subst_const,Polynomial.eval_const];rfl
  · change constantTerm.cast ((substitute constants w).cast Polynomial.Z)=_
    rw [subst_Z,Polynomial.eval_Z];exact w0

/-- In even characteristic the critical symbol at any positive rank d
is, up to its nonzero constant and powers of the unit U=1−Y, the actual
origin-chart head at index M=C/q^d. The minimizing total C is always
divisible by q^d. -/
theorem even_rank_symbol (A:Alphabet K) {f:Nat} (hp:PrimeBase 2) (size:A.elems.length=2^f)
    (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length) {d:Nat} (pd:0<d)
    (k:Nat) {pk:List Nat} (best:Least 2 A.elems.length (k+1) d pk):
    let q:=A.elems.length;let Q:=q^d;let I:=k+pk.sum+1;let M:=I/Q
    let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d);let L:=chartLayerPoly K q d k v
    let u:=1-X (K:=K) 1;let z:=powK u (q-1);let S:=(Polynomial.evaluate (1:K)).cast L
    Q∣I ∧ S≠0 ∧ powK u (q*M)*(substitute constants z).cast L=
      constants.cast S*powK u (q*(k+1))*residueHeadAt (1-z) q (M-1) := by
  let q:=A.elems.length;let Q:=q^d;let I:=k+pk.sum+1;let M:=I/Q
  let v:=degreeOrder A one hd (k+1) d-(d*(k+1)+gamma q d)
  let L:=chartLayerPoly K q d k v
  let s:=(Polynomial.evaluate (1:K)).cast L
  let u:=1-X (K:=K) 1;let x:=unitInverse u;let z:=powK u (q-1)
  let g:=(substitute constants z).cast L
  let R:=residueHeadAt (1-z) q (M-1)
  let E:=Series K
  let C:ScalarMap K E:=constants
  have eo:=seriesOne one;have ed:=FieldFrobenius.series_domain hd
  have char:=characteristic_of_prime_power A one hd hp size
  have ec:=FieldFrobenius.series_characteristic char
  have char2:(1:E)+1=0:=by have a:=ec.vanishes;change ((0:E)+1)+1=0 at a;simpa only [zero_add] using a
  have fro (S:Type u) [CutoffRing S] (cc:HasCharacteristic 2 S) (dd:DomainLaw S):Frobenius S q:=by
    refine ⟨hq,fun a b=>?_⟩
    change powK (a+b) A.elems.length=powK a A.elems.length+powK b A.elems.length
    rw [size];exact FieldFrobenius.pow_add_prime_power hp.1 cc dd f a b
  have fs:=fro E ec ed
  have fss:=fro (Series (Series E)) (FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic ec))
    (FieldFrobenius.series_domain (FieldFrobenius.series_domain ed))
  obtain ⟨u0,x0,un,good⟩:=uv_data one hd hq
  obtain ⟨n,c,nn,identity⟩:=unit_symbol A C hp size one hd hq eo ed char2 fs fss pd k best u x un good
  change C.cast n*g=if Q∣I then C.cast c*(powK (powK u q) k*powK (powK x q) (M-1))*R else 0 at identity
  have z0:z.coeff 0=1:=by change constantTerm.cast (powK u (q-1))=1;rw [constantTerm.pow,show constantTerm.cast u=1 from u0,pow_one_base]
  have g0:g.coeff 0=s:=center_layer L z z0
  have ns:s≠0:=layer_at_one one hd A hp size hq pd k
  have val0:C.cast n≠0:=fun e=>nn (congrArg (fun a:E=>a.coeff 0) e)
  have div:Q∣I:=by
    by_cases h:Q∣I;exact h
    rw [if_neg h] at identity
    exact False.elim (ed _ _ val0 (fun e=>ns (g0.symm.trans (congrArg (fun a:E=>a.coeff 0) e))) identity)
  rw [if_pos div] at identity
  have dom0:constantTerm.cast R=1:=by
    dsimp only [R];rw [map_residueHeadAt,map_sub,constantTerm.one,show constantTerm.cast z=1 from z0,sub_eq_add_neg,add_neg,residueHead_at_zero hq]
  have cn:n*s=c:=by
    have e:=congrArg (constantTerm:ScalarMap E K).cast identity
    simp only [constantTerm.mul,constantTerm.pow,show constantTerm.cast u=1 from u0,show constantTerm.cast x=1 from x0,
      pow_one_base,mul_one,one_mul,dom0] at e
    change n*g.coeff 0=c at e;rwa [g0] at e
  rw [←cn,C.mul] at identity
  have narrow:g=C.cast s*(powK (powK u q) k*powK (powK x q) (M-1))*R:=by
    apply cancel_symbol ed val0;simpa only [mul_assoc] using identity
  have ip:0<I:=by dsimp[I];omega
  have qp:0<Q:=Nat.pow_pos (by dsimp[q];omega)
  have mp:0<M:=Nat.div_pos (Nat.le_of_dvd ip div) qp
  have unitpow:powK u (q*M)*powK (powK x q) (M-1)=powK u q:=by
    rw [show q*M=q*(M-1)+q from by rw [←Nat.mul_succ,show (M-1).succ=M by omega],FieldMoments.pow_add,pow_iters]
    have unit (j:Nat):powK u j*powK x j=1:=by rw [←pow_mul,un,pow_one_base]
    calc _=powK u q*(powK u (q*(M-1))*powK x (q*(M-1))) :=by ac_rfl
         _=_ :=by rw [unit,mul_one]
  refine ⟨div,ns,?_⟩
  change powK u (q*M)*g=C.cast s*powK u (q*(k+1))*R
  rw [narrow,Nat.mul_add,Nat.mul_one,FieldMoments.pow_add,pow_iters]
  have re (a b c d f:E):a*(b*(c*d)*f)=b*(c*(a*d))*f:=by ac_rfl
  rw [re,unitpow]

end MZV.ThakurGauss
