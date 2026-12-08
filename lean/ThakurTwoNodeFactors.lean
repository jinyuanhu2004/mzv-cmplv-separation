import ThakurTwoNodeCandidate
import ThakurOriginSingleton
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type v} [CutoffRing S]
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

def indexedRoots (x : Nat→S) : List Nat→Poly S
  | []=>1
  | i::I=>lin (x i)*indexedRoots x I

private theorem split_constant (hd : DomainLaw S) {P U : Poly S} {c : S} (nz : c≠0)
    (eq : P*U=Polynomial.consts.cast c) : P=Polynomial.consts.cast (P.val.coeff 0) := by
  have zero : (Polynomial.consts.cast c:Poly S)≠0 := fun z=>nz (congrArg (fun H : Poly S=>H.val.coeff 0) z)
  have nP : P.val≠0:=fun z=>zero (by have zz:P=0:=Subtype.ext z;rw [←eq,zz,zero_mul])
  have nU : U.val≠0:=fun z=>zero (by have zz:U=0:=Subtype.ext z;rw [←eq,zz,mul_zero])
  obtain ⟨i,_,bi,ni⟩:=last_nonzero P.val _ P.property.choose_spec nP
  obtain ⟨j,_,bj,nj⟩:=last_nonzero U.val _ U.property.choose_spec nU
  have top:=Thakur.PowerSumDegree.product_top_nonzero hd bi ni bj nj
  have ci : i=0:=by
    by_cases l:i=0
    · exact l
    · apply False.elim;apply top
      change (P*U).val.coeff (i+j)=0;rw [eq];exact if_neg (by omega)
  subst i
  apply Subtype.ext;apply Series.ext;funext k;cases k with
  | zero=>rfl
  | succ k=>exact bi _ (by omega)

private theorem cancel_nonzero (hd : DomainLaw S) {a P U : Poly S} (nz : a≠0) (e : a*P=a*U) : P=U := by
  by_cases eq:P-U=0
  · rw [←sub_plus P U,eq,zero_add]
  · exact False.elim (poly_domain hd _ _ nz eq (by rw [mul_sub,e,sub_eq_add_neg,add_neg]))

/-- A divisor of a product of split linear factors is obtained by selecting
a sublist of its roots with multiplicities. Every index whose root misses the
complementary factor retains its full multiplicity. -/
theorem divisor_of_indexed_roots (one : (1:S)≠0) (hd : DomainLaw S) (x : Nat→S) (I : List Nat)
    (P U : Poly S) (z : S) (nz : z≠0) (eq : P*U=Polynomial.consts.cast z*indexedRoots x I) :
    ∃s J,J.Sublist I ∧ P=Polynomial.consts.cast s*indexedRoots x J ∧
      ∀i,(Polynomial.evaluate (x i)).cast U≠0→J.count i=I.count i := by
  induction I generalizing P U with
  | nil=>
    rw [indexedRoots,mul_one] at eq
    exact ⟨P.val.coeff 0,[],.slnil,by rw [indexedRoots,mul_one];exact split_constant hd nz eq,fun _ _=>rfl⟩
  | cons a I ih=>
    have eq' : P*U=lin (x a)*(Polynomial.consts.cast z*indexedRoots x I) := by rw [eq,indexedRoots];ac_rfl
    let ev:=Polynomial.evaluate (x a)
    have van : ev.cast P*ev.cast U=0 := by
      rw [←ev.mul,eq',ev.mul,lin_eval,sub_eq_add_neg,add_neg,zero_mul]
    by_cases vP : ev.cast P=0
    · obtain ⟨T,eT⟩:=divide_root (x a) P vP
      have split : T*U=Polynomial.consts.cast z*indexedRoots x I := by
        rw [eT,mul_assoc] at eq';exact cancel_nonzero hd (root_nonzero one _) eq'
      obtain ⟨s,J,js,pj,keep⟩:=ih T U split
      refine ⟨s,a::J,js.cons₂ a,?_,?_⟩
      · rw [eT,pj,indexedRoots];ac_rfl
      · intro i hi;simp only [List.count_cons,keep i hi]
    · have vU : ev.cast U=0:=by by_cases v:ev.cast U=0;exact v;exact False.elim (hd _ _ vP v van)
      obtain ⟨T,eT⟩:=divide_root (x a) U vU
      have split : P*T=Polynomial.consts.cast z*indexedRoots x I := by
        apply cancel_nonzero hd (root_nonzero one (x a))
        rw [←eq',eT];ac_rfl
      obtain ⟨s,J,js,pj,keep⟩:=ih P T split
      refine ⟨s,J,js.cons a,pj,?_⟩
      intro i hi
      have ne : a≠i:=fun e=>hi (e ▸ vU)
      have nt : (Polynomial.evaluate (x i)).cast T≠0:=by
        intro zero;apply hi;rw [eT,(Polynomial.evaluate _).mul,zero,mul_zero]
      rw [keep i nt,List.count_cons,if_neg (by simp [ne]),Nat.add_zero]

def fieldPowerMap {q : Nat} (fr : Frobenius S q) (M : Nat) : ScalarMap S S where
  cast a:=powK a (q^M)
  zero:=pow_zero_base (Nat.pow_pos (Nat.lt_trans (by decide) fr.size))
  one:=pow_one_base _
  add a b:=by
    induction M with
    | zero=>simp only [Nat.pow_zero,powK,mul_one]
    | succ M ih=>rw [Nat.pow_succ,←pow_iters,←pow_iters,←pow_iters,ih,fr.add]
  mul a b:=FieldMoments.pow_mul .. 

theorem coeffMap_constants {T : Type u} [CutoffRing T] (f : ScalarMap S T) (t : S) :
    (coefficientMap f).cast (Polynomial.consts.cast t)=Polynomial.consts.cast (f.cast t) :=
  Subtype.ext (BaseChange.mono f 0 t)

theorem coeffMap_evaluate {T : Type u} [CutoffRing T] (f : ScalarMap S T) (P : Poly S) (t : S) :
    (Polynomial.evaluate (f.cast t)).cast ((coefficientMap f).cast P)=f.cast ((Polynomial.evaluate t).cast P) := by
  obtain ⟨d,bd⟩:=P.property
  have b' : Bounded ((coefficientMap f).cast P).val d := by intro i hi;change f.cast (P.val.coeff i)=0;rw [bd i hi,f.zero]
  change Polynomial.chosenValue _ _=f.cast (Polynomial.chosenValue _ _)
  rw [Polynomial.value_eq _ _ b',Polynomial.value_eq t P bd]
  have ds (g : Nat→S) (d : Nat) : degreeSum (fun i=>f.cast (g i)) d=f.cast (degreeSum g d) := by
    induction d with
    | zero=>exact f.zero.symm
    | succ d ih=>rw [degreeSum,degreeSum,ih,f.add]
  unfold valueAt;rw [←ds]
  apply same_sum;intro i _;rw [f.mul,f.pow];rfl

theorem indexed_append (x : Nat→S) (I J : List Nat) :
    indexedRoots x (I++J)=indexedRoots x I*indexedRoots x J := by
  induction I with
  | nil=>exact (one_mul _).symm
  | cons a I ih=>change lin (x a)*indexedRoots x (I++J)=(lin (x a)*indexedRoots x I)*_;rw [ih,mul_assoc]

theorem indexed_replicate (x : Nat→S) (k i : Nat) :
    indexedRoots x (List.replicate k i)=powK (lin (x i)) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [List.replicate_succ,indexedRoots,ih,powK]

def nodeIndices (q L : Nat) : Nat→List Nat
  | 0=>[]
  | n+1=>List.replicate (q^n*L) n++nodeIndices q L n

theorem nodeIndices_count (q L n i : Nat) :
    (nodeIndices q L n).count i=if i<n then q^i*L else 0 := by
  induction n with
  | zero=>simp [nodeIndices]
  | succ n ih=>
    rw [nodeIndices,List.count_append,ih]
    by_cases e:i=n
    · subst i;simp
    · have z : ∀k,(List.replicate k n).count i=0:=by
        intro k;induction k with
        | zero=>rfl
        | succ k ih=>simp [List.replicate_succ,List.count_cons,Ne.symm e,ih]
      rw [z,Nat.zero_add];simp only [show (i<n+1) ↔ i<n by omega]

private theorem poly_power_frob {q : Nat} (fs : Frobenius (Series S) q) : Frobenius (Poly S) q :=
  ⟨fs.size,fun a b=>by
    apply Subtype.ext
    change Polynomial.incl.cast (powK (a+b) q)=Polynomial.incl.cast (powK a q+powK b q)
    rw [Polynomial.incl.pow,Polynomial.incl.add,Polynomial.incl.add,Polynomial.incl.pow,Polynomial.incl.pow]
    exact fs.add a.val b.val⟩

/-- Coefficient Frobenius splits every polynomial Y^(q^i)−θ with i≤M
into repetitions of the linear root θ^(q^(M−i)). -/
theorem split_frobenius_product {q : Nat} (fr : Frobenius S q) (fs : Frobenius (Series S) q)
    (t : S) (M n L w : Nat) (le : n≤M+1) :
    let f:=coefficientMap (fieldPowerMap fr M)
    let x:=fun i=>powK t (q^(M-i))
    f.cast (powK (lin t) w*nodeProduct q n L t)=indexedRoots x (List.replicate w 0++nodeIndices q L n) := by
  let f:=coefficientMap (fieldPowerMap fr M)
  let x:=fun i=>powK t (q^(M-i))
  have factor (i : Nat) (ib : i≤M) :
      f.cast (Polynomial.consts.cast t-powK Polynomial.Z (q^i))=powK (lin (x i)) (q^i) := by
    rw [map_sub,f.pow]
    dsimp only [f];rw [coeffMap_constants,coefficientMap_Z]
    have e:=iter_sub (poly_power_frob fs) i (Polynomial.consts.cast (x i)) Polynomial.Z
    simp only [iterate_power] at e
    rw [lin,e,←Polynomial.consts.pow]
    change Polynomial.consts.cast (powK t (q^M))-_=Polynomial.consts.cast (powK (powK t (q^(M-i))) (q^i))-_
    rw [pow_iters,←Nat.pow_add,Nat.sub_add_cancel ib]
  have product (k : Nat) (h : k≤M+1) :
      f.cast (nodeProduct q k L t)=indexedRoots x (nodeIndices q L k) := by
    induction k with
    | zero=>rw [nodeProduct,CarlitzPellarin.product,pow_one_base,f.one];rfl
    | succ k ih=>
      rw [nodeProduct,CarlitzPellarin.product,iterate_power,FieldMoments.pow_mul,f.mul,f.pow,factor k (by omega)]
      rw [pow_iters,show f.cast (powK (CarlitzPellarin.product q Polynomial.Z (Polynomial.consts.cast t) k) L)=indexedRoots x (nodeIndices q L k) from ih (by omega)]
      rw [nodeIndices,indexed_append,indexed_replicate]
  change f.cast _=indexedRoots x _
  rw [f.mul,f.pow,product n le,indexed_append,indexed_replicate]
  have e : f.cast (lin t)=lin (x 0):=by
    change (coefficientMap _).cast (Polynomial.consts.cast t-Polynomial.Z)=Polynomial.consts.cast _-Polynomial.Z
    rw [map_sub,coeffMap_constants,coefficientMap_Z];rfl
  rw [e]

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

/-- Factor the actual singleton divisor after a coefficient Frobenius.
The multiplicity of the zeroth node is exactly w+L and that of the next
node is bounded by qL; the factor U is nonvanishing at θ. -/
theorem singleton_split {q : Nat} (fr : Frobenius R q) (fs : Frobenius (Series R) q)
    (M n L w : Nat) (pn : 0<n) (le : n≤M+1) (E U : Poly R) (v : R)
    (factor : U*E=Polynomial.consts.cast v*(powK (lin θ) w*nodeProduct q n L θ))
    (prodNe : U*E≠0) (unit : (Polynomial.evaluate θ).cast U≠0) :
    let f:=coefficientMap (fieldPowerMap fr M)
    let x:=fun i=>powK θ (q^(M-i))
    ∃s J,J.Sublist (List.replicate w 0++nodeIndices q L n) ∧ f.cast E=Polynomial.consts.cast s*indexedRoots x J ∧
      J.count 0=w+L ∧ J.count 1≤q*L := by
  let f0:=fieldPowerMap fr M
  let f:=coefficientMap f0
  let x:=fun i=>powK θ (q^(M-i))
  let I:=List.replicate w 0++nodeIndices q L n
  have nv : v≠0:=by intro e;apply prodNe;rw [factor,e,Polynomial.consts.zero,zero_mul]
  have powNz {v:R} (h:v≠0) (k : Nat) : powK v k≠0:=by
    induction k with
    | zero=>exact fracOrder_nonzero one hd (fracOrder_one one hd)
    | succ k ih=>exact ambient_domain one hd _ _ h ih
  have eq : f.cast E*f.cast U=Polynomial.consts.cast (f0.cast v)*indexedRoots x I := by
    rw [mul_comm,←f.mul,factor,f.mul]
    have g:=split_frobenius_product fr fs θ M n L w le
    change f.cast _=indexedRoots x I at g
    rw [g];exact congrArg (·*indexedRoots x I) (coeffMap_constants f0 v)
  obtain ⟨s,J,js,P,keep⟩:=divisor_of_indexed_roots (fracOrder_nonzero one hd (fracOrder_one one hd))
    (ambient_domain one hd) x I (f.cast E) (f.cast U) _ (powNz nv _) eq
  have val : (Polynomial.evaluate (x 0)).cast (f.cast U)≠0:=by
    change (Polynomial.evaluate (f0.cast θ)).cast ((coefficientMap f0).cast U)≠0
    rw [coeffMap_evaluate];exact powNz unit _
  have zero : I.count 0=w+L:=by
    simp only [I,List.count_append,List.count_replicate_self,nodeIndices_count,if_pos pn,Nat.pow_zero,Nat.one_mul]
  have first : I.count 1≤q*L:=by
    have rep (i : Nat) : (List.replicate i 0).count 1=0:=by induction i with | zero=>rfl | succ i ih=>simp [List.replicate_succ,List.count_cons,ih]
    have z:=rep w
    simp only [I,List.count_append,z,Nat.zero_add,nodeIndices_count,Nat.pow_one]
    split <;> omega
  exact ⟨s,J,js,P,(keep 0 val).trans zero,Nat.le_trans (js.count_le 1) first⟩

end MZV.ThakurGauss
