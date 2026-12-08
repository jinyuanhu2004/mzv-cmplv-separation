import ThakurTwoNodeFactors
import TwoNode
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open PacketCoefficients
open MZV.Carlitz.Analytic (Xcoeff)
variable {K : Type u} [CutoffRing K]
local notation "S" => Series K
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a+b) := ⟨add_comm⟩

def binUnit (k n : Nat) : S:=powK (1-CarlitzSubspace.X k) n

theorem binUnit_low {k : Nat} (n i : Nat) (lo : i<k) :
    (binUnit (K:=K) k n).coeff i=(1:S).coeff i := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (((1:S)-CarlitzSubspace.X k)*binUnit k n).coeff i=_
    rw [sub_mul,one_mul]
    change (binUnit k n).coeff i-(Carlitz.Analytic.X (K:=K) k*binUnit k n).coeff i=_
    rw [Xcoeff,if_neg (by omega),ih,sub_eq_add_neg,neg_zero,add_zero]

private theorem signed_nat (x y : K) : -x+ -y= -(x+y) := by
  apply neg_unique
  calc _ = (x+ -x)+(y+ -y) := by ac_rfl
       _ = 0 := by rw [add_neg,add_neg,add_zero]

theorem binUnit_top {k : Nat} (pk : 0<k) (n : Nat) :
    (binUnit (K:=K) k n).coeff k= -natScalar n := by
  induction n with
  | zero=>change (if k=0 then 1 else 0)= -(0:K);rw [if_neg (by omega),neg_zero]
  | succ n ih=>
    change (((1:S)-CarlitzSubspace.X k)*binUnit k n).coeff k=_
    rw [sub_mul,one_mul]
    change (binUnit k n).coeff k-(Carlitz.Analytic.X (K:=K) k*binUnit k n).coeff k=_
    rw [ih,Xcoeff,if_pos (Nat.le_refl _),Nat.sub_self,binUnit_low n 0 pk]
    change -natScalar n-1= -(natScalar n+1:K)
    rw [sub_eq_add_neg,signed_nat]

theorem binUnit_order {p j u k : Nat} (fr : Frobenius S p) (ch : HasCharacteristic p K) (pk : 0<k)
    (unit : ¬p∣u) : HasXOrder (binUnit (K:=K) k (p^j*u)-1) (k*p^j) := by
  have pv : 0<k*p^j:=Nat.mul_pos pk (Nat.pow_pos (by have :=fr.size;omega))
  have reduce : binUnit (K:=K) k (p^j*u)=binUnit (k*p^j) u := by
    rw [binUnit,←pow_iters]
    have e:=iter_sub fr j (1:S) (CarlitzSubspace.X k)
    simp only [iterate_power,pow_one_base,Xpow] at e
    rw [e];rfl
  rw [reduce]
  refine ⟨fun i il=>?_,?_⟩
  · change (binUnit _ u).coeff i-(1:S).coeff i=0
    rw [binUnit_low _ _ il,sub_eq_add_neg,add_neg]
  · change (binUnit _ u).coeff _-(if k*p^j=0 then (1:K) else 0)≠0
    rw [binUnit_top pv,if_neg (by omega),sub_eq_add_neg,neg_zero,add_zero]
    intro e
    apply Carlitz.Analytic.Jets.scalar_nz fr.size ch unit
    simpa only [negneg,neg_zero] using congrArg Neg.neg e

theorem binUnit_constant (one : (1:K)≠0) {k : Nat} (pk : 0<k) (n : Nat) :
    HasXOrder (binUnit (K:=K) k n) 0 :=
  ⟨fun i hi=>False.elim (by omega),fun h=>one ((binUnit_low n 0 pk).symm.trans h)⟩

def variance (a b : Nat) := a-b+(b-a)

private theorem neg_order {P : S} {n : Nat} (ord : HasXOrder P n) : HasXOrder (-P) n := by
  refine ⟨fun i hi=>?_,fun h=>ord.2 ?_⟩
  · change -P.coeff i=0;rw [ord.1 i hi,neg_zero]
  · change -P.coeff n=0 at h;simpa only [negneg,neg_zero] using congrArg Neg.neg h

theorem binUnit_difference {p k a b j u : Nat} (fr : Frobenius S p) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (hd : DomainLaw K) (pk : 0<k) (unit : ¬p∣u)
    (value : variance a b=p^j*u) : HasXOrder (binUnit (K:=K) k a-binUnit k b) (k*p^j) := by
  have asc (v z : Nat) (e : z=v+(p^j*u)) :
      HasXOrder (binUnit (K:=K) k z-binUnit k v) (k*p^j):=by
    have ord:=hasXOrder_mul hd (binUnit_constant one pk v) (binUnit_order (j:=j) fr ch pk unit)
    rw [Nat.zero_add,mul_sub,mul_one] at ord
    rw [e];change HasXOrder (powK _ (v+p^j*u)-_) _
    rw [FieldMoments.pow_add];exact ord
  by_cases ab : a<b
  · have o:=asc a b (by dsimp [variance] at value;omega)
    have switch : binUnit (K:=K) k a-binUnit k b= -(binUnit k b-binUnit k a):=by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    rw [switch];exact neg_order o
  · exact asc b a (by dsimp [variance] at value;omega)

def indexedUnits (F : Nat→S) : List Nat→S
  | []=>1
  | i::I=>F i*indexedUnits F I

theorem units_order (one : (1:K)≠0) (hd : DomainLaw K) {F : Nat→S}
    (h : ∀i,HasXOrder (F i) 0) (I : List Nat) : HasXOrder (indexedUnits F I) 0 := by
  induction I with
  | nil=>exact one_order one
  | cons i I ih=>exact hasXOrder_mul hd (h i) ih

private theorem correction (a b c d : S) : a*b-c*d=(a-c)*b+c*(b-d):=by
  rw [sub_mul,mul_sub];simp only [sub_eq_add_neg]
  have eq : a*b+ -(c*b)+(c*b+ -(c*d))=(a*b+ -(c*d))+(c*b+ -(c*b)) := by ac_rfl
  rw [eq,add_neg,add_zero]

private theorem min_order {F G : S} {a b : Nat} (f : HasXOrder F a) (g : HasXOrder G b) (ne : a≠b) :
    HasXOrder (F+G) (min a b) := by
  by_cases ab:a<b
  · rw [Nat.min_eq_left (by omega)];exact hasXOrder_add_of_zero_through f (fun i le=>g.1 i (by omega))
  · rw [add_comm,Nat.min_eq_right (by omega)];exact hasXOrder_add_of_zero_through g (fun i le=>f.1 i (by omega))

/-- A difference between finite products of units has leading degree
the least of the distinct leading degrees of their mismatched factors. -/
theorem least_unit_difference (one : (1:K)≠0) (hd : DomainLaw K) (F G : Nat→S) (ord : Nat→Nat)
    (hf : ∀i,HasXOrder (F i) 0) (hg : ∀i,HasXOrder (G i) 0)
    (hgap : ∀i,F i≠G i→HasXOrder (F i-G i) (ord i))
    (I : List Nat) (unique : I.Pairwise (fun i j=>ord i≠ord j)) :
    (indexedUnits F I=indexedUnits G I ∧ ∀i∈I,F i=G i) ∨
    ∃i,i∈I ∧ F i≠G i ∧ HasXOrder (indexedUnits F I-indexedUnits G I) (ord i) ∧
      ∀j∈I,F j≠G j→ord i≤ord j := by
  induction I with
  | nil=>exact Or.inl ⟨rfl,by simp⟩
  | cons a I ih=>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp unique
    rcases ih tail with ⟨eq,all⟩|⟨i,im,ne,loc,least⟩
    · by_cases h:F a=G a
      · apply Or.inl;exact ⟨by rw [indexedUnits,indexedUnits,h,eq],by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro h all⟩
      · refine Or.inr ⟨a,List.mem_cons_self,h,?_,?_⟩
        · rw [indexedUnits,indexedUnits,eq,←sub_mul]
          simpa only [Nat.add_zero] using hasXOrder_mul hd (hgap a h) (units_order one hd hg I)
        · intro j mem neq;rcases List.mem_cons.mp mem with rfl|m;exact Nat.le_refl _;exact False.elim (neq (all j m))
    · by_cases h:F a=G a
      · refine Or.inr ⟨i,List.mem_cons_of_mem _ im,ne,?_,?_⟩
        · rw [indexedUnits,indexedUnits,h,←mul_sub];simpa only [Nat.zero_add] using hasXOrder_mul hd (hg a) loc
        · intro j mem neq;rcases List.mem_cons.mp mem with rfl|m;exact False.elim (neq h);exact least j m neq
      · have first : HasXOrder ((F a-G a)*indexedUnits F I) (ord a):=by
          simpa only [Nat.add_zero] using hasXOrder_mul hd (hgap a h) (units_order one hd hf I)
        have rest : HasXOrder (G a*(indexedUnits F I-indexedUnits G I)) (ord i):=by
          simpa only [Nat.zero_add] using hasXOrder_mul hd (hg a) loc
        have sum:=min_order first rest (head i im)
        rw [←correction] at sum
        by_cases small : ord a≤ord i
        · rw [Nat.min_eq_left small] at sum
          refine Or.inr ⟨a,List.mem_cons_self,h,sum,?_⟩
          intro j mem neq;rcases List.mem_cons.mp mem with rfl|m;exact Nat.le_refl _;exact Nat.le_trans small (least j m neq)
        · rw [Nat.min_eq_right (by omega)] at sum
          refine Or.inr ⟨i,List.mem_cons_of_mem _ im,ne,sum,?_⟩
          intro j mem neq;rcases List.mem_cons.mp mem with rfl|m;omega;exact least j m neq

private theorem variance_pos {a b:Nat} (ne:a≠b) : 0<variance a b:=by unfold variance;omega

noncomputable def pExponent (p n : Nat) : Nat := by
  classical
  exact if h:∃j,∃u,¬p∣u ∧ n=p^j*u then h.choose else 0

private theorem pExponent_spec {p n:Nat} (hp:1<p) (pn:0<n) :
    ∃u,¬p∣u ∧ n=p^pExponent p n*u := by
  have h : ∃j,∃u,¬p∣u ∧ n=p^j*u:=Carlitz.Analytic.Leading.prime_part hp pn
  rw [pExponent,dif_pos h];exact h.choose_spec

/-- Through a specified precision bound, two products of the factors
(1−x^(q^(i+1)−1)) with natural exponents can agree only when each
individual exponent difference starts past that bound. -/
theorem all_net_exponents {p q : Nat} (fr : Frobenius S p) (ch : HasCharacteristic p K)
    (one : (1:K)≠0) (hd : DomainLaw K) (hq : 1<q) (dp : p∣q)
    (a b : Nat→Nat) (I : List Nat) (distinct : I.Nodup) (C : Nat)
    (agree : ∀j,j≤C→(indexedUnits (fun i=>binUnit (K:=K) (q^(i+1)-1) (a i)) I).coeff j=
      (indexedUnits (fun i=>binUnit (K:=K) (q^(i+1)-1) (b i)) I).coeff j)
    (i : Nat) (im : i∈I) (ne : a i≠b i) :
    let v:=pExponent p (variance (a i) (b i)); p^v∣variance (a i) (b i) ∧ C<(q^(i+1)-1)*p^v := by
  let base:=fun j=>q^(j+1)-1
  let F:=fun j=>binUnit (K:=K) (base j) (a j)
  let G:=fun j=>binUnit (K:=K) (base j) (b j)
  let v:=fun j=>pExponent p (variance (a j) (b j))
  let d:=fun j=>base j*p^(v j)
  have positive (j : Nat) : 0<base j:=by
    have r : q≤q^(j+1):=by simpa using Nat.pow_le_pow_right (show 0<q by omega) (show 1≤j+1 by omega)
    dsimp [base];omega
  have o (j : Nat) (different : a j≠b j) : HasXOrder (F j-G j) (d j):=by
    obtain ⟨u,nd,sz⟩:=pExponent_spec fr.size (variance_pos different)
    exact binUnit_difference fr ch one hd (positive j) nd sz
  have sj : I.Pairwise (fun i j=>d i≠d j):=by
    apply List.Pairwise.imp _ distinct
    intro c e ce eq
    have inj:=twoNode_first_degree_injective fr.size hq dp (by omega : 0<c+1) (by omega : 0<e+1) (show base c*p^(v c)=base e*p^(v e) from eq)
    exact ce (by omega)
  have neq : F i≠G i:=by
    intro eq
    have nz:=(o i ne).2
    rw [eq,sub_eq_add_neg,add_neg] at nz;exact nz rfl
  obtain ⟨u,_,ex⟩:=pExponent_spec fr.size (variance_pos ne)
  refine ⟨⟨u,ex⟩,?_⟩
  rcases least_unit_difference one hd F G d (fun j=>binUnit_constant one (positive j) _) (fun j=>binUnit_constant one (positive j) _)
    (fun j h=>o j (fun eq=>h (congrArg (binUnit (K:=K) (base j)) eq))) I sj with ⟨_,all⟩|⟨k,_,_,ord,least⟩
  · exact False.elim (neq (all i im))
  · have big : C<d k:=by
      by_cases hi:C<d k
      · exact hi
      · apply False.elim;apply ord.2
        change (indexedUnits F I).coeff (d k)-(indexedUnits G I).coeff (d k)=0
        rw [show (indexedUnits F I).coeff (d k)=(indexedUnits G I).coeff (d k) from agree _ (by omega),sub_eq_add_neg,add_neg]
    exact Nat.lt_of_lt_of_le big (least i im neq)

end MZV.ThakurGauss
