import ThakurActualSymbol
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {K:Type u} {E:Type v} [CutoffRing K] [CutoffRing E]
private local instance {R:Type w} [CutoffRing R]:Std.Associative (fun a b:R=>a*b) := ⟨mul_assoc⟩
private local instance {R:Type w} [CutoffRing R]:Std.Commutative (fun a b:R=>a*b) := ⟨mul_comm⟩

private theorem initial_word (one:(1:E)≠0) (ed:DomainLaw E) (w:List Nat) (c:Nat→Series E) (l:Nat→Nat) (lead:Nat→E)
    (good:∀i∈w,Initial (c i) (l i) (lead i)) :
    Initial (wordValue c w) (total l w) (wordValue lead w) := by
  induction w with
  | nil=>exact Initial.one one
  | cons i w ih=>exact (good i (by simp)).mul ed (ih (fun j h=>good j (by simp [h])))

theorem sym_low (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (one:(1:K)≠0) (hd:DomainLaw K) (d k v:Nat)
    (cost:degreeOrder A one hd (k+1) d=d*(k+1)+v+gamma A.elems.length d) {i:Nat}
    (nz:symMass K A.elems.length d k i≠0) :
    v≤total (slope A.elems.length d) (symRep A.elems.length d k i) := by
  have h:=packet_monomial_bound A hp size hq one hd d k i nz
  change degreeOrder A one hd (k+1) d≤d*(k+1)+total (slope A.elems.length d) (symRep A.elems.length d k i)+gamma A.elems.length d at h
  omega

/-- The coefficient model and the genuine chart use exactly the same
homogeneous layer. Terms of smaller cost have zero multiplicity. -/
theorem model_layer (C:ScalarMap K E) {q:Nat} (hq:1<q) (eo:(1:E)≠0) (ed:DomainLaw E) (d k v:Nat)
    (c:Nat→Series E) (h:Nat→E) (good:∀i,i≤d+k→Initial (c i) (slope q d i) (h i))
    (low:∀i,symMass K q d k i≠0→v≤total (slope q d) (symRep q d k i)) :
    let P:=trace (symWords q d k) (wordValue c)
    (∀j,j<v→P.coeff j=0) ∧ P.coeff v=sym C q d k v h := by
  let V:=comp constants C
  let r:=symRep q d k
  let m:=symMass K q d k
  let values:=fun i=>V.cast (m i)*wordValue c (r i)
  have all:trace (symWords q d k) (wordValue c)=degreeSum values (symSize q d k):=table_collect V hq d k c
  have active (i:Nat) (nz:m i≠0):Initial (wordValue c (r i)) (total (slope q d) (r i)) (wordValue h (r i)):=
    initial_word eo ed _ c _ h (fun j hj=>good j ((sym_rep_hit hq nz).2 j hj))
  have cf (i j:Nat):(values i).coeff j=C.cast (m i)*(wordValue c (r i)).coeff j:=by
    change (monomial 0 (C.cast (m i))*_).coeff j=_
    rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
  dsimp only;rw [all];constructor
  · intro j lo;rw [sum_coeff,degree_eq _ (g:=fun _=>0),ds_zero]
    intro i _;rw [cf];by_cases z:m i=0
    · rw [z,C.zero,zero_mul]
    · rw [(active i z).ord.1 j (Nat.lt_of_lt_of_le lo (low i z)),mul_zero]
  · rw [sum_coeff];apply degree_eq;intro i _;rw [cf]
    change _=if total (slope q d) (r i)=v then C.cast (m i)*wordValue h (r i) else 0
    by_cases z:m i=0
    · rw [z,C.zero,zero_mul,zero_mul,ite_self]
    · by_cases s:total (slope q d) (r i)=v
      · rw [if_pos s,←s,(active i z).lead]
      · rw [if_neg s,(active i z).ord.1 v (by have:=low i z;change v≤total (slope q d) (r i) at this;omega),mul_zero]

theorem sym_weight (C:ScalarMap K E) {q:Nat} (hq:1<q) (d k v:Nat) (c:Nat→E) (u:E):
    sym C q d k v (fun i=>powK u (q^i)*c i)=powK u k*sym C q d k v c := by
  have w (ls:List Nat):wordValue (fun i=>powK u (q^i)*c i) ls=powK u (total (fun i=>q^i) ls)*wordValue c ls:=by
    induction ls with
    | nil=>change 1=1*1;rw [one_mul]
    | cons i ls ih=>rw [wordValue,ih,total,FieldMoments.pow_add,wordValue];ac_rfl
  unfold sym;rw [←ds_times];apply degree_eq;intro i _
  by_cases nz:symMass K q d k i=0
  · rw [nz,C.zero,zero_mul,zero_mul,ite_self,mul_zero]
  · split
    · rw [w,(sym_rep_hit hq nz).1];ac_rfl
    · rw [mul_zero]

end MZV.ThakurGauss
