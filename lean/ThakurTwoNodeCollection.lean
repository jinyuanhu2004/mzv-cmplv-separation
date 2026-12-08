import ThakurTwoNodeEvaluation
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K]
local notation "S" => Series K
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

private theorem indexed_congr {F G : Nat→S} (I:List Nat) (e:∀i∈I,F i=G i) :
    indexedUnits F I=indexedUnits G I := by
  induction I with
  | nil=>rfl
  | cons i I ih=>rw [indexedUnits,indexedUnits,e i (List.mem_cons_self ..),ih (fun j hj=>e j (List.mem_cons_of_mem i hj))]

private theorem indexed_mul (F G:Nat→S) (I:List Nat) :
    indexedUnits (fun i=>F i*G i) I=indexedUnits F I*indexedUnits G I := by
  induction I with
  | nil=>exact (mul_one _).symm
  | cons i I ih=>change (F i*G i)*indexedUnits (fun j=>F j*G j) I=(F i*indexedUnits F I)*(G i*indexedUnits G I)
                 rw [ih];ac_rfl

private theorem indexed_one {F:Nat→S} (I:List Nat) (units:∀i∈I,F i=1) : indexedUnits F I=1 := by
  induction I with
  | nil=>rfl
  | cons i I ih=>rw [indexedUnits,units i (List.mem_cons_self ..),one_mul,ih (fun j hj=>units j (List.mem_cons_of_mem i hj))]

def deltaN (i n j:Nat):Nat:=if j=i then n else 0

private theorem indexed_single (b : Nat→Nat) (I:List Nat) (uniq:I.Nodup) (i n:Nat) (mem:i∈I) :
    indexedUnits (fun j=>binUnit (K:=K) (b j) (deltaN i n j)) I=binUnit (b i) n := by
  induction I with
  | nil=>simp at mem
  | cons j I ih=>
    obtain ⟨ne,nd⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|im
    · rw [indexedUnits]
      have h:=indexed_one (K:=K) (F:=fun l=>binUnit (b l) (deltaN i n l)) I (fun k km=>by
        change binUnit (b k) (if k=i then n else 0)=1
        rw [if_neg (by intro (eq:k=i);exact ne (eq ▸ km))];rfl)
      rw [h,mul_one,deltaN,if_pos rfl]
    · have ji : j≠i:=fun eq=>ne (eq ▸ im)
      rw [indexedUnits,ih nd im,show deltaN i n j=0 from if_neg ji]
      exact one_mul _

theorem indexed_bin_add (b A B:Nat→Nat) (I:List Nat) :
    indexedUnits (fun i=>binUnit (K:=K) (b i) (A i+B i)) I=
    indexedUnits (fun i=>binUnit (b i) (A i)) I*indexedUnits (fun i=>binUnit (b i) (B i)) I := by
  rw [←indexed_mul]
  apply indexed_congr;intro i _;exact FieldMoments.pow_add .. 

theorem grouped_powers (b h : Nat→Nat) (I:List Nat) (nd:I.Nodup) (J:List Nat)
    (inside:∀i∈J,i∈I) :
    indexedUnits (fun i=>binUnit (K:=K) (b i) (h i)) J=
    indexedUnits (fun j=>binUnit (b j) (J.count j*h j)) I := by
  induction J with
  | nil=>symm;apply indexed_one;intro j _;simp only [List.count_nil,Nat.zero_mul];rfl
  | cons i J ih=>
    have e j : (i::J).count j*h j=deltaN i (h i) j+J.count j*h j:=by
      by_cases eq:j=i
      · subst j;simp only [List.count_cons,beq_self_eq_true,if_true,deltaN,Nat.add_mul,Nat.one_mul];omega
      · simp [List.count_cons,Ne.symm eq,eq,deltaN]
    simp only [e,indexed_bin_add]
    rw [indexedUnits,indexed_single b I nd i _ (inside i (List.mem_cons_self ..)),ih (fun j hj=>inside j (List.mem_cons_of_mem i hj))]

private theorem indexed_map (F : Nat→S) (f : Nat→Nat) (J:List Nat) :
    indexedUnits F (J.map f)=indexedUnits (fun i=>F (f i)) J := by
  induction J with
  | nil=>rfl
  | cons i J ih=>rw [List.map_cons,indexedUnits,indexedUnits,ih]

theorem shifted_count (J:List Nat) (i:Nat) : (J.map Nat.succ).count (i+1)=J.count i := by
  induction J with
  | nil=>rfl
  | cons a J ih=>simp [List.count_cons,ih]

/-- Regroup the two finite node products on the common list of binomials,
with three explicit contributions from the singleton and the two nodes. -/
theorem normalized_net_products (q M c : Nat) (J : List Nat) (bound : ∀i∈J,i≤M) :
    let I:=List.range (M+2);let b:=fun i=>q^(i+1)-1
    let a:=fun i=>deltaN 1 (q^M*c) i+J.count i*q^(M-i)
    let t:=fun i=>(J.map Nat.succ).count i*q^(M-(i-1))
    indexedUnits (fun i=>binUnit (K:=K) (b i) (a i)) I=
      binUnit (q^2-1) (q^M*c)*indexedUnits (fun i=>binUnit (q^(i+1)-1) (q^(M-i))) J ∧
    indexedUnits (fun i=>binUnit (K:=K) (b i) (t i)) I=
      indexedUnits (fun i=>binUnit (q^(i+2)-1) (q^(M-i))) J := by
  dsimp only
  let I:=List.range (M+2)
  let b:=fun i=>q^(i+1)-1
  have mem (i : Nat) (h:i<M+2):i∈I:=List.mem_range.mpr h
  have nd : I.Nodup:=List.nodup_range
  constructor
  · rw [indexed_bin_add,indexed_single _ _ nd 1 _ (mem _ (by omega)),←grouped_powers _ _ _ nd J (fun i hi=>mem i (by have :=bound i hi;omega))]
  · have inside : ∀i∈J.map Nat.succ,i∈I:=by
      intro i hi;obtain ⟨k,memK,rfl⟩:=List.mem_map.mp hi;exact mem _ (by have :=bound k memK;omega)
    rw [←grouped_powers _ _ _ nd _ inside,indexed_map]
    apply indexed_congr;intro i _
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

end MZV.ThakurGauss
