import ThakurGaussTags
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients Packets
variable {K : Type u} [CutoffRing K]

def wordValue (c : Nat→K) : List Nat→K
  | [] => 1
  | i::w => c i*wordValue c w

def blocks (q k : Nat) (t : Nat→List (List Nat)) : Nat→List (List Nat)
  | 0 => []
  | i+1 => blocks q k t i ++ if q^i≤k then (t (k-q^i)).map (i::·) else []

def wordTable (q H : Nat) : Nat→Nat→List (List Nat)
  | 0,k => if k=0 then [[]] else []
  | t+1,k => (if k=0 then [[]] else [])++blocks q k (wordTable q H t) H

private theorem trace_join {α : Type v} (a b : List α) (f : α→K) :
    trace (a++b) f=trace a f+trace b f := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons x a ih => change f x+trace (a++b) f=(f x+trace a f)+trace b f;rw [ih,add_assoc]

theorem blocks_sum (q k H : Nat) (t : Nat→List (List Nat)) (c : Nat→K) :
    trace (blocks q k t H) (wordValue c)=
    degreeSum (fun i=>if q^i≤k then c i*trace (t (k-q^i)) (wordValue c) else 0) H := by
  induction H with
  | zero => rfl
  | succ i ih =>
    rw [blocks,trace_join,ih,degreeSum]
    by_cases l : q^i≤k
    · rw [if_pos l,if_pos l,trace_map];change _+trace _ (fun w=>c i*wordValue c w)=_;rw [trace_mul]
    · rw [if_neg l,if_neg l];rfl

def geometric (x : K) : Nat→K
  | 0 => 1
  | t+1 => 1+x*geometric x t

private theorem lift_X (c : K) (n : Nat) : constants.cast c*X n=monomial n c := by
  apply Series.ext;funext i
  change (monomial 0 c*monomial n 1).coeff i=_
  rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
  change c*(if i=n then 1 else 0)=(if i=n then c else 0)
  split <;> first | exact mul_one _ | exact mul_zero _

theorem linear_convolution (q : Nat) (c : Nat→K) (H : Nat) (g : Series K) (k : Nat) :
    (linear q (fun i=>constants.cast (c i)) (X 1) H*g).coeff k=
      degreeSum (fun i=>if q^i≤k then c i*g.coeff (k-q^i) else 0) H := by
  induction H with
  | zero => rw [linear,degreeSum,zero_mul];rfl
  | succ i ih =>
    change ((linear q _ (X 1) i+constants.cast (c i)*iterate q (X 1) i)*g).coeff k=_
    rw [add_mul,iterate_power,Xpow,Nat.one_mul,lift_X]
    change (linear q _ (X 1) i*g).coeff k+(monomial (q^i) (c i)*g).coeff k=_
    rw [ih,monomial_mul_coeff];rfl

theorem geometric_words (q H t : Nat) (c : Nat→K) (k : Nat) :
    (geometric (linear q (fun i=>constants.cast (c i)) (X 1) H) t).coeff k=
    trace (wordTable q H t k) (wordValue c) := by
  have one (j : Nat) : (1:Series K).coeff j=trace (if j=0 then [[]] else []) (wordValue c) := by
    change (if j=0 then 1 else 0)=_
    by_cases e : j=0
    · rw [if_pos e,if_pos e];exact (add_zero _).symm
    · rw [if_neg e,if_neg e];rfl
  induction t generalizing k with
  | zero => exact one k
  | succ t ih =>
    rw [wordTable,trace_join,blocks_sum]
    change (1:Series K).coeff k+(linear q (fun i=>constants.cast (c i)) (X 1) H*geometric (linear q (fun i=>constants.cast (c i)) (X 1) H) t).coeff k=_
    rw [one,linear_convolution];congr 1
    apply degree_eq;intro i _;dsimp only;split
    · rw [ih]
    · rfl

theorem interpolator_words {q : Nat} (hq : 1<q) (nodes : Nodes K q) (y : K) (H t k : Nat)
    (tk : k≤t) (kh : k<H) :
    interpolator nodes y k=trace (wordTable q H t k) (wordValue (g nodes y)) := by
  induction t generalizing k with
  | zero =>
    have eq : k=0 := by omega
    rw [eq,interpolator,if_pos rfl,wordTable,if_pos rfl];exact (add_zero _).symm
  | succ t ih =>
    rw [wordTable,trace_join,blocks_sum,interpolator]
    by_cases eq : k=0
    · subst k;rw [if_pos rfl,if_pos rfl]
      have z (i : Nat) : ¬q^i≤0 := by have := Nat.pow_pos (n:=i) (show 0<q by omega);omega
      simp only [if_neg (z _),ds_zero,add_zero];exact (add_zero _).symm
    · rw [if_neg eq,if_neg eq,show trace ([] : List (List Nat)) _=(0:K) from rfl,zero_add]
      let v := fun i=>if q^i≤k then g nodes y i*trace (wordTable q H t (k-q^i)) (wordValue (g nodes y)) else 0
      have pad (j : Nat) (ge : k+1≤j) : degreeSum v j=degreeSum v (k+1) := by
        induction j with
        | zero => omega
        | succ j hj =>
          by_cases e : j+1=k+1
          · rw [e]
          · have grow : j<q^j := Nat.lt_pow_self hq
            rw [degreeSum,show v j=0 from if_neg (by omega),add_zero,hj (by omega)]
      change _=degreeSum v H;rw [pad H (by omega)]
      apply degree_eq;intro i _
      have pos := Nat.pow_pos (n:=i) (show 0<q by omega)
      by_cases h : q^i≤k
      · rw [dif_pos ⟨pos,h⟩];dsimp only [v];rw [if_pos h,ih _ (by omega) (by omega)]
      · rw [dif_neg (by omega)];exact (if_neg h).symm

theorem mem_table {q H t k : Nat} (hq : 1<q) {w : List Nat} (hw : w∈wordTable q H t k) :
    total (fun i=>q^i) w=k ∧ w.length≤k ∧ ∀i∈w,i<H := by
  have visit {k m : Nat} {a : Nat→List (List Nat)} {ls : List Nat} (h : ls∈blocks q k a m) :
      ∃i, i<m ∧ q^i≤k ∧ ∃tail∈a (k-q^i),ls=i::tail := by
    induction m with
    | zero => contradiction
    | succ m ih =>
      rw [blocks,List.mem_append] at h
      rcases h with old|new
      · obtain ⟨i,b,rest⟩ := ih old;exact ⟨i,by omega,rest⟩
      · by_cases e : q^m≤k
        · rw [if_pos e,List.mem_map] at new;obtain ⟨l,hl,el⟩ := new;exact ⟨m,by omega,e,l,hl,el.symm⟩
        · rw [if_neg e] at new;contradiction
  have base {k : Nat} {w : List Nat} (h : w∈(if k=0 then [[]] else ([] : List (List Nat)))) :
      total (fun i=>q^i) w=k ∧ w.length≤k ∧ ∀i∈w,i<H := by
    by_cases e : k=0
    · simp_all [total]
    · simp_all
  induction t generalizing k w with
  | zero => exact base hw
  | succ t ih =>
    rw [wordTable,List.mem_append] at hw;rcases hw with small|big
    · exact base small
    · obtain ⟨i,il,ip,tail,ht,rfl⟩ := visit big
      obtain ⟨s,l,b⟩ := ih ht
      have pos := Nat.pow_pos (n:=i) (show 0<q by omega)
      refine ⟨by change q^i+total _ tail=k;omega,by simp only [List.length_cons];omega,?_⟩
      intro j hj;rcases List.mem_cons.mp hj with e|v
      · rwa [e]
      · exact b j v

end MZV.ThakurGauss
