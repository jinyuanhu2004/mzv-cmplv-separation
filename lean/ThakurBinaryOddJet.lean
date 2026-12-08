import ThakurBinaryDigitGaps
import BinaryGrowth
import ThakurBinaryEvenHead

namespace MZV.BinaryGrowth
open Thakur CutoffRing Carlitz Thakur.Binary Joint
open ThakurVisibility.BinaryShape (lowExp low_exp)

private theorem config_swap {d : Nat} (ws : List Nat) :
    let g:=greedy (d+2) (ws.length+2)
    let t:=(d+1)::(d+2)::greedy d ws.length
    t∈configs (d+2) (ws.length+2) ∧ (Covers (d+2) g→Covers (d+2) t) := by
  have cf:=(mem_configs ..).mp (greedy_mem_configs d ws.length)
  refine ⟨(mem_configs ..).mpr ⟨by simp [cf.1],?_⟩,?_⟩
  · intro j h;simp only [List.mem_cons] at h
    exact h.elim (fun e=>by omega) (fun a=>a.elim (fun e=>by omega) (fun v=>Nat.le_trans (cf.2 _ v) (by omega)))
  · intro h j jp je
    have mem:=h j jp je
    change j∈(d+2)::(d+1)::greedy d ws.length at mem
    simp only [List.mem_cons] at mem ⊢
    exact mem.elim (fun a=>Or.inr (Or.inl a)) (fun a=>a.elim Or.inl (fun a=>Or.inr (Or.inr a)))

/-- At the odd prefix weight, all offsets below L are determined by two
assignments. This avoids a determinant expansion of the truncated jet. -/
theorem odd_digit_jet {L d : Nat} (ws : List Nat) (pL : 1<L) (gaps : Gaps L L ws)
    (len : d≤ws.length) (j : Nat) (jl : j<L) :
    let W:=1::L::ws;let m:=cost W (greedy (d+2) W.length)
    (digitSum (d+2) W).coeff (m+j)=(if j=0 ∨ j=L-1 then 1 else 0) := by
  classical
  let W:=1::L::ws;let D:=d+2;let g:=greedy D W.length
  let t:=(d+1)::(d+2)::greedy d ws.length
  let m:=cost W g
  let N:=m+j;let C:=configs D W.length
  let F:=fun l : List Nat=>if N=cost W l then (if Covers D l then (1:B) else 0) else 0
  have expansion:(digitSum D W).coeff N=sumOver C F := by
    unfold digitSum;rw [expand_monic_sum,sum_coeff];apply sum_congr
    intro i _;by_cases h:Covers D i
    · rw [dif_pos h];change (if N=cost W i then (1:B) else 0)=_;simp only [F,if_pos h]
    · rw [dif_neg h];change (if N=cost W i then (0:B) else 0)=_;simp only [F,if_neg h,ite_self]
  have gc:g∈C:=greedy_mem_configs ..;have cv:Covers D g:=greedy_covers (by dsimp [D,W];simp;omega)
  have tc:t∈C:=(config_swap ws).1;have tv:Covers D t:=(config_swap ws).2 cv
  have et:cost W t=m+(L-1):=swapped_cost L d ws (by omega)
  have only (l : List Nat) (lc:l∈C) (nz:F l≠0) : (l=g ∧ j=0) ∨ (l=t ∧ j=L-1):=by
    by_cases eq:N=cost W l
    · by_cases cover:Covers D l
      · have b:cost W l<m+L:=by change m+j=cost W l at eq;omega
        rcases odd_first_two pL gaps lc cover b with gr|tr
        · left;have eg:l=g:=gr;exact ⟨eg,by rw [eg] at eq;change m+j=m at eq;omega⟩
        · right;have et':l=t:=tr;exact ⟨et',by rw [et',et] at eq;change m+j=m+(L-1) at eq;omega⟩
      · exact False.elim (nz (by simp only [F,if_pos eq,if_neg cover]))
    · exact False.elim (nz (by simp only [F,if_neg eq]))
  change (digitSum D W).coeff N=_
  rw [expansion]
  by_cases z:j=0
  · have eq:N=cost W g:=by change m+j=m;omega
    rw [if_pos (Or.inl z),sum_only (configs_nodup D W.length) gc F (fun l hl ne=>
      Classical.byContradiction (fun h=> (only l hl h).elim (fun e=>ne e.1) (fun e=>by omega)))]
    simp [F,eq,cv]
  by_cases edge:j=L-1
  · have eq:N=cost W t:=by change m+j=cost W t;rw [et,edge]
    rw [if_pos (Or.inr edge),sum_only (configs_nodup D W.length) tc F (fun l hl ne=>
      Classical.byContradiction (fun h=> (only l hl h).elim (fun e=>z e.2) (fun e=>ne e.1)))]
    simp [F,eq,tv]
  rw [if_neg (fun h=>h.elim z edge)]
  exact sum_all_zero C F (fun l hl=>Classical.byContradiction (fun h=> (only l hl h).elim (fun e=>z e.2) (fun e=>edge e.2)))

private theorem transported_digits (l n : Nat) (ws : List Nat)
    (h : ∀a : List B, seriesPow (denominator a) n=digitProduct a ws) (a : List B) :
    seriesPow (denominator a) (2^l*n)=digitProduct a (ws.map (2^l*·)) := by
  induction l with
  | zero=>simpa using h a
  | succ l ih=>
    rw [Nat.pow_succ',Nat.mul_assoc,pow_double,ih,product_square,List.map_map]
    apply congrArg (digitProduct a);apply List.map_congr_left;intro x _
    simp only [Function.comp_apply,Nat.mul_assoc]

private theorem scaled_gaps (L last : Nat) (ws : List Nat) (sort : ws.Pairwise (·<·))
    (lo : ∀x∈ws,last<x) : Gaps L (L*last) (ws.map (L*·)) := by
  induction ws generalizing last with
  | nil=>trivial
  | cons w ws ih=>
    have pair:=List.pairwise_cons.mp sort
    have hl:last+1≤w:=lo _ (List.mem_cons_self ..)
    exact ⟨by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left L hl,ih w pair.2 pair.1⟩

private theorem jet_digits {s l u : Nat} (e : s+1=2^l*(2*u+1)) (pL : 1<2^l) (m : Nat) (big : u+1≤2^m) :
    let M:=l+1+m;let L:=2^l
    ∃ws, (1::L::ws).Pairwise (·<·) ∧ Gaps L L ws ∧
      (∀w∈1::L::ws,0<w) ∧
      ∀a : List B,seriesPow (denominator a) (2^M-s)=digitProduct a (1::L::ws) := by
  let L:=2^l;let n:=2^m-(u+1)
  have eq : 2^(l+1+m)-s=1+L*(1+2*n) := by
    have v:1+2*n+(2*u+1)=2*2^m:=by dsimp [n];omega
    have mul:=congrArg (L*·) v
    change L*((1+2*n)+(2*u+1))=L*(2*2^m) at mul
    rw [Nat.mul_add] at mul
    rw [Nat.pow_add,Nat.pow_succ]
    change s+1=L*(2*u+1) at e
    change L*(1+2*n)+L*(2*u+1)=L*(2*2^m) at mul
    rw [Nat.mul_assoc];change L*(2*2^m)-s=1+L*(1+2*n);omega
  obtain ⟨ds,sort,pos,h⟩:=finite_digits n
  let ws:=ds.map (2^(l+1)*·)
  have gaps : Gaps L L ws := by
    have si : (ds.map (2*·)).Pairwise (·<·):=List.pairwise_map.mpr (sort.imp (by intro x y h;omega))
    have lo : ∀x∈ds.map (2*·),1<x:=by intro x h;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h;have:=pos a ha;omega
    have tg:=scaled_gaps L 1 _ si lo
    have eqm:(ds.map (2*·)).map (L*·)=ws:=by
      rw [List.map_map];apply List.map_congr_left;intro i _;dsimp [L,ws];rw [Nat.pow_succ,Nat.mul_assoc]
    rwa [eqm,Nat.mul_one] at tg
  have positive : ∀ w∈ws,L<w:=by
    intro w hw;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hw
    have p:=pos a ha;have bound:=Nat.le_mul_of_pos_right (2^(l+1)) p
    dsimp [L];rw [Nat.pow_succ] at bound ⊢;omega
  have inc : ws.Pairwise (·<·):=List.pairwise_map.mpr (sort.imp (fun h=>Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))))
  refine ⟨ws,List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨positive,inc⟩⟩,gaps,?_,?_⟩
  · intro a ha;exact (List.mem_cons.mp ha).elim (fun eq=>eq ▸ pL) (fun h=>Nat.lt_trans pL (positive a h))
  · intro a ha;rcases List.mem_cons.mp ha with rfl|hm
    · decide
    · exact (List.mem_cons.mp hm).elim (fun h=>h ▸ (Nat.pow_pos (by decide))) (fun h=>Nat.lt_trans (Nat.zero_lt_of_lt pL) (positive a h))
  · intro a
    have tail:=transported_digits (l+1) n ds h a
    have single:=transported_digits l 1 [1] (fun a=>by
      change _*(seriesPow _ 0)=_*1;rw [digitDen_one];rfl) a
    change seriesPow (denominator a) (2^(l+1+m)-s)=_
    rw [eq,Nat.mul_add,Nat.mul_one,show L*(2*n)=2^(l+1)*n by dsimp[L];rw [Nat.pow_succ,Nat.mul_assoc],pow_add,pow_add,tail]
    change _=digitDen a 1*(digitDen a L*digitProduct a ws)
    rw [digitDen_one,show seriesPow (denominator a) 1=denominator a from mul_one _]
    simpa [digitProduct,Nat.mul_one,mul_one,L,ws] using congrArg (fun k:S=>denominator a*(k*digitProduct a ws)) single

/-- An intrinsic jet of the actual binary degree sum. For every odd weight
s with L the first nontrivial missing digit and every d≥2, its normalized
low coefficients are exactly 1+x^(L−1) modulo x^L. -/
theorem odd_power_sum_jet {s l u : Nat} (sp : 0<s) (eq : s+1=2^l*(2*u+1)) (pL : 1<2^l) (d j : Nat) (jl : j<2^l) :
    let v:=degreeOrder alphabet (by decide) (by decide : DomainLaw B) s (d+2)
    (powerSum alphabet (d+2) s).coeff (v+j)=(if j=0 ∨ j=2^l-1 then 1 else 0) := by
  let v:=degreeOrder alphabet (by decide) (by decide : DomainLaw B) s (d+2)
  let m:=s+u+v+j+2;let M:=l+1+m;let L:=2^l
  have big:m<2^M:=Nat.lt_of_le_of_lt (by dsimp[M];omega) (Nat.lt_two_pow_self (n:=M))
  obtain ⟨ws,sort,gaps,pos,he⟩:=jet_digits eq pL m (by have:=Nat.lt_two_pow_self (n:=m);dsimp [m] at *;omega)
  let W:=1::L::ws
  have sm:s≤2^M:=by dsimp[m] at big;omega
  have ord : HasXOrder (powerSum alphabet (d+2) s) v:=degreeOrder_spec alphabet (by decide) (by decide : DomainLaw B) sp _
  have vm:v<2^M:=by dsimp[m] at big;omega
  have costEq:=degree_order_formula sm vm ord pos sort he
  let c:=cost W (greedy (d+2) W.length)
  change v=(d+2)*s+c at costEq
  have small:c+j<2^M:=by dsimp[m] at big;omega
  have hjet:=powerSum_jet sm W he (d+2) c (by omega)
  rw [←costEq] at hjet
  have len:=enough_digits (fun hz=>ord.2 (hjet.trans hz))
  change d+2≤ws.length+2 at len
  have result:=odd_digit_jet ws pL gaps (by omega : d≤ws.length) j jl
  change (digitSum (d+2) W).coeff (c+j)=_ at result
  change (powerSum alphabet (d+2) s).coeff (v+j)=_
  rw [costEq,Nat.add_assoc,powerSum_jet sm W he (d+2) (c+j) small];exact result

end MZV.BinaryGrowth
