import ThakurJointBinaryComparison
import ThakurBinaryBudgetProfiles

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz WordCuts CutoffRing Joint

noncomputable def stairs (W:Word) := minChainOrder cost W
noncomputable def level : Word → Nat
  | []=>0
  | [_]=>0
  | a::b::W=>next a+level (b::W)
noncomputable def heightSum (W:Word) := (W.map (Terminal.terminalOrder 2 2)).sum

theorem level_cons {W:Word} (nz:W≠[]) (a:Nat) : level (a::W)=next a+level W := by
  cases W with
  | nil=>exact False.elim (nz rfl)
  | cons b V=>rfl

theorem height_cons (a:Nat) (W:Word) : heightSum (a::W)=Terminal.terminalOrder 2 2 a+heightSum W:=rfl
theorem stairs_cons (a:Nat) (W:Word) : stairs (a::W)=cost a W.length+stairs W:=rfl

theorem stairs_real {K:Type u} [CutoffRing K] (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (size:A.elems.length=2) {W:Word} (pos:Positive W) : minChainOrder (degreeOrder A one hd) W=stairs W:=by
  induction W with
  | nil=>rfl
  | cons a W ih=>
    change degreeOrder A one hd a W.length+minChainOrder (degreeOrder A one hd) W=_
    rw [binary_cost A one hd size (pos a (by simp)),ih (fun z hz=>pos z (List.mem_cons_of_mem _ hz)),stairs_cons]

private theorem geom_ne (B r:Nat) : geometric 2 B r≠[]:=by cases r <;> simp [geometric]
private theorem geom_len (B r:Nat) : (geometric 2 B r).length=r+1:=by
  induction r generalizing B with
  | zero=>rfl
  | succ r ih=>simp [geometric,ih]

theorem order_power (i:Nat) : Terminal.terminalOrder 2 2 (2^i)=2*2^i:=
  Terminal.terminalOrder_power (by decide) (by decide) i

theorem next_cost {a:Nat} (i:Nat) (nx:next a=2^i) (r:Nat) :
    cost a (r+1)+2^i=2^(r+1)*2^i := by
  have ff (s:Nat) : after (2^i) s=2^(i+s):=by
    induction s with
    | zero=>rfl
    | succ s ih=>rw [after_succ,ih,next_dyadic,Nat.add_assoc]
  induction r with
  | zero=>simp only [cost,after,nx,Nat.zero_add,Nat.pow_one];omega
  | succ r ih=>
    have head : after a (r+1+1)=2^(r+1)*2^i:=by
      change after (next a) (r+1)=_;rw [nx,ff,Nat.pow_add,Nat.mul_comm]
    rw [cost,head,Nat.pow_succ' (m:=2) (n:=r+1),Nat.mul_assoc];omega

/-- Statistics of a geometric suffix; V is the rounded terminal letter. -/
theorem geometric_stairs (i r:Nat) :
    let B:=2^i;let V:=2^(r+1)*B;let W:=geometric 2 B r
    W.sum+B=V ∧ lastOrder W=V ∧ stairs W+V=r*V+2*B ∧ level W+2*B=V ∧ heightSum W=level W+V := by
  induction r generalizing i with
  | zero=>
    dsimp only;change (2^i+0)+2^i=2*2^i ∧ Terminal.terminalOrder 2 2 (2^i)=2*2^i ∧
      0+2*2^i=0*(2*2^i)+2*2^i ∧ 0+2*2^i=2*2^i ∧ Terminal.terminalOrder 2 2 (2^i)+0=0+2*2^i
    rw [order_power];omega
  | succ r ih=>
    let B:=2^i
    let W:=geometric 2 (2*B) r
    let V:=2^(r+1+1)*B
    have iv:=ih (i+1)
    dsimp only at iv ⊢
    have rise : 2^(r+1)*(2*B)=V:=by dsimp[V];rw [Nat.pow_succ 2 (r+1),Nat.mul_assoc]
    rw [Nat.pow_succ' (m:=2) (n:=i)] at iv
    change (W.sum+2*B=2^(r+1)*(2*B)) ∧ _ at iv
    change W.sum+2*B=2^(r+1)*(2*B) ∧ lastOrder W=2^(r+1)*(2*B) ∧
      stairs W+2^(r+1)*(2*B)=r*(2^(r+1)*(2*B))+2*(2*B) ∧ level W+2*(2*B)=2^(r+1)*(2*B) ∧
      heightSum W=level W+2^(r+1)*(2*B) at iv
    rw [rise] at iv
    change (B::W).sum+B=V ∧ lastOrder (B::W)=V ∧ stairs (B::W)+V=(r+1)*V+2*B ∧
      level (B::W)+2*B=V ∧ heightSum (B::W)=level (B::W)+V
    have nw:W≠[]:=geom_ne _ _
    have last:lastOrder (B::W)=lastOrder W:=by
      dsimp only[lastOrder];cases eq:W with
      | nil=>exact False.elim (nw eq)
      | cons x t=>rfl
    have ord:Terminal.terminalOrder 2 2 B=2*B:=order_power i
    have nx:next B=2*B:=by rw [show next B=2^(i+1) from next_dyadic i,Nat.pow_succ']
    have cf:=next_cost (i+1) (next_dyadic i) r
    rw [Nat.pow_succ' (m:=2) (n:=i)] at cf
    change cost B (r+1)+2*B=2^(r+1)*(2*B) at cf
    rw [rise] at cf
    rw [List.sum_cons,last,stairs_cons,level_cons nw,height_cons,ord,nx,show W.length=r+1 from geom_len _ _,Nat.succ_mul]
    obtain ⟨s,l,v,j,h⟩:=iv
    exact ⟨by omega,l,by omega,by omega,by omega⟩

/-- V=2^(r+1)B is the common terminal order. A filled tail begins
with (B,B), and an ordinary tail has its first rounding at B. -/
structure TailTable (W:Word) (B r:Nat) (filled:Bool) : Prop where
  length : W.length=r+2
  terminal : lastOrder W=2^(r+1)*B
  valuation : stairs W=if filled then (r+1)*(2^(r+1)*B) else r*(2^(r+1)*B)+B
  first : level W+(if filled then 0 else B)=2^(r+1)*B
  heights : heightSum W=level W+2^(r+1)*B

private theorem last_cons {W:Word} (ne:W≠[]) (a:Nat) : lastOrder (a::W)=lastOrder W:=by
  cases W with
  | nil=>exact False.elim (ne rfl)
  | cons x U=>rfl

private theorem before_geometric (a i r:Nat) (filled:Bool)
    (nx : next a=if filled then 2*2^i else 2^i) (hh:Terminal.terminalOrder 2 2 a=next a) :
    TailTable (a::geometric 2 (2^i) r) (2^i) r filled := by
  let B:=2^i;let V:=2^(r+1)*B;let W:=geometric 2 B r
  obtain ⟨_,last,vs,lv,ht⟩:=geometric_stairs i r
  change lastOrder W=V at last
  change stairs W+V=r*V+2*B at vs
  change level W+2*B=V at lv
  change heightSum W=level W+V at ht
  have ne:W≠[]:=geom_ne _ _
  have len:W.length=r+1:=geom_len _ _
  refine ⟨by change W.length+1=r+2;omega,(last_cons ne a).trans last,?_,?_,?_⟩
  · rw [stairs_cons,len];cases filled with
    | false=>have cf:=next_cost i nx r;change cost a (r+1)+B=V at cf;change cost a (r+1)+stairs W=r*V+B;omega
    | true=>
      have e:next a=2^(i+1):=by rw [Nat.pow_succ'];exact nx
      have cf:=next_cost (i+1) e r
      rw [Nat.pow_succ' (m:=2) (n:=i),show 2^(r+1)*(2*2^i)=2*V by dsimp[V,B];ac_rfl] at cf
      change cost a (r+1)+2*B=2*V at cf
      change cost a (r+1)+stairs W=(r+1)*V
      rw [Nat.succ_mul];omega
  · rw [level_cons ne,nx];cases filled <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      first | (change B+level W+B=V;omega) | (change 2*B+level W+0=V;omega)
  · rw [height_cons,hh,level_cons ne];change next a+heightSum W=next a+level W+V;omega

private theorem gap_round (b k:Nat) (less:b<k) :
    next (2^k-2^b)=2^k ∧ Terminal.terminalOrder 2 2 (2^k-2^b)=2^k := by
  obtain ⟨j,ej⟩:=Nat.exists_eq_add_of_le (show b+1≤k by omega)
  let g:=2^b;let M:=2^j
  have pg:0<g:=Nat.pow_pos (by decide)
  have pm:0<M:=Nat.pow_pos (by decide)
  have eq:2^k=g*(2*M):=by rw [ej,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc]
  have low:lowExp (2^k-2^b)=b:=by
    apply low_exp_eq (u:=2*M-1)
    · rw [eq];change 0<g*(2*M)-g
      have h:=Nat.mul_lt_mul_of_pos_left (show 1<2*M by omega) pg
      exact Nat.sub_pos_of_lt (by simpa only [Nat.mul_one] using h)
    · omega
    · rw [Nat.mul_sub,Nat.mul_one,eq]
  have half:2^(b+j)=g*M:=by rw [Nat.pow_add]
  have top:2^k=2^(b+j+1):=by congr 1;omega
  have doubled:2^k=2*(g*M):=by rw [eq];ac_rfl
  have big:g≤g*M:=Nat.le_mul_of_pos_right _ pm
  have round:=terminal_binary (a:=2^k-2^b) (n:=b+j)
    (by rw [half,doubled];change g*M≤2*(g*M)-g;omega)
    (by rw [←top];change 2^k-g<2^k;omega)
  refine ⟨?_,?_⟩
  · change 2^k-2^b+2^lowExp (2^k-2^b)=_;rw [low];exact Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [round,half,doubled]

private theorem triple_round (i:Nat) :
    next (3*2^i)=4*2^i ∧ Terminal.terminalOrder 2 2 (3*2^i)=4*2^i := by
  have p:0<2^i:=Nat.pow_pos (by decide)
  have lo:lowExp (3*2^i)=i:=low_exp_eq (by omega) (by decide : ¬2∣3) (Nat.mul_comm ..)
  have ot:=terminal_binary (n:=i+1) (a:=3*2^i) (by rw [Nat.pow_succ];omega) (by simp only [Nat.pow_succ];omega)
  change 3*2^i+2^lowExp (3*2^i)=_ ∧ _
  rw [lo,ot,Nat.pow_succ];omega

private theorem dyad_round (i:Nat) : next (2^i)=2*2^i:=by rw [next_dyadic,Nat.pow_succ']

private theorem cost_congr {a b:Nat} (nx:next a=next b) (n:Nat) : cost a n=cost b n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change cost a n+after (next a) n=cost b n+after (next b) n;rw [ih,nx]

/-- Replacing a nonterminal entry with the same first rounding and
the same dyadic interval preserves the full binary statistics. -/
private theorem second_stats {U:Word} (ne:U≠[]) {a b:Nat} (nx:next a=next b)
    (he:Terminal.terminalOrder 2 2 a=Terminal.terminalOrder 2 2 b) (c:Nat) (B r:Nat) (fill:Bool)
    (t:TailTable (c::a::U) B r fill) : TailTable (c::b::U) B r fill := by
  refine ⟨t.length,?_,?_,?_,?_⟩
  · rw [last_cons (by simp),last_cons ne]
    have x:=t.terminal;rw [last_cons (by simp),last_cons ne] at x;exact x
  · have x:=t.valuation;simp only [stairs_cons,List.length_cons] at x ⊢;rw [←cost_congr nx];exact x
  · have x:=t.first;simp only [level_cons (show a::U≠[] by simp),level_cons ne] at x
    simp only [level_cons (show b::U≠[] by simp),level_cons ne];rw [←nx];exact x
  · have x:=t.heights;simp only [height_cons,level_cons (show a::U≠[] by simp),level_cons ne] at x
    simp only [height_cons,level_cons (show b::U≠[] by simp),level_cons ne];rw [←nx,←he];exact x

private theorem last_replace (U:Word) {a b:Nat} (eq:Terminal.terminalOrder 2 2 a=Terminal.terminalOrder 2 2 b) :
    stairs (U++[a])=stairs (U++[b]) ∧ level (U++[a])=level (U++[b]) ∧ heightSum (U++[a])=heightSum (U++[b]) := by
  induction U with
  | nil=>exact ⟨rfl,rfl,by change _+0=_+0;rw [eq]⟩
  | cons z U ih=>
    simp only [List.cons_append,stairs_cons,List.length_append,List.length_cons,List.length_nil,
      level_cons (show U++[a]≠[] by simp),level_cons (show U++[b]≠[] by simp),height_cons,ih.1,ih.2.1,ih.2.2]
    trivial

private theorem last_table (U:Word) {a b B r:Nat} {fill:Bool}
    (eq:Terminal.terminalOrder 2 2 a=Terminal.terminalOrder 2 2 b) (t:TailTable (U++[a]) B r fill) :
    TailTable (U++[b]) B r fill := by
  obtain ⟨v,l,h⟩:=last_replace U eq
  refine ⟨by simpa only [List.length_append,List.length_cons,List.length_nil] using t.length,
    by rw [lastOrder_snoc,←eq,←lastOrder_snoc U a];exact t.terminal,v ▸ t.valuation,l ▸ t.first,?_⟩
  rw [←h,←l];exact t.heights

/-- The full binary classification table at every depth at least two.
The parameters assert in particular that the deficit is zero or a dyadic
power at most half of the initial scale. -/
structure MeasuredTail (W:Word) (i r g:Nat) (fill:Bool) : Prop extends TailTable W (2^i) r fill where
  mass : W.sum+g=2^(r+1)*2^i
  deficit : g=0 ∨ ∃j,g=2^j
  small : 2*g≤2^i
  filled_gap : fill=true→g=0

theorem binary_tail_table_with_shape {W:Word} (fam:DyadicFamily W) (deep:2≤W.length) :
    ∃i r g fill,MeasuredTail W i r g fill ∧ (fill=true→W=2^i::geometric 2 (2^i) r) := by
  have sat {T:Word} {i r:Nat} {fill:Bool} (t:TailTable T (2^i) r fill) (mass:T.sum=lastOrder T) :
      MeasuredTail T i r 0 fill:=⟨t,by rw [Nat.add_zero,mass,t.terminal],Or.inl rfl,Nat.zero_le _,fun _=>rfl⟩
  have two {i:Nat} : Terminal.terminalOrder 2 2 (2*2^i)=4*2^i:=by
    rw [←Nat.pow_succ',order_power,Nat.pow_succ];omega
  have four {i:Nat} : Terminal.terminalOrder 2 2 (4*2^i)=8*2^i:=by
    rw [show 4*2^i=2^(i+2) by rw [Nat.pow_succ,Nat.pow_succ];omega,order_power];simp only [Nat.pow_succ];omega
  have five {i:Nat} : Terminal.terminalOrder 2 2 (5*2^i)=8*2^i:=by
    have p:=Nat.pow_pos (by decide:0<2) (n:=i)
    rw [terminal_binary (n:=i+2) (by simp only [Nat.pow_succ];omega) (by simp only [Nat.pow_succ];omega)]
    simp only [Nat.pow_succ];omega
  cases fam with
  | singleton a=>simp at deep
  | canonical b k d less=>
    let T:=(2^k-2^b)::geometric 2 (2^k) d
    have rd:=gap_round b k less
    have row:=before_geometric (2^k-2^b) k d false rd.1 (rd.2.trans rd.1.symm)
    obtain ⟨s,_,_,_,_⟩:=geometric_stairs k d
    have low:2^b≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
    have bound:=Nat.pow_le_pow_right (by decide:0<2) (show b+1≤k by omega)
    rw [Nat.pow_succ'] at bound
    exact ⟨k,d,2^b,false,⟨row,by change (2^k-2^b+(geometric 2 (2^k) d).sum)+2^b=_;omega,Or.inr ⟨b,rfl⟩,bound,by intro h;cases h⟩,by intro h;cases h⟩
  | filled k d=>
    have row:=before_geometric (2^k) k d true (dyad_round k) ((order_power k).trans (dyad_round k).symm)
    refine ⟨k,d,0,true,sat row ?_,fun _=>rfl⟩
    rw [row.terminal,List.sum_cons,Nat.add_comm];exact (geometric_stairs k d).1
  | quarter k d=>
    let H:=2^k
    have b2:2^(k+1)=2*H:=Nat.pow_succ' ..
    have x4:2*(2*H)=4*H:=by omega
    have nx:next H=2^(k+1):=next_dyadic k
    have ht:Terminal.terminalOrder 2 2 H=next H:=(order_power k).trans (dyad_round k).symm
    have row:=before_geometric H (k+1) (d+1) false nx ht
    rw [b2] at row
    change TailTable (H::(2*H)::geometric 2 (2*(2*H)) d) (2*H) (d+1) false at row
    rw [x4] at row
    have nr:next (2*H)=4*H:=by rw [←b2,dyad_round,b2,x4]
    have tr:=triple_round k
    have res:=second_stats (geom_ne _ _) (nr.trans tr.1.symm) (two.trans tr.2.symm) H _ _ _ row
    refine ⟨k+1,d+1,0,false,sat (b2 ▸ res) ?_,by intro h;cases h⟩
    rw [res.terminal,List.sum_cons,List.sum_cons]
    have gm:=(geometric_stairs (k+2) d).1
    have e4:2^(k+2)=4*H:=by simp only [Nat.pow_succ];dsimp[H];omega
    rw [e4] at gm
    change H+(3*H+(geometric 2 (4*H) d).sum)=2^(d+1+1)*(2*H)
    rw [Nat.pow_succ 2 (d+1),Nat.mul_assoc,x4];omega
  | exceptional b k less=>
    let H:=2^k
    let z:=3*H-2^b
    have b2:2^(k+1)=2*H:=Nat.pow_succ' ..
    have lt:2^b<H:=Nat.pow_lt_pow_of_lt (by decide) less
    have hi: z<2^(k+1+1):=by have:=Nat.sub_le (3*H) (2^b);rw [Nat.pow_succ',b2];dsimp[z];omega
    have lo:2^(k+1)≤z:=by rw [b2];dsimp[z];omega
    have ord:Terminal.terminalOrder 2 2 z=4*H:=by rw [terminal_binary lo hi,b2];omega
    have row:=before_geometric H (k+1) 0 false (next_dyadic k) ((order_power k).trans (dyad_round k).symm)
    rw [b2] at row
    have res:=last_table [H] (a:=2*H) (b:=z) (two.trans ord.symm) row
    refine ⟨k+1,0,2^b,false,⟨b2 ▸ res,?_,Or.inr ⟨b,rfl⟩,?_,by intro h;cases h⟩,by intro h;cases h⟩
    · rw [b2];change H+(3*H-2^b+0)+2^b=2*(2*H);omega
    · rw [b2];omega
  | one_three k=>
    let H:=2^k
    have b2:2^(k+1)=2*H:=Nat.pow_succ' ..
    have row:=before_geometric H (k+1) 0 false (next_dyadic k) ((order_power k).trans (dyad_round k).symm)
    rw [b2] at row
    have res:=last_table [H] (a:=2*H) (b:=3*H) (two.trans (triple_round k).2.symm) row
    exact ⟨k+1,0,0,false,sat (b2 ▸ res) (by change H+(3*H+0)=Terminal.terminalOrder 2 2 (3*2^k);rw [(triple_round k).2];dsimp[H];omega),by intro h;cases h⟩
  | three_five k=>
    let H:=2^k
    have b4:2^(k+2)=4*H:=by simp only [Nat.pow_succ];dsimp[H];omega
    have tr:=triple_round k
    have row:=before_geometric (3*H) (k+2) 0 false (tr.1.trans b4.symm) (tr.2.trans tr.1.symm)
    rw [b4] at row
    have res:=last_table [3*H] (a:=4*H) (b:=5*H) (four.trans five.symm) row
    exact ⟨k+2,0,0,false,sat (b4 ▸ res) (by change 3*H+(5*H+0)=Terminal.terminalOrder 2 2 (5*2^k);rw [five];dsimp[H];omega),by intro h;cases h⟩
  | triple k=>
    let H:=2^k
    have b2:2^(k+1)=2*H:=Nat.pow_succ' ..
    have row:=before_geometric H (k+1) 1 false (next_dyadic k) ((order_power k).trans (dyad_round k).symm)
    rw [b2] at row
    change TailTable [H,2*H,2*(2*H)] (2*H) 1 false at row
    rw [show 2*(2*H)=4*H by omega] at row
    have res:=last_table [H,2*H] (a:=4*H) (b:=5*H) (four.trans five.symm) row
    exact ⟨k+1,1,0,false,sat (b2 ▸ res) (by change H+(2*H+(5*H+0))=Terminal.terminalOrder 2 2 (5*2^k);rw [five];dsimp[H];omega),by intro h;cases h⟩

theorem binary_tail_table {W:Word} (fam:DyadicFamily W) (deep:2≤W.length) :
    ∃i r g fill,MeasuredTail W i r g fill := by
  obtain ⟨i,r,g,f,table,_⟩:=binary_tail_table_with_shape fam deep
  exact ⟨i,r,g,f,table⟩

end MZV.ThakurVisibility.BinaryShape
