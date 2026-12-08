import CommonBasis

namespace MZV.Carlitz.Stuffle
open Thakur CutoffRing WordCuts Joint
variable {R:Type u} [CutoffRing R]
private local instance : Std.Associative (fun x y:R=>x+y):=⟨add_assoc⟩
private local instance : Std.Commutative (fun x y:R=>x+y):=⟨add_comm⟩
private local instance : Std.Associative (fun x y:R=>x*y):=⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y:R=>x*y):=⟨mul_comm⟩

private theorem list_sum_append {T:Type v} (f:T→R) (s t:List T) :
    summap f (s++t)=summap f s+summap f t:=by
  induction s with
  | nil=>exact (zero_add _).symm
  | cons a s ih=>simp only [List.cons_append,summap,ih,add_assoc]

private theorem prefix_rec (S:Nat→Nat→R) (a d:Nat) (l:List Word) :
    summap (fun w=>cutoff S (d+1) (a::w)) l=
      summap (fun w=>cutoff S d (a::w)) l+S d a*summap (cutoff S d) l:=by
  induction l with
  | nil=>simp only [summap,mul_zero,add_zero]
  | cons w l ih=>simp only [summap];rw [ih,cutoff_succ_cons,mul_add];ac_rfl

private theorem prefix_initial (S:Nat→Nat→R) (a:Nat) (l:List Word) :
    summap (fun w=>cutoff S 0 (a::w)) l=0:=by
  induction l with
  | nil=>rfl
  | cons w l ih=>change 0+_=0;rw [ih,add_zero]

/-- The three ways the top summation indices can compare give a homogeneous
finite word product at every strict cutoff, with multiplicities. -/
theorem words_cutoff_product (S:Nat→Nat→R) (mulLaw:∀d a b,S d (a+b)=S d a*S d b)
    (u v:Word) (pu:Positive u) (pv:Positive v) :
    ∃l:List Word,(∀w∈l,Positive w ∧ w.sum=u.sum+v.sum) ∧
      ∀d,cutoff S d u*cutoff S d v=summap (cutoff S d) l:=by
  induction u generalizing v with
  | nil=>
    refine ⟨[v],fun w h=>by obtain rfl:=List.mem_singleton.mp h;exact ⟨pv,by simp⟩,?_⟩
    intro d;change 1*cutoff S d v=cutoff S d v+0;rw [FiniteFieldAverage.one_mul,add_zero]
  | cons a u ihu=>
    have pa:=pu a (List.mem_cons_self ..)
    have tua:Positive u:=fun w hw=>pu w (List.mem_cons_of_mem _ hw)
    induction v with
    | nil=>
      refine ⟨[a::u],fun w h=>by obtain rfl:=List.mem_singleton.mp h;exact ⟨pu,by simp⟩,?_⟩
      intro d;change cutoff S d (a::u)*1=cutoff S d (a::u)+0;rw [mul_one,add_zero]
    | cons b v ihv=>
      have pb:=pv b (List.mem_cons_self ..)
      have tvb:Positive v:=fun w hw=>pv w (List.mem_cons_of_mem _ hw)
      obtain ⟨L,hL,eL⟩:=ihu (b::v) tua pv
      obtain ⟨M,hM,eM⟩:=ihv tvb
      obtain ⟨N,hN,eN⟩:=ihu v tua tvb
      refine ⟨L.map (a::·)++M.map (b::·)++N.map ((a+b)::·),?_,?_⟩
      · have prepend {l:List Word} {c n:Nat} (pc:0<c) (all:∀w∈l,Positive w ∧ w.sum=n)
            {w:Word} (mem:w∈l.map (c::·)) : Positive w ∧ w.sum=c+n:=by
          obtain ⟨z,hz,rfl⟩:=List.mem_map.mp mem
          exact ⟨fun y hy=>(List.mem_cons.mp hy).elim (fun e=>e ▸ pc) ((all z hz).1 y),by rw [List.sum_cons,(all z hz).2]⟩
        intro w hw;rcases List.mem_append.mp hw with h|h
        · rcases List.mem_append.mp h with h|h
          · simpa only [List.sum_cons,Nat.add_assoc] using prepend pa hL h
          · simpa only [List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using prepend pb hM h
        · simpa only [List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using prepend (by omega:0<a+b) hN h
      · intro d
        induction d with
        | zero=>
          simp only [list_sum_append,sum_map,prefix_initial,add_zero]
          exact zero_mul _
        | succ d ih=>
          simp only [list_sum_append,sum_map] at ih ⊢
          rw [prefix_rec,prefix_rec,prefix_rec,←eL d,←eM d,←eN d,mulLaw,
            cutoff_succ_cons S d a u,cutoff_succ_cons S d b v,add_mul,mul_add,mul_add,ih]
          ac_rfl

theorem full_li_product {K:Type u} [CutoffRing K] {q:Nat} (hq:0<q) (one:(1:K)≠0) (hd:DomainLaw K)
    (u v:Word) (pu:Positive u) (pv:Positive v) :
    ∃l:List Word,(∀w∈l,Positive w ∧ w.sum=u.sum+v.sum) ∧
      li (K:=K) q u*li q v=summap (li q) l:=by
  let S:=degreeFactor (K:=K) q
  obtain ⟨l,hom,finite⟩:=words_cutoff_product S (fun d a b=>Analytic.pow_sum _ a b) u v pu pv
  refine ⟨l,hom,?_⟩
  apply Series.ext;funext n
  let d:=n+1
  have stable (w:Word) (pw:Positive w) (i:Nat) (le:i≤n) : (cutoff S d w).coeff i=(li q w).coeff i:=by
    cases w with
    | nil=>rfl
    | cons c w=>exact li_coefficient_stable hq one hd w (pw c (List.mem_cons_self ..)) (by dsimp[d];omega)
  have prod:(li q u*li (K:=K) q v).coeff n=(cutoff S d u*cutoff S d v).coeff n:=by
    have eq : (fun i:Fin (n+1)=>(li (K:=K) q u).coeff i.val*(li (K:=K) q v).coeff (n-i.val))=
        (fun i:Fin (n+1)=>(cutoff S d u).coeff i.val*(cutoff S d v).coeff (n-i.val)):=by
      funext i;rw [stable u pu i.val (by omega),stable v pv (n-i.val) (by omega)]
    exact congrArg (sumBelow (n+1)) eq
  have sum (L:List Word) (good:∀w∈L,Positive w) :
      (summap (cutoff S d) L).coeff n=(summap (li q) L).coeff n:=by
    induction L with
    | nil=>rfl
    | cons w L ih=>change (cutoff S d w).coeff n+_=(li q w).coeff n+_
                   rw [stable w (good w (List.mem_cons_self ..)) n (Nat.le_refl _),ih (fun z hz=>good z (List.mem_cons_of_mem _ hz))]
  rw [prod,finite];exact sum l (fun w h=>(hom w h).1)

end MZV.Carlitz.Stuffle
