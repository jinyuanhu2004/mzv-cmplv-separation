import ThakurBinaryNonsaturatedSingleton
import ThakurBinaryPrimitivePrefixes

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments WordCuts Packets BinaryGrowth
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)

private theorem high_div (n : Nat) (xs : List Nat) (high : ∀a∈xs,n≤a) : 2^n∣raw 2 xs:=by
  induction xs with
  | nil=>exact Nat.dvd_zero _
  | cons a xs ih=>
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (high a (List.mem_cons_self ..)))
      (ih (fun j h=>high j (List.mem_cons_of_mem a h)))

private theorem second_bound {p i j : Nat} (xs ds : List Nat) (sx : xs.Pairwise (·<·))
    (sd : (j::ds).Pairwise (·<·)) (xl : ∀a∈xs,a<i) (dl : ∀a∈j::ds,a<i) (pp : 0<p)
    (sum : p+raw 2 xs=2^i) (count : xs.length<(0::j::ds).length) : 2^j≤p := by
  apply Classical.byContradiction;intro big
  have ji:=dl j (List.mem_cons_self ..)
  have complete (a : Nat) (ja : j≤a) (ai : a<i) : a∈xs:=by
    apply Classical.byContradiction;intro miss
    have c:=missing_unit_budget xs i a sx xl ai miss
    have q:=Nat.pow_le_pow_right (by decide : 0<2) ja;omega
  have partially:∃a∈xs,a<j:=by
    apply Classical.byContradiction;intro gone
    have div:=high_div j xs (fun a ha=>by by_cases le:j≤a;exact le;exact False.elim (gone ⟨a,ha,by omega⟩))
    have all:2^j∣p+raw 2 xs:=sum ▸ Nat.pow_dvd_pow 2 (Nat.le_of_lt ji)
    have dp:2^j∣p:=(Nat.dvd_add_iff_left div).mpr all
    exact big (Nat.le_of_dvd pp dp)
  obtain ⟨a,mem,aj⟩:=partially
  have rest : ∀z∈j::ds,j≤z:=fun z hz=>(List.mem_cons.mp hz).elim (fun eq=>eq ▸ Nat.le_refl j)
    (fun h=>Nat.le_of_lt ((List.pairwise_cons.mp sd).1 z h))
  have s:(a::j::ds).Pairwise (·<·):=List.pairwise_cons.mpr ⟨fun z hz=>Nat.lt_of_lt_of_le aj (rest z hz),sd⟩
  have sub : ∀z∈a::j::ds,z∈xs:=fun z hz=>(List.mem_cons.mp hz).elim (fun eq=>eq ▸ mem)
    (fun h=>complete z (rest _ h) (dl _ h))
  have l:=subset_length (s.imp (fun h=>Nat.ne_of_lt h)) sub
  exact Nat.not_le_of_lt count l

private theorem no_zero_even {p i : Nat} (xs : List Nat) (sx : xs.Pairwise (·<·)) (ip : 0<i) (even : 2∣p)
    (sum : p+raw 2 xs=2^i) : 0∉xs := by
  intro mem;cases xs with
  | nil=>simp at mem
  | cons a xs=>
    obtain ⟨lo,_⟩:=List.pairwise_cons.mp sx
    have eq:a=0:=(List.mem_cons.mp mem).elim Eq.symm (fun h=>False.elim (Nat.not_lt_zero _ (lo _ h)))
    subst a;have taildiv:=high_div 1 xs lo;change 2∣raw 2 xs at taildiv
    have h:2∣2^i:=Nat.pow_dvd_pow 2 ip
    change p+(1+raw 2 xs)=2^i at sum;omega

include one dom size
/-- An odd excess and an even singleton prefix are incompatible with the
actual nonsaturated weak obstruction. The digit-count inequality makes the
terminal's first odd coefficient visible before the scalar cutoff. -/
theorem Obstruction.no_strict_even_odd {p b c i k e : Nat} (o : Obstruction A [p] b c)
    (pe : 2∣p) (eo : ¬2∣e) (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e)
    (ep : 0<e) (strict : p+e<2^i) : False := by
  let h:=2^i;let n:=k+2;let N:=2^n;let H:=2^(k+1)
  have pp:=o.data.positive p (by simp)
  have ip:0<i:=by by_cases z:i=0;rw [z] at strict;change p+e<1 at strict;omega;omega
  have less:i<n:=by dsimp[n];omega
  have half:N=2*H:=Nat.pow_succ' ..
  change b+h=N at head;change c=N+e at tail;change p+e<h at strict
  obtain ⟨xs,sx,bx,lx⟩:=sorted_budget (h-p) i (by change h-p<h;omega)
  obtain ⟨ds,sd,bd,ld⟩:=sorted_budget (h-e) i (by change h-e<h;omega)
  have count:=o.more_terminal_units A one dom size less head tail ep strict xs ds sx sd bx bd lx ld
  have vx:p+raw 2 xs=h:=by omega
  have vd:e+raw 2 ds=h:=by omega
  have zx:=no_zero_even xs sx ip pe vx
  have zd:=zero_selected ip ds vd eo
  have xlen:0<xs.length:=List.length_pos_iff.mpr (by intro eq;rw [eq] at vx;change p+0=h at vx;omega)
  obtain ⟨j,rest,row⟩:∃j rest,ds=0::j::rest:=by
    cases ds with
    | nil=>simp at zd
    | cons a ds=>
      have eq:a=0:=(List.mem_cons.mp zd).elim Eq.symm (fun h=>False.elim (Nat.not_lt_zero _ ((List.pairwise_cons.mp sd).1 _ h)))
      subst a;cases ds with
      | nil=>change xs.length<1 at count;omega
      | cons j rest=>exact ⟨j,rest,rfl⟩
  have s:=(List.pairwise_cons.mp (row ▸ sd)).2
  have jpos:0<j:=(List.pairwise_cons.mp (row ▸ sd)).1 _ (List.mem_cons_self ..)
  have dlow:∀a∈j::rest,a<i:=fun a ha=>ld _ (row ▸ List.mem_cons_of_mem 0 ha)
  have jp:=second_bound xs rest sx s lx dlow pp vx (row ▸ count)
  have jm:=dlow j (List.mem_cons_self ..)
  let X:=interval i (n-i);let D:=interval i ((k+1)-i)
  obtain ⟨sx',lx',bx'⟩:=pad_digits (Nat.le_of_lt less) xs sx lx vx
  obtain ⟨sd',ld',bd'⟩:=pad_digits dy ds sd ld vd
  change (xs++X).Pairwise (·<·) at sx';change (ds++D).Pairwise (·<·) at sd'
  have ct:c+raw 2 (ds++D)=3*H:=by change e+raw 2 (ds++D)=H at bd';omega
  have small:2^j≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
  have Lpos:0<2^j:=Nat.pow_pos (by decide)
  have odd:¬2∣2^j-1:=by have div:2∣2^j:=Nat.pow_dvd_pow 2 jpos;omega
  have ag:=o.selected_jet_equality A one dom size dy head tail ep strict Lpos small jp
    (xs++X) (ds++D) sx' sd' lx' ld' bx' ct (2^j-1) (by omega)
  have even:∀a∈unitsOf (xs++X),2∣a:=by
    intro a ha;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    change 2^1∣2^v
    apply Nat.pow_dvd_pow 2;rcases List.mem_append.mp hv with h|h
    · by_cases eq:v=0
      · subst v;exact False.elim (zx h)
      · omega
    · have q:=interval_mem _ _ h;change i≤v at q;omega
  have no:=even_selected_boundary even (2^j-1) odd
  have high:∀a∈rest++D,j<a:=fun a ha=>(List.mem_append.mp ha).elim ((List.pairwise_cons.mp s).1 a)
    (fun z=>Nat.lt_of_lt_of_le jm (interval_mem _ _ z))
  have out:ds++D=0::j::(rest++D):=by rw [row];rfl
  rw [out] at sd' ag
  have yes:=odd_selected_boundary (rest++D) jpos sd' high
  have eq:(0:Fin 2)=1:=no.symm.trans (ag.trans yes)
  exact (by decide : (0:Fin 2)≠1) eq

/-- All positive-excess singleton prefixes of minimal binary obstructions
attain the endpoint h−e, in both characteristics of the integer entries. -/
theorem Minimal.singleton_saturated {p a c n b e : Nat} (m : Minimal A [p] a c) (bn : b<n)
    (ah : a+2^b=2^n) (ct : c=2^n+e) (ep : 0<e) (bound : p+e≤2^b) : p+e=2^b := by
  by_cases even:2∣e
  · exact m.singleton_even_excess A one dom size bn ah ct ep even bound
  have pp:=m.obstruction.data.positive p (by simp)
  apply Nat.le_antisymm bound;apply Nat.le_of_not_gt;intro strict
  have bp:0<b:=by by_cases z:b=0;rw [z] at strict;change p+e<1 at strict;omega;omega
  let k:=n-2
  have nk:n=k+2:=by dsimp[k];omega
  by_cases pe:2∣p
  · exact m.obstruction.no_strict_even_odd A one dom size pe even (by omega : b≤k+1) (nk ▸ ah) (nk ▸ ct) ep strict
  · exact m.obstruction.no_strict_odd_odd A one dom size pe even (by omega : b≤k+1) (nk ▸ ah) (nk ▸ ct) ep strict

end MZV.ThakurVisibility.BinaryShape
