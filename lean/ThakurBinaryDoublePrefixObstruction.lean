import ThakurBinarySingletonObstruction
import ThakurBinaryMixedPackets

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint WordCuts FieldMoments ThakurGauss
open CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical ValueAlgebra CarlitzResidues
open BinaryPlace
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
include one dom size

/-- A strict obstruction with prefix [t,3t−1] fixes the first
t normalized coefficients of a positive-degree terminal power sum. -/
theorem Obstruction.strict_exceptional_jet {d b c i k e : Nat} (dpow : 0<d)
    (o : Obstruction A [2^d,3*2^d-1] b c)
    (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e)
    (ep : 0<e) (strict : (2^d+(3*2^d-1))+e<2^i) :
    ∃r,2≤r ∧ ∀j,j<2^d→(normalizedSum one dom A c r).coeff j=(if j=0 ∨ j=2^d-1 then 1 else 0) := by
  let t:=2^d;let s:=3*t-1;let v:=t+s;let P:Word:=[t,s]
  let H:=2^(k+1);let N:=2^(k+2);let h:=2^i;let w:=v+b+c;let δ:=h-(v+e);let L:=t
  have N2:N=2*H:=Nat.pow_succ' ..
  have cap:h≤H:=Nat.pow_le_pow_right (by decide) dy
  change b+h=N at head;change c=N+e at tail;change v+e<h at strict
  have tp:0<t:=Nat.pow_pos (by decide)
  have tev:2∣t:=Nat.pow_dvd_pow 2 (show 1≤d by omega)
  have lp:1<L:=by change 1<2^d;simpa using Nat.pow_lt_pow_of_lt (by decide : 1<2) dpow
  have sp:0<s:=by dsimp[s];omega
  have odd:¬2∣s:=by dsimp[s];omega
  have bp:=o.data.head;have cp:=o.data.terminal
  have dp:0<δ:=by dsimp[δ];omega
  have el:e<H:=by omega
  have lh:L<H:=by dsimp only [v,L] at *;omega
  have small:L≤2^k:=Nat.pow_le_pow_right (by decide) (by have :=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lh;omega)
  have leB:L≤b:=by omega
  have leC:L≤c:=by omega
  have dig:s+1=2^d*(2*1+1):=by change 3*t-1+1=t*3;omega
  have ls:L≤s:=by dsimp[s,L];omega
  obtain ⟨r,left,right,evenJet⟩:=terminal_jet A one dom size k e ep el
  change after (2*H+e) r=3*H at left
  have ident:c=2*H+e:=by omega
  rw [←ident] at left
  change after (2*H+e) (r+1)=4*H at right;rw [←ident] at right
  change ∀j,j<2^k→(powerSum A r (2*H+e)).coeff (degreeOrder A one dom (2*H+e) r+j)=
    (powerSum A (r+1) (2*H+e)).coeff (degreeOrder A one dom (2*H+e) (r+1)+j) at evenJet
  rw [←ident] at evenJet
  obtain ⟨u,up,atU,afterU,_⟩:=prefix_rank (k:=k+2) sp odd (by change s+1<N;dsimp only [v] at strict;omega)
  have rank:=strict_isolation (s:=s) (k:=k) (i:=i) (L:=L) (v:=v) (δ:=δ) dy head tail ep
    (by change v+e+(h-(v+e))=h;omega) dp small (by dsimp only [v,L];omega) left right
    (terminal_two_ranks A one dom size o head tail ep el left) atU afterU
  obtain ⟨⟨cs,ca⟩,⟨ss,sa⟩,away⟩:=rank
  change adjusted s w (u+1)=adjusted s w u+δ at ss
  let σ:=(s:Int)-v
  have minimum (j : Nat) (jp:0<j) : adjusted s w u≤adjusted s w j:=by
    by_cases p:j=u
    · rw [p];exact Int.le_refl _
    by_cases q:j=u+1
    · rw [q,ss];omega
    have lim:=sa j p q;change adjusted s w u+L≤adjusted s w j at lim;omega
  have diff:=double_prefix_difference one dom A size d w L u dpow (Nat.zero_lt_of_lt lp) (Nat.le_refl _) 
    (by change v+L≤w;dsimp only [w];omega) o.data.prefixPeriods minimum
  have data (j : Nat) :=double_prefix_unit one dom A size t s L tp sp (Nat.zero_lt_of_lt lp) (Nat.le_refl _) ls j
  have close (j : Nat) (jp:0<j) :=diff j jp
  have actual:=mixed_packet one dom A size P s b c r u w L δ σ o.data.positive sp bp cp (by omega)
    (by change v+b+c=(t+(s+0))+b+c;rw [Nat.add_zero]) leB leC (fun j=>(data j).2) (fun j=>(data j).1)
    (fun j p=>by simpa only [σ,Int.sub_eq_add_neg,Int.add_assoc] using close j p)
    cs ca ss sa away o.data.prefixPeriods o.data.mixed
  let U:=normalizedSum one dom A
  have qjet (d j : Nat) (d2:2≤d) (jl:j<L) : (U s d).coeff j=(if j=0 ∨ j=L-1 then 1 else 0):=by
    obtain ⟨v,dd⟩:=Nat.exists_eq_add_of_le d2
    have q:=Carlitz.BaseChange.binary_odd_jet A one dom size sp dig lp v j jl
    change (powerSum A d s).coeff (degreeOrder A one dom s d+j)=_
    rwa [show d=v+2 by omega]
  have J (j : Nat) (jl:j<L) : (U s u).coeff j=(U s (u+1)).coeff j:=by rw [qjet _ _ up jl,qjet _ _ (by omega) jl]
  have V (j : Nat) (jl:j<L) : (U c r).coeff j=(U c (r+1)).coeff j:=evenJet j (by omega)
  let E:=adjusted c w r-w;let F:=adjusted s w u+σ
  have cstep:adjusted c w (r+1)-w=E+δ:=by
    change adjusted c w (r+1)=adjusted c w r+δ at cs
    dsimp only [E];rw [cs];omega
  have sstep:adjusted s w (u+1)+σ=F+δ:=by
    change adjusted s w (u+1)=adjusted s w u+δ at ss
    dsimp only [F];rw [ss];omega
  simp only [cstep,sstep,Int.sub_zero] at actual
  have agree:= (paired_jets one dom A size (E:=E) (F:=F) dp (Nat.zero_lt_of_lt lp)
    (norm_order one dom A cp r) (norm_order one dom A sp u) (norm_order one dom A cp (r+1))
    (norm_order one dom A sp (u+1)) V J actual).2
  have rp:0<r:=by
    cases r with
    | zero=>change c=3*H at left;omega
    | succ=>omega
  refine ⟨r+1,by omega,fun j hj=>?_⟩
  exact ((V j hj).symm.trans (agree j hj)).trans (qjet u j up hj)

/-- A weak prefix (t,3t−1) with dyadic t≥2 also cannot hide a
strict nonsaturated terminal pair of even excess. -/
theorem Obstruction.no_strict_exceptional_prefix {d b c i k e : Nat} (dpow : 0<d)
    (o : Obstruction A [2^d,3*2^d-1] b c)
    (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e)
    (ep : 0<e) (ev : 2∣e) (strict : (2^d+(3*2^d-1))+e<2^i) : False := by
  let L:=2^d
  have lp : 1<L:=by simpa only [L] using Nat.pow_lt_pow_of_lt (by decide : 1<2) dpow
  have tev : 2∣L:=Nat.pow_dvd_pow 2 (show 1≤d by omega)
  obtain ⟨r,_,jet⟩:=o.strict_exceptional_jet A one dom size dpow dy head tail ep strict
  have cev : 2∣c:=by rw [tail];exact Nat.dvd_add (Nat.pow_dvd_pow 2 (by omega : 1≤k+2)) ev
  obtain ⟨m,em⟩:=tev
  have bad:=jet (L-1) (show L-1<L by omega)
  rw [if_pos (Or.inr rfl)] at bad
  have cp:=o.data.terminal
  have z: (normalizedSum one dom A c r).coeff (L-1)=0:=by
    rw [show L-1=2*(m-1)+1 by omega];exact even_normalized_odd_zero A one dom size cp cev r _
  exact one (bad.symm.trans z)

end MZV.ThakurVisibility.BinaryShape
