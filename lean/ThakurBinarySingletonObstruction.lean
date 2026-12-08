import ThakurBinarySingletonPacket
import ThakurBinaryExceptionalPeriod

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint WordCuts FieldMoments ThakurGauss
open CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical ValueAlgebra CarlitzResidues
open BinaryPlace
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
include one dom size

theorem terminal_two_ranks {P : Word} {b c e i k r : Nat} (o : Obstruction A P b c)
    (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e) (ep : 0<e) (el : e<2^(k+1))
    (hit : after c r=3*2^(k+1)) (eq : i=k+1) : 2≤r := by
  let H:=2^(k+1)
  have scale:2^(k+2)=2*H:=Nat.pow_succ' ..
  have bh:b=H:=by rw [eq,scale] at head;change b+H=2*H at head;omega
  have cp:0<c:=o.data.terminal
  cases r with
  | zero=>change c=3*H at hit;rw [scale] at tail;change e<H at el;omega
  | succ r=>cases r with
    | zero=>
      change c+2^lowExp c=3*H at hit
      have lt : 2^lowExp c<H:=by rw [scale] at tail;omega
      have ex : lowExp c<k+1:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
      exact False.elim (o.not_exceptional A one dom size ex bh (by change c=3*H-2^lowExp c;omega))
    | succ r=>omega

/-- The even-excess nonsaturated obstruction is impossible for an odd
singleton prefix. The hypotheses involve only the actual weak period
obstruction and the integer shape of its strict terminal pair. -/
theorem Obstruction.no_strict_odd_singleton {s b c i k e : Nat} (o : Obstruction A [s] b c)
    (odd : ¬2∣s) (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e)
    (ep : 0<e) (ev : 2∣e) (strict : s+e<2^i) : False := by
  let H:=2^(k+1);let N:=2^(k+2);let h:=2^i;let w:=s+b+c;let δ:=h-(s+e)
  have N2:N=2*H:=Nat.pow_succ' ..
  have cap:h≤H:=Nat.pow_le_pow_right (by decide) dy
  change b+h=N at head;change c=N+e at tail;change s+e<h at strict
  have sp:=o.data.positive s (by simp);have bp:=o.data.head;have cp:=o.data.terminal
  have dp:0<δ:=by dsimp[δ];omega
  have el:e<H:=by omega
  let l:=lowExp (s+1);let L:=2^l
  obtain ⟨m,mo,me⟩:=low_exp (show 0<s+1 by omega)
  change s+1=L*m at me
  have mpos:0<m:=by omega
  obtain ⟨z,zval⟩:∃z,m=2*z+1:=⟨m/2,by omega⟩
  have digits:s+1=2^l*(2*z+1):=by rw [←zval];exact me
  have lp:1<L:=by
    have p:0<L:=Nat.pow_pos (by decide)
    by_cases eq:L=1
    · rw [eq,Nat.one_mul] at me;omega
    · omega
  have sb:L≤s+1:=me ▸ Nat.le_mul_of_pos_right L mpos
  have lh:L<H:=by omega
  have small:L≤2^k:=Nat.pow_le_pow_right (by decide) (by have :=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lh;omega)
  have leB:L≤b:=by omega
  have leC:L≤c:=by omega
  have afterS:after s 1=s+1:=by change s+2^lowExp s=s+1;rw [low_exp_eq (i:=0) sp odd (by simp)]
  obtain ⟨r,left,right,evenJet⟩:=terminal_jet A one dom size k e ep el
  change after (2*H+e) r=3*H at left
  have ident:c=2*H+e:=by omega
  rw [←ident] at left
  change after (2*H+e) (r+1)=4*H at right;rw [←ident] at right
  change ∀j,j<2^k→(powerSum A r (2*H+e)).coeff (degreeOrder A one dom (2*H+e) r+j)=
    (powerSum A (r+1) (2*H+e)).coeff (degreeOrder A one dom (2*H+e) (r+1)+j) at evenJet
  rw [←ident] at evenJet
  obtain ⟨u,up,atU,afterU,_⟩:=prefix_rank (k:=k+2) sp odd (by change s+1<N;omega)
  have rank:=strict_isolation (s:=s) (k:=k) (i:=i) (L:=L) (v:=s) (δ:=δ) dy head tail ep
    (by change s+e+(h-(s+e))=h;omega) dp small (by omega) left right
    (terminal_two_ranks A one dom size o head tail ep el left) atU afterU
  obtain ⟨⟨cs,ca⟩,⟨ss,sa⟩,away⟩:=rank
  have actual:=singleton_packet one dom A size s b c r u w L δ sp bp cp (by omega) rfl
    leB leC (by rw [afterS];exact sb) cs ca ss sa away o.data.prefixPeriods o.data.mixed
  let U:=normalizedSum one dom A
  have qjet (d j : Nat) (d2:2≤d) (jl:j<L) : (U s d).coeff j=(if j=0 ∨ j=L-1 then 1 else 0):=by
    obtain ⟨v,dd⟩:=Nat.exists_eq_add_of_le d2
    have q:=Carlitz.BaseChange.binary_odd_jet A one dom size sp digits lp v j jl
    change (powerSum A d s).coeff (degreeOrder A one dom s d+j)=_
    rwa [show d=v+2 by omega]
  have J (j : Nat) (jl:j<L) : (U s u).coeff j=(U s (u+1)).coeff j:=by rw [qjet _ _ up jl,qjet _ _ (by omega) jl]
  have V (j : Nat) (jl:j<L) : (U c r).coeff j=(U c (r+1)).coeff j:=evenJet j (by omega)
  let E:=adjusted c w r-w;let F:=adjusted s w u
  have cstep:adjusted c w (r+1)-w=E+δ:=by
    change adjusted c w (r+1)=adjusted c w r+δ at cs
    dsimp only [E];rw [cs];omega
  have sstep:adjusted s w (u+1)=F+δ:=ss
  simp only [cstep,sstep,Int.sub_zero] at actual
  have agree:= (paired_jets one dom A size (E:=E) (F:=F) dp (Nat.zero_lt_of_lt lp)
    (norm_order one dom A cp r) (norm_order one dom A sp u) (norm_order one dom A cp (r+1))
    (norm_order one dom A sp (u+1)) V J actual).2
  have even : 2∣L:=by cases ll:l with
    | zero=>
      have p:L=1:=by simp [L,ll]
      omega
    | succ j=>change 2∣2^l;rw [ll,Nat.pow_succ'];exact Nat.dvd_mul_right .. 
  have cev:2∣c:=by rw [ident];exact Nat.dvd_add (Nat.dvd_mul_right ..) ev
  obtain ⟨m,em⟩:=even
  have mpos:0<m:=by omega
  have jval : L-1=2*(m-1)+1:=by omega
  have bad:=agree (L-1) (by omega)
  have cz:(U c r).coeff (L-1)=0:=by rw [jval];exact even_normalized_odd_zero A one dom size cp cev r _
  have so:(U s u).coeff (L-1)=1:=by rw [qjet _ _ up (by omega),if_pos (Or.inr rfl)]
  exact one (so.symm.trans (bad.symm.trans cz))

end MZV.ThakurVisibility.BinaryShape
