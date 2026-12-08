import ThakurBinarySingletonObstruction

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments WordCuts CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical
open ValueAlgebra CarlitzResidues ThakurGauss BinaryPlace
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
local notation "R" => Coefficient one dom
local instance : CutoffRing R := ambientRing one dom
include one dom size

/-- The four surviving finite-place packets force equality of the two
minimal valuations, for either parity of the prefix and terminal. -/
theorem Obstruction.singleton_minima_tie {s b c i k e r u : Nat} (o : Obstruction A [s] b c)
    (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e) (ep : 0<e) (strict : s+e<2^i)
    (tr : after c r=3*2^(k+1)) (pu : after s u=2^(k+2)) :
    adjusted c (s+b+c) r-(s+b+c:Nat)=adjusted s (s+b+c) u := by
  let h:=2^i;let H:=2^(k+1);let N:=2^(k+2);let w:=s+b+c;let δ:=h-(s+e)
  change b+h=N at head;change c=N+e at tail;change s+e<h at strict
  let E:=adjusted c w r-w;let F:=adjusted s w u
  have sp:=o.data.positive s (by simp);have bp:=o.data.head;have cp:=o.data.terminal
  have cap:h≤H:=Nat.pow_le_pow_right (by decide) dy
  have hh:0<H:=Nat.pow_pos (by decide)
  have N2:N=2*H:=Nat.pow_succ' ..
  have dp:0<δ:=by dsimp[δ];omega
  have ra:after c (r+1)=4*H:=by
    rw [after_succ,tr,next,
    low_exp_eq (show 0<3*2^(k+1) by dsimp[H] at hh;omega) (by decide : ¬2∣3) (show 3*2^(k+1)=2^(k+1)*3 from Nat.mul_comm ..)]
    change 3*H+H=4*H;omega
  have ua:after s (u+1)=2^(k+3):=by rw [after_succ,pu,next_dyadic]
  have up:0<u:=by cases u with
    | zero=>change s=N at pu;omega
    | succ u=>omega
  have isol:=strict_isolation (s:=s) (k:=k) (i:=i) (L:=1) (v:=s) (δ:=δ) dy head tail ep (by change s+e+(h-(s+e))=h;omega)
    dp (Nat.pow_pos (by decide)) (by omega) tr ra (terminal_two_ranks A one dom size o head tail ep (by omega) tr) pu ua
  obtain ⟨⟨cs,ca⟩,⟨ss,sa⟩,away⟩:=isol
  change adjusted c w (r+1)=adjusted c w r+δ at cs
  change adjusted s w (u+1)=adjusted s w u+δ at ss
  have actual:=singleton_packet one dom A size s b c r u w 1 δ sp bp cp up rfl bp cp
    (by have:=after_lower s 1;omega) cs ca ss sa away o.data.prefixPeriods o.data.mixed
  let norm:=fun a j=>(incl one dom).cast (normalizedSum one dom A a j)
  have ord (a j : Nat) (ap:0<a) (t : Int) : FractionOrder dom (signedPower one dom t*norm a j) t:=
    by simpa only [Int.add_zero] using fracOrder_mul one dom (signed_order one dom t) (norm_order one dom A ap j)
  have cstep:adjusted c w (r+1)-w=E+δ:=by rw [cs];dsimp only [E];omega
  have sstep:adjusted s w (u+1)=F+δ:=ss
  simp only [cstep,sstep,Int.sub_zero] at actual
  exact pair_order_tie one dom dp (by decide : 0<1) (ord c r cp E) (ord c _ cp (E+δ))
    (ord s u sp F) (ord s _ sp (F+δ)) actual

end MZV.ThakurVisibility.BinaryShape
