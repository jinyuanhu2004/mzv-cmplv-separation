import ThakurBinaryTerminalJet

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint
noncomputable def adjusted (a w i : Nat) : Int := (cost a i:Int)-(i*w:Nat)

theorem adjusted_step (a w i : Nat) :
    adjusted a w (i+1)=adjusted a w i+((after a (i+1):Int)-(w:Int)) := by
  unfold adjusted;rw [cost,Nat.succ_mul];omega

theorem before_bound {a w r : Nat} (gap : Nat) (stop : after a r+gap≤w) {i : Nat} (le : i≤r) :
    adjusted a w r+((r-i)*gap:Nat)≤adjusted a w i := by
  induction le with
  | refl=>simp
  | @step n h ih=>
    change after a (n+1)+gap≤w at stop
    have ni : i≤n:=h
    have prev : after a n+gap≤w:=Nat.le_trans (Nat.add_le_add_right (after_mono a (Nat.le_succ n)) _) stop
    have bound:=ih prev
    rw [adjusted_step,show n+1-i=(n-i)+1 by omega,Nat.succ_mul]
    omega

theorem after_bound_cost {a w r : Nat} (high : w≤after a (r+1)) {i : Nat} (le : r≤i) :
    adjusted a w r≤adjusted a w i := by
  induction le with
  | refl=>exact Int.le_refl _
  | @step n h ih=>
    have nr : r≤n:=h
    change adjusted a w r≤adjusted a w (n+1)
    rw [adjusted_step];have hi:=after_mono a (show r+1≤n+1 by omega);omega

theorem two_rank_bounds {a w r δ L : Nat} (left : after a r+L≤w)
    (next : after a (r+1)=w+δ) (high : w+L≤after a (r+2)) :
    adjusted a w (r+1)=adjusted a w r+δ ∧
      ∀j,j≠r→j≠r+1→adjusted a w r+L≤adjusted a w j := by
  constructor
  · rw [adjusted_step,next];omega
  · intro j n0 n1
    by_cases lt:j<r
    · have b:=before_bound L left (i:=j) (by omega)
      have g:=Nat.le_mul_of_pos_left L (show 0<r-j by omega);omega
    · have e:=after_bound_cost (a:=a) (w:=w) (r:=r+2) (by have:=after_step a (r+2);omega) (i:=j) (by omega)
      rw [adjusted_step,adjusted_step,next] at e;change adjusted a w r+((w+δ:Nat)-(w:Int))+((after a (r+2):Nat)-(w:Int))≤adjusted a w j at e;omega

theorem prefix_rank {s k : Nat} (sp : 0<s) (odd : ¬2∣s) (small : s+1<2^k) :
    ∃u,2≤u ∧ after s u=2^k ∧ after s (u+1)=2^(k+1) ∧ after s (u+2)=2^(k+2) := by
  obtain ⟨u,hit⟩:=reaches s (by omega : s≤2^k) (fun n lo hi=>next_le_dyadic (by omega) hi)
  have zero:lowExp s=0:=low_exp_eq sp odd (by simp)
  have one:after s 1=s+1:=by change s+2^lowExp s=s+1;rw [zero]
  have u2:2≤u:=by
    cases u with
    | zero=>change s=2^k at hit;omega
    | succ u=>cases u with
      | zero=>change after s 1=2^k at hit;omega
      | succ u=>omega
  have step:after s (u+1)=2^(k+1):=by rw [after_succ,hit,next_dyadic]
  exact ⟨u,u2,hit,step,by rw [after_succ,step,next_dyadic]⟩

/-- Numeric isolation of the two adjacent terminal and atPrefix ranks. The
head differences start at rank two, and lie at least L above the lower
terminal valuation throughout. -/
theorem strict_isolation {k i b c s e v δ L r u : Nat}
    (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e) (ep : 0<e)
    (sum : v+e+δ=2^i) (dp : 0<δ) (small : L≤2^k) (pe : L≤v+e)
    (terminal : after c r=3*2^(k+1)) (ct : after c (r+1)=4*2^(k+1))
    (extra : i=k+1 → 2≤r) (atPrefix : after s u=2^(k+2)) (ps : after s (u+1)=2^(k+3)) :
    let w:=v+b+c
    (adjusted c w (r+1)=adjusted c w r+δ ∧
      ∀j,j≠r→j≠r+1→adjusted c w r+L≤adjusted c w j) ∧
    (adjusted s w (u+1)=adjusted s w u+δ ∧
      ∀j,j≠u→j≠u+1→adjusted s w u+L≤adjusted s w j) ∧
    ∀j,0<j→adjusted c w r+L≤(b:Int)+adjusted b w j := by
  let H:=2^(k+1);let h:=2^i;let N:=2^(k+2);let w:=v+b+c
  have hp:0<H:=Nat.pow_pos (by decide)
  have hpos:0<h:=Nat.pow_pos (by decide)
  have calcN:N=2*H:=Nat.pow_succ' ..
  have calcH:H=2*2^k:=Nat.pow_succ' ..
  have cap:h≤H:=Nat.pow_le_pow_right (by decide) dy
  change b+h=N at head;change c=N+e at tail
  change v+e+δ=h at sum
  have wt:w+δ=4*H:=by dsimp [w];omega
  have bp:0<b:=by omega
  have rp:0<r:=by cases r with
    | zero=>change c=3*H at terminal;omega
    | succ r=>omega
  change after c r=3*H at terminal;change after c (r+1)=4*H at ct
  change after s u=N at atPrefix
  have B4:2^(k+3)=4*H:=by rw [show k+3=(k+2)+1 by omega,Nat.pow_succ];change N*2=4*H;omega
  have B8:2^(k+4)=8*H:=by rw [show k+4=(k+3)+1 by omega,Nat.pow_succ,B4];omega
  have two : after c (r+2)=8*H:=by rw [after_succ,ct,←B4,next_dyadic,B8]
  have twoS : after s (u+2)=8*H:=by rw [after_succ,ps,next_dyadic,B8]
  have hstep:next b=N:=next_difference bp dy head
  have b2:after b 2=4*H:=by change next (next b)=_;rw [hstep,next_dyadic,B4]
  have g:H≤w-2*H:=by omega
  refine ⟨two_rank_bounds (a:=c) (r:=r) (by rw [terminal];omega) (by omega) (by omega),
    two_rank_bounds (a:=s) (r:=u) (by rw [atPrefix];omega) (by rw [ps,B4];omega) (by omega),?_⟩
  intro j positive
  have head1:adjusted b w 1=(N:Int)-w:=by unfold adjusted;change ((0+next b:Nat):Int)-(1*w:Nat)=_;rw [hstep,Nat.one_mul,Nat.zero_add]
  have afterB:=after_bound_cost (a:=b) (w:=w) (r:=1) (by change w≤after b 2;omega) (i:=j) positive
  rw [head1] at afterB
  let z:=w-3*H
  have zdef:z=e+v+(H-h):=by dsimp[z];omega
  have rb:=before_bound (a:=c) (w:=w) z (r:=r) (by rw [terminal];omega) (i:=0) (Nat.zero_le r)
  rw [Nat.sub_zero,show adjusted c w 0=0 by simp [adjusted,cost]] at rb;change adjusted c w r+(r*z:Nat)≤0 at rb
  by_cases same:i=k+1
  · have rr:=extra same;have gain:=Nat.mul_le_mul_right z rr
    have hh:h=H:=by rw [show h=2^i from rfl,same]
    change adjusted c w r+L≤(b:Int)+adjusted b w j
    omega
  · have low:h≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
    have gain:=Nat.le_mul_of_pos_left z rp
    change adjusted c w r+L≤(b:Int)+adjusted b w j
    omega

end MZV.ThakurVisibility.BinaryShape
