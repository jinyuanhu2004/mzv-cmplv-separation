import ThakurBinaryUnequalStairs
namespace MZV.ThakurVisibility.BinaryShape

private theorem lower_orbit_step {x i:Nat} (px:0<x) (lt:i<lowExp x) :
    next (x+2^i)=x+2^(i+1):=by
  obtain ⟨u,_,eq⟩:=low_exp px
  obtain ⟨v,cv⟩:2^(i+1)∣x:=Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ⟨u,eq⟩
  have e:x+2^i=2^i*(2*v+1):=by rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.pow_succ,←cv]
  have ord:=low_exp_eq (a:=x+2^i) (Nat.add_pos_left px _) (by omega : ¬2∣2*v+1) e
  rw [next,ord,Nat.pow_succ];omega

private theorem shifted_next {x i:Nat} (px:0<x) (lt:lowExp x<i):
    next (x+2^i)=next x+2^i:=by
  obtain ⟨u,odd,eq⟩:=low_exp px
  obtain ⟨v,ev⟩:=Nat.pow_dvd_pow 2 (show lowExp x+1≤i by omega)
  have e:x+2^i=2^lowExp x*(u+2*v):=by rw [Nat.mul_add,←eq,←Nat.mul_assoc,←Nat.pow_succ,←ev]
  have v:=low_exp_eq (a:=x+2^i) (by omega) (by omega : ¬2∣u+2*v) e
  change x+2^i+2^lowExp (x+2^i)=x+2^lowExp x+2^i;rw [v];omega

private theorem lower_orbit_merge {x i:Nat} (px:0<x) (le:i≤lowExp x) :
    ∃j,after (x+2^i) j=next x:=by
  generalize h:lowExp x-i=k
  induction k generalizing i with
  | zero=>exact ⟨0,by change x+2^i=x+2^lowExp x;rw [show i=lowExp x by omega]⟩
  | succ k ih=>
    obtain ⟨j,mer⟩:=ih (i:=i+1) (by omega) (by omega)
    exact ⟨j+1,by change after (next (x+2^i)) j=_;rw [lower_orbit_step px (by omega),mer]⟩

/-- Moving a positive initial argument by one dyadic step can advance its
rounding orbit by at most one step, up to that same additive offset. -/
theorem after_dyadic_offset {x:Nat} (px:0<x) (i j:Nat) :
    after (x+2^i) j≤after x (j+1)+2^i:=by
  induction j generalizing x with
  | zero=>have h:=after_step x 0;change x+2^i≤after x 1+2^i;change x<after x 1 at h;omega
  | succ j ih=>
    by_cases hi:lowExp x<i
    · have pos:0<next x:=by have h:=after_step x 0;change x<next x at h;omega
      change after (next (x+2^i)) j≤after (next x) (j+1)+2^i
      rw [shifted_next px hi];exact ih pos
    · obtain ⟨r,er⟩:=lower_orbit_merge px (by omega:i≤lowExp x)
      have ne:next x≤after (next x) (j+1):=after_mono (next x) (i:=0) (by omega)
      change after (x+2^i) (j+1)≤after (next x) (j+1)+2^i
      by_cases tr:j+1≤r
      · have l:=after_mono (x+2^i) tr;rw [er] at l;exact Nat.le_trans l (Nat.le_trans ne (Nat.le_add_right ..))
      · have rw':j+1=r+(j+1-r):=by omega
        calc _ = after (next x) (j+1-r) := by conv => lhs;rw [rw',after_join,er]
             _ ≤ _ := Nat.le_trans (after_mono _ (by omega : j+1-r≤j+1)) (Nat.le_add_right ..)

theorem cost_dyadic_offset {x:Nat} (px:0<x) (i d:Nat) :
    next x+cost (x+2^i) d≤cost x (d+1)+d*2^i:=by
  induction d with
  | zero=>change next x+0≤0+next x+0*2^i;simp
  | succ d ih=>
    have z:=after_dyadic_offset px i (d+1)
    change next x+(cost (x+2^i) d+after (x+2^i) (d+1))≤(cost x (d+1)+after x (d+1+1))+(d+1)*2^i
    rw [Nat.succ_mul];omega

end MZV.ThakurVisibility.BinaryShape
