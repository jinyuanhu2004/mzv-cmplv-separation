import ThakurBinaryOrdinaryLevels
namespace MZV.ThakurVisibility.BinaryShape

private theorem lowbit_dvd {a:Nat} (pa:0<a) (j:Nat) : 2^j∣a ↔ j≤lowExp a := by
  obtain ⟨b,odd,eq⟩:=low_exp pa
  refine ⟨fun dv=>?_,fun lo=>Nat.dvd_trans (Nat.pow_dvd_pow 2 lo) ⟨b,eq⟩⟩
  apply Nat.le_of_not_gt;intro gt
  obtain ⟨k,hk⟩:=Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega:lowExp a+1≤j)) dv
  have hk':2^lowExp a*b=2^lowExp a*(2*k):=by rw [←Nat.mul_assoc,←Nat.pow_succ,←hk,←eq]
  exact odd ⟨k,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide:0<2) (n:=lowExp a)) hk'⟩

private theorem rises {x:Nat} (px:0<x) : lowExp x<lowExp (next x) := by
  obtain ⟨b,odd,eq⟩:=low_exp px
  obtain ⟨w,ew⟩:2∣b+1:=by omega
  have e:next x=2^lowExp x*(b+1):=by rw [Nat.mul_succ,←eq];rfl
  have pn:0<next x:=by have:=after_step x 0;change x<next x at this;omega
  apply (lowbit_dvd pn (lowExp x+1)).mp
  refine ⟨w,?_⟩;rw [e,ew,Nat.pow_succ,Nat.mul_assoc]

private theorem cost_shift (a r:Nat) : cost a (r+1)=next a+cost (next a) r:=by
  rw [Nat.add_comm r 1,cost_join];change 0+next a+cost (next a) r=_;rw [Nat.zero_add]

private theorem cost_rounded_dvd {x:Nat} (px:0<x) (r:Nat) :
    2^(lowExp x+1)∣cost x r:=by
  induction r generalizing x with
  | zero=>exact Nat.dvd_zero _
  | succ r ih=>
    have pn:0<next x:=by have:=after_step x 0;change x<next x at this;omega
    have up:=rises px
    rw [cost_shift]
    exact Nat.dvd_add ((lowbit_dvd pn _).2 up) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (ih pn))

theorem cost_lowbit {x:Nat} (px:0<x) (r:Nat) : lowExp (cost x (r+1))=lowExp (next x):=by
  let D:=next x;let l:=lowExp D
  have pd:0<D:=by have:=after_step x 0;change x<D at this;omega
  obtain ⟨b,odd,eq⟩:=low_exp pd
  obtain ⟨c,ec⟩:=cost_rounded_dvd pd r
  have valued:cost x (r+1)=2^l*(b+2*c):=by
    rw [cost_shift];change D+cost D r=_
    rw [ec,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add,←eq]
  apply low_exp_eq (u:=b+2*c)
  · rw [cost_shift];exact Nat.add_pos_left pd _
  · omega
  · exact valued

theorem dyadic_dvd_cost_iff {x:Nat} (px:0<x) (r j:Nat) :
    2^j∣cost x (r+1) ↔ 2^j∣next x:=by
  have pd:0<next x:=by have:=after_step x 0;change x<next x at this;omega
  have pc:0<cost x (r+1):=by rw [cost_shift];exact Nat.add_pos_left pd _
  rw [lowbit_dvd pc,lowbit_dvd pd,cost_lowbit px]

theorem bounded_round_near {x t j:Nat} (px:0<x) (xt:x≤2^j+t) (lt:next x<2^(j+1)) :
    next x≤2^j+2*t:=by
  let H:=2^j;have ph:0<H:=Nat.pow_pos (by decide)
  by_cases low:x<H
  · have hi:=next_le_dyadic px low;omega
  by_cases e:x=H
  · rw[e,next_dyadic] at lt;omega
  let z:=x-H;have pz:0<z:=Nat.sub_pos_of_lt (by omega)
  have dx:x=H+z:=by dsimp[z];omega
  have nx:=after_step x 0;change x<next x at nx
  have zz:z<H:=by rw[Nat.pow_succ'] at lt;change next x<2*H at lt;omega
  have io:lowExp z<j:=by
    apply Nat.lt_of_not_ge;intro rev
    have dz:2^j∣z:=(lowbit_dvd pz _).2 rev
    have la:=Nat.le_of_dvd pz dz;exact Nat.not_le_of_gt zz la
  obtain ⟨b,odd,eb⟩:=low_exp pz
  obtain ⟨v,ev⟩:=Nat.pow_dvd_pow 2 (show lowExp z+1≤j by omega)
  have eq:x=2^lowExp z*(2*v+b):=by
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ,←ev,←eb];exact dx
  have le:=low_exp_eq px (u:=2*v+b) (by omega) eq
  have shift:next x=H+next z:=by change x+2^lowExp x=H+(z+2^lowExp z);rw [le];omega
  rw [shift];have cap:=next_le_twice pz;change x≤H+t at xt;omega


/-- The two adjacent-depth valuation inequalities cannot hold when the short
and long initial rounds occur at the half-scale cap.  The final alternative
encodes the bare valuation equality or the equality of retained first-chart levels. -/
theorem adjacent_head_obstruction (j n t x y:Nat) (px:0<x) (py:0<y)
    (cap:t≤2^j) (hx:x≤2^j+t) (hy:t≤y) (rb:y<2^(j+1))
    (wins:cost y (n+3)+2^(n+2)*2^j≤cost x (n+2)+2^j)
    (which:cost y (n+3)+2^(n+2)*2^j=cost x (n+2)+2^j ∨ next x=next y+2^j) : False:=by
  let H:=2^j;let B:=2^(j+1);let V:=2^(n+2)*H
  have hp:0<H:=Nat.pow_pos (by decide)
  have bh:B=2*H:=Nat.pow_succ' ..
  have vp:V=2^(n+1)*B:=by dsimp[V];rw [Nat.pow_succ 2 (n+1),Nat.mul_assoc,bh]
  have pv:0<V:=Nat.mul_pos (Nat.pow_pos (by decide)) hp
  have ys:next y≤B:=next_le_dyadic py rb
  change cost y (n+3)+V≤cost x (n+2)+H at wins
  change cost y (n+3)+V=cost x (n+2)+H ∨ next x=next y+H at which
  change t≤H at cap;change x≤H+t at hx
  have early : B≤next x:=by
    apply Nat.le_of_not_gt;intro lt
    have dx:=bounded_round_near px hx lt
    have pd:0<next x:=by have:=after_step x 0;change x<next x at this;omega
    have cost0:=cost_bound_below pd lt (n+1)
    change cost (next x) (n+1)+B≤2^(n+1)*B at cost0;rw [←vp] at cost0
    have cut:=cost_shift x (n+1);change cost x (n+2)=next x+cost (next x) (n+1) at cut;have growth:=cost_double_gt y (n+3) (by omega)
    change next x≤H+2*t at dx;omega
  have rounded:next x=B ∨ (x=B ∧ next x=2*B):=by
    by_cases lo:x<B
    · exact Or.inl (Nat.le_antisymm (next_le_dyadic px lo) early)
    · have e:x=B:=by omega
      exact Or.inr ⟨e,by rw [e];change next (2^(j+1))=2*2^(j+1);rw [next_dyadic,Nat.pow_succ']⟩
  have yround:next y=H:=by
    rcases which with eq|lv
    · have xb:B∣next x:=by
        rcases rounded with nx|⟨_,nx⟩
        · rw [nx];exact Nat.dvd_refl _
        · rw [nx];exact Nat.dvd_mul_left B 2
      have bx:B∣cost x (n+2):=(dyadic_dvd_cost_iff px (n+1) (j+1)).2 xb
      have hB:H∣B:=Nat.pow_dvd_pow 2 (by omega)
      have vv:B∣V:=by rw [vp];exact Nat.dvd_mul_left .. 
      have ye:cost y (n+3)%H=0:=by
        have a:=congrArg (·%H) eq
        simpa only [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hB vv),
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hB bx),Nat.mod_self,Nat.add_zero,Nat.zero_add,Nat.mod_mod] using a
      have yh:H∣next y:=(dyadic_dvd_cost_iff py (n+2) j).1 (Nat.dvd_of_mod_eq_zero ye)
      have nb:next y≠B:=by
        intro atB
        have yb:B∣cost y (n+3):=(dyadic_dvd_cost_iff py (n+2) (j+1)).2 (atB ▸ Nat.dvd_refl _)
        have bad:=congrArg (·%B) eq
        simp only [Nat.add_mod,Nat.mod_eq_zero_of_dvd vv,Nat.mod_eq_zero_of_dvd yb,Nat.mod_eq_zero_of_dvd bx,
          Nat.mod_eq_of_lt (show H<B by omega),Nat.zero_add,Nat.zero_mod] at bad
        omega
      obtain ⟨u,eu⟩:=yh
      have yu:0<u:=by by_cases z:u=0;rw[z,Nat.mul_zero] at eu;have v:=after_step y 0;change y<next y at v;omega;omega
      have ub:u<2:=by apply Nat.lt_of_mul_lt_mul_left (a:=H);rw [←eu,Nat.mul_comm H,←bh];omega
      rw [eu,show u=1 by omega,Nat.mul_one]
    · rcases rounded with nx|⟨_,nx⟩ <;> omega
  have xround:next x=B:=by
    rcases rounded with nx|⟨xe,_⟩
    · exact nx
    · have v:=after_step y 0;change y<next y at v;omega
  have cx:=next_cost (j+1) xround (n+1)
  have cy:=next_cost j yround (n+2)
  change cost x (n+2)+B=2^(n+2)*B at cx
  change cost y (n+3)+H=2^(n+3)*H at cy
  have perm:2^(n+3)*H=2^(n+2)*B:=by rw [Nat.pow_succ 2 (n+2),Nat.mul_assoc,bh]
  rw [perm] at cy
  have vh:H≤V:=by exact Nat.le_mul_of_pos_left H (Nat.pow_pos (by decide))
  omega

end MZV.ThakurVisibility.BinaryShape
