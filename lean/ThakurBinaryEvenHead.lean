import ThakurBinaryFinitePart

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Terminal PacketCoefficients GeneralGrowth

private theorem next_le_multiple {a T : Nat} (ha : 0<a) (lt : a<T) (div : 2^lowExp a∣T) : next a≤T := by
  obtain ⟨u,_,eu⟩:=low_exp ha
  obtain ⟨v,ev⟩:=div
  have uv : u<v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^lowExp a);rw [←eu,←ev];exact lt
  calc
    next a=2^lowExp a*(u+1) := by rw [next,Nat.mul_succ,←eu]
    _≤2^lowExp a*v:=Nat.mul_le_mul_left _ uv
    _=T:=ev.symm

theorem reaches {T : Nat} (x : Nat) (le : x≤T)
    (stable : ∀y,x≤y→y<T→next y≤T) : ∃j, after x j=T := by
  have step (g : Nat) (x : Nat) (sg : T-x=g) (le : x≤T) (stable : ∀y,x≤y→y<T→next y≤T) : ∃j,after x j=T := by
    induction g using Nat.strongRecOn generalizing x with
    | ind g ih=>
      by_cases eq:x=T
      · exact ⟨0,eq⟩
      have lt:x<T:=by omega
      have nl:=stable x (Nat.le_refl _) lt
      have nx:x<next x:=after_step x 0
      obtain ⟨j,v⟩:=ih (T-next x) (by omega) (next x) rfl nl
        (fun y le hy=>stable y (by omega) hy)
      exact ⟨j+1,v⟩
  exact step _ x rfl le stable

theorem next_difference {b s n : Nat} (ha : 0<b) (sb : s≤n)
    (eq : b+2^s=2^(n+1)) : next b=2^(n+1) := by
  obtain ⟨u,e⟩:=Nat.pow_dvd_pow 2 (show s+1≤n+1 by omega)
  rw [show 2^(s+1)=2^s*2 from Nat.pow_succ _ _,Nat.mul_assoc] at e
  have p : 0<u := by
    by_cases z:u=0
    · rw [z] at e;simp at e;exact False.elim ((Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2))) e)
    · omega
  have bb : b=2^s*(2*u-1) := by
    have ex : b+2^s=2^s*(2*u-1)+2^s := by
      rw [←Nat.mul_succ,show (2*u-1).succ=2*u by omega,←e,eq]
    omega
  rw [next,low_exp_eq ha (by omega : ¬2∣2*u-1) bb,eq]

private theorem before_half {c n : Nat} (lo : 2^(n+1)<c) (hi : c<2^(n+1)+2^n) :
    ∃j,after c (j+1)=2^(n+1)+2^n := by
  obtain ⟨j,hj⟩:=reaches c (Nat.le_of_lt hi) (fun y yc yl=>by
    have pos : 0<y:=by omega
    have exp : lowExp y≤n := by
      by_cases h:lowExp y≤n
      · exact h
      · have div:=Nat.pow_dvd_pow 2 (show n+1≤lowExp y by omega)
        obtain ⟨u,_,e⟩:=low_exp pos
        have dy : 2^(n+1)∣y := Nat.dvd_trans div ⟨_,e⟩
        obtain ⟨z,ez⟩:=dy
        have zl : 1<z := by
          have p : 2^(n+1)*1<2^(n+1)*z:=by rw [Nat.mul_one,←ez];omega
          exact Nat.lt_of_mul_lt_mul_left p
        have v:=Nat.mul_le_mul_left (2^(n+1)) (show 2≤z by omega)
        rw [←ez,Nat.pow_succ] at v
        rw [Nat.pow_succ] at yl
        omega
    exact next_le_multiple pos yl (Nat.dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 exp)))
  cases j with
  | zero=>change c=_ at hj;omega
  | succ j=>exact ⟨j,hj⟩

/-- An odd terminal on an even-head primitive double is forced to be 3b−1
by the finite-part identity. Both digit areas are the actual valuation minima. -/
theorem even_head_double {b c n s d : Nat} (hb : 0<b) (sb : s≤n)
    (shape : b+2^s=2^(n+1)) (terminal : c=2^(n+1)+d) (dp : 0<d)
    (gap : d<2^s) (odd : ¬2∣c)
    (finitePart : area b (b+c) (b+c)=b+area c (b+c) (b+c)) :
    s=n ∧ c=3*b-1 := by
  let C:=2^(n+1)
  let U:=2^n
  let W:=b+c
  have unit : 2^s≤U:=Nat.pow_le_pow_right (by decide : 0<2) sb
  have cu : C=2*U:=Nat.pow_succ' ..
  have bc : b+2^s=C:=shape
  have cc : c=C+d:=terminal
  have wb : W=b+c:=rfl
  have nc : next b=C:=next_difference hb sb shape
  have n2 : after b 2=2*C := by
    change next (next b)=2*C
    rw [nc,next_dyadic,Nat.pow_succ']
  have wpos : 1≤W:=by omega
  have flat:=flat_area b W 1 (fun j le=>by
    have l:=after_mono b (show 2≤j+1 by omega);rw [n2] at l;omega) wpos
  have n1 : after b 1=C := nc
  change area b W W=b+area c W W at finitePart
  rw [flat,area,area,n1,Nat.zero_add] at finitePart
  have value : area c W W=d:=by omega
  have rc :=before_half (n:=n) (c:=c) (show C<c by omega) (show c<C+U by omega)
  obtain ⟨j,atHalf⟩:=rc
  change after c (j+1)=C+U at atHalf
  have len:=after_lower c (j+1)
  have bound : j+1≤W:=by omega
  have areaLe:=area_mono c W bound
  rw [area,atHalf,value] at areaLe
  have heq : 2^s=U := by omega
  have exp : s=n := by
    by_cases h:s=n
    · exact h
    · have r:=Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤n by omega)
      rw [Nat.pow_succ] at r
      have p:=Nat.pow_pos (by decide : 0<2) (n:=s)
      change 2^s=2^n at heq
      omega
  have jz : j=0 := by
    by_cases z:j=0
    · exact z
    · have first:=after_mono c (show 1≤j+1 by omega)
      rw [atHalf] at first
      have al:=area_mono c W (show 1≤j by omega)
      rw [area,area,Nat.zero_add] at al
      change W-after c 1≤area c W j at al
      omega
  have z : lowExp c=0 := by
    obtain ⟨u,_,eu⟩:=low_exp (show 0<c by omega)
    by_cases eq:lowExp c=0
    · exact eq
    · have v : 2^1∣2^lowExp c:=Nat.pow_dvd_pow 2 (by omega)
      have div : 2∣c:=Nat.dvd_trans v ⟨u,eu⟩
      exact False.elim (odd div)
  rw [jz] at atHalf
  change c+2^lowExp c=C+U at atHalf
  rw [z,Nat.pow_zero] at atHalf
  exact ⟨exp,by omega⟩

end MZV.ThakurVisibility.BinaryShape
