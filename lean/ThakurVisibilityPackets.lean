import CarlitzCanonicalSeparation
import ThakurTerminal

/-! Carry-free packet restrictions for the larger-field Thakur visibility theorem. -/
namespace MZV.ThakurVisibility
open Thakur Carlitz CarlitzCanonical FieldMoments Joint GeneralGrowth Packets ImpurePackets

variable {K : Type u} [CutoffRing K]

/-- The cost bound for a round packet applies to the actual power-sum
valuation; its finite minimum is supplied by Sheats' theorem. -/
theorem round_order (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) {p f a : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<p^f) (ha : 0<a)
    (S : RoundPlan p f a) (n : Nat) :
    (p^f-1)*degreeOrder A one dom a (n+1)≤p^S.h*(1+S.c)*((p^f)^(n+1)-1) := by
  let q:=p^f
  let g:=p^S.h
  have qpos : 0<q := by dsimp [q];omega
  have power (m : Nat) : p^(S.h+f*m)=g*q^m := by rw [Nat.pow_add,Nat.pow_mul]
  have step (m : Nat) : a+(roundRows S m).sum≤g*(1+S.c)*q^m := by
    obtain ⟨_,_,L,l,ex⟩:=round_rows_feasible hp.1 hq ha S m
    have upper : a+(roundRows S m).sum≤p^(S.h+f*m)*(1+S.c) := by rw [Nat.mul_add,Nat.mul_one];omega
    rw [power] at upper
    exact Nat.le_trans upper (Nat.le_of_eq (by ac_rfl))
  have cost (m : Nat) : (q-1)*((m+1)*a+offsetCost 0 (roundRows S m))≤g*(1+S.c)*(q^(m+1)-1) := by
    induction m with
    | zero =>
      have low:=step 0
      simp only [roundRows,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_zero,Nat.mul_one] at low
      simp only [roundRows,offsetCost,Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.pow_one]
      rw [Nat.mul_comm (q-1)]
      exact Nat.mul_le_mul_right _ low
    | succ m ih =>
      have low:=step (m+1)
      let R:=roundRows S (m+1)
      have rec : (m+1+1)*a+offsetCost 0 R=((m+1)*a+offsetCost 0 (roundRows S m))+(a+R.sum) := by
        dsimp only [R,roundRows];rw [cost_cons,Nat.succ_mul];omega
      change (q-1)*((m+1+1)*a+offsetCost 0 R)≤_
      rw [rec,Nat.mul_add]
      have ex : g*(1+S.c)*(q^(m+1)-1)+(q-1)*(g*(1+S.c)*q^(m+1))=g*(1+S.c)*(q^(m+1+1)-1) := by
        rw [show (q-1)*(g*(1+S.c)*q^(m+1))=g*(1+S.c)*((q-1)*q^(m+1)) by ac_rfl,←Nat.mul_add]
        congr 1
        have pp : 0<q^(m+1) := Nat.pow_pos qpos
        have su : (q-1)*q^(m+1)+q^(m+1)=q^(m+1+1) := by rw [←Nat.succ_mul,show (q-1).succ=q by omega,←Nat.pow_succ']
        omega
      exact ex ▸ Nat.add_le_add ih (Nat.mul_le_mul_left _ low)
  obtain ⟨len,aval,_⟩:=round_rows_feasible hp.1 hq ha S n
  rw [←size] at aval
  have hv : 1<A.elems.length := size ▸ hq
  obtain ⟨ks,min⟩:=least_from_finite hp.1 ha (field_minimum A hp size hv) ⟨_,len,aval⟩
  have ord:=unique_order (degreeOrder_spec A one dom ha (n+1))
    (order_from_least A hp.1 hv (characteristic_of_prime_power A one dom hp size) one dom ha min)
  rw [ord]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (min.least _ len aval) _)) (cost n)

private theorem compare {q g v Q r n k : Nat} (hq : 2<q) (eq : Q=g*q^(n+k))
    (critical : (q-1)*Q*(q^(n+1)-1)<q^(n+1)*v)
    (upper : (q-1)*v≤g*(q-r)*(q^(n+1)-1)) :
    k=0 ∧ r≤1 := by
  have epos : 0<q-1 := by omega
  have pp : 0<q^n := Nat.pow_pos (by omega)
  have tp : 0<q^(n+1)-1 := by rw [Nat.pow_succ];have:=Nat.le_mul_of_pos_left q pp;omega
  have lhs := Nat.mul_lt_mul_of_pos_left critical epos
  have next := Nat.mul_le_mul_left (q^(n+1)) upper
  rw [show (q-1)*(q^(n+1)*v)=q^(n+1)*((q-1)*v) by ac_rfl] at lhs
  have ex := Nat.lt_of_lt_of_le lhs next
  rw [eq,Nat.pow_add,Nat.pow_succ] at ex
  have shr : (q-1)*(q-1)*q^k<q*(q-r) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g*q^n*(q^n*q-1))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ex
  have sq : (q-1)*(q-1)=q*(q-2)+1 := by
    have e : (q-1)*(q-2)+(q-2)=q*(q-2) := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
    rw [show (q-1)*(q-1)=(q-1)*(q-2)+(q-1) by rw [←Nat.mul_succ];congr 1;omega]
    omega
  have ge : q≤(q-1)*(q-1) := by
    have := Nat.le_mul_of_pos_right q (by omega : 0<q-2)
    omega
  constructor
  · by_cases z : k=0
    · exact z
    · have le : q≤q^k := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (by omega : 1≤k)
      have hm:=Nat.mul_le_mul ge le
      have hm' := Nat.mul_le_mul_left q (Nat.sub_le q r)
      omega
  · by_cases le : r≤1
    · exact le
    · have le' := Nat.mul_le_mul_left q (by omega : q-r≤q-2)
      have more := Nat.le_mul_of_pos_right ((q-1)*(q-1)) (Nat.pow_pos (by omega : 0<q) : 0<q^k)
      omega


theorem power_residue {p f : Nat} (hp : 1<p) (hq : 2<p^f) (j : Nat) :
    p^j%(p^f-1)=p^(j%f) := by
  have hf : 0<f := by by_cases z : f=0 <;> first | (subst f; contradiction) | omega
  have small : p^(j%f)<p^f-1 := by
    have lt:=Nat.mod_lt j hf
    have le:=Nat.pow_le_pow_right (by omega : 0<p) (show j%f≤f-1 by omega)
    have pr : p^(f-1)*p=p^f := by rw [←Nat.pow_succ];congr 1;omega
    have := Nat.mul_le_mul_left (p^(f-1)) hp
    omega
  obtain ⟨l,eq⟩:=raw_one hp hf j
  change p^j=p^(j%f)+(p^f-1)*l at eq
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem unit_residue {p f : Nat} (hp : 1<p) (hq : 2<p^f) (j i : Nat) :
    ∃t, t<f ∧ (j+t)%f=i%f ∧ p^i%(p^f-1)=(p^j*p^t)%(p^f-1) := by
  have hf : 0<f := by by_cases z : f=0 <;> first | (subst f; contradiction) | omega
  let t := (i%f+f-j%f)%f
  have e : (j+t)%f=i%f := by
    change (j+(i%f+f-j%f)%f)%f=i%f
    rw [Nat.add_mod_mod,←Nat.mod_add_mod j,show j%f+(i%f+f-j%f)=i%f+f by have:=Nat.mod_lt j hf;omega]
    simp
  refine ⟨t,Nat.mod_lt _ hf,e,?_⟩
  rw [←Nat.pow_add,power_residue hp hq,power_residue hp hq,e]

private theorem raw_le {p : Nat} {xs ys : List Nat} (h : xs.Sublist ys) : raw p xs≤raw p ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons₂ x _ ih => exact Nat.add_le_add_left ih _

/-- The round-packet restriction of the larger-field visibility argument.
The sole analytic premise is the critical bound on the actual degree-d
power sum.  The conclusion determines the head and the geometric scale. -/
theorem round_packets (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K)
    {p f a j Q n k : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 2<p^f)
    (ha : 0<a) (small : a≤p^j) (even : p^f-1∣a) (eq : Q=p^j*(p^f)^(n+k))
    (critical : (p^f-1)*Q*((p^f)^(n+1)-1)<(p^f)^(n+1)*degreeOrder A one dom a (n+1)) :
    k=0 ∧ ∃b t, 0<t ∧ j=b+f*t ∧ a=p^j-p^b := by
  let g:=p^j
  let q:=p^f
  let e:=q-1
  let N:=g-a
  have hp0 : 0<p := Nat.lt_trans (by decide) hp.1
  have hf : 0<f := by by_cases z : f=0 <;> first | (subst f; contradiction) | omega
  have qp : 1<q := by dsimp [q];omega
  have ep : 0<e := by dsimp [e];omega
  have gp : 0<g := Nat.pow_pos hp0
  let base : RoundPlan p f a := ⟨j,0,0,e,by dsimp [e,q];omega,by omega,
    fun i=>by simp only [digit,Nat.zero_div,Nat.zero_mod,Nat.add_zero];exact Nat.mod_lt _ hp0,
    by simpa only [Nat.zero_add] using Nat.mul_pos gp ep,by simpa only [Nat.zero_add] using Nat.dvd_mul_left e g⟩
  have baseB:=round_order A one dom hp size qp ha base n
  have baseB' : e*degreeOrder A one dom a (n+1)≤g*(q-0)*(q^(n+1)-1) := by
    change e*degreeOrder A one dom a (n+1)≤g*(1+e)*(q^(n+1)-1) at baseB
    simpa only [show 1+e=q by dsimp [e];omega,Nat.sub_zero] using baseB
  have noShift := (compare hq eq critical baseB').1
  obtain ⟨xs,sval,digits⟩:=PacketCoefficients.digit_list hp.1 N
  have force (ys : List Nat) (sub : ys.Sublist xs) (ny : ys≠[]) (r : Nat) (rr : r<q)
      (md : raw p ys%e=(g*r)%e) : r≤1 := by
    let U:=raw p ys
    have bound : U≤N := sval ▸ raw_le sub
    have pos : 0<U := by
      cases ys with
      | nil=>contradiction
      | cons z ys=>exact Nat.lt_of_lt_of_le (Nat.pow_pos hp0) (Nat.le_add_right ..)
    have bits (i : Nat) : digit p (a-1) i+digit p U i<p := by
      have ct:=sub.count_le i
      rw [digits i] at ct
      have cb : SheatsExchange.CountBound p ys := fun h=>Nat.lt_of_le_of_lt (Nat.le_trans (sub.count_le h) (Nat.le_of_eq (digits h))) (Nat.mod_lt _ hp0)
      rw [show digit p U i=ys.count i from SheatsExchange.budget_digits hp.1 ys cb i]
      by_cases lo : i<j
      · have en : N=p^j-1-(a-1) := by dsimp [N,g];omega
        rw [en,complement_digit hp.1 j (by omega) i lo] at ct
        have dlt : digit p (a-1) i<p := Nat.mod_lt _ hp0
        omega
      · have pw : p^j≤p^i := Nat.pow_le_pow_right hp0 (by omega)
        have ln : N<p^i := by dsimp [N,g];omega
        rw [show digit p N i=0 by simp [digit,Nat.div_eq_of_lt ln]] at ct
        have dl : digit p (a-1) i<p := Nat.mod_lt _ hp0
        omega
    let c:=e-r
    have er : r+c=e := by dsimp [c,e];omega
    have mulEven : e∣U+g*c := by
      apply Nat.dvd_of_mod_eq_zero
      calc
        _=(U%e+(g*c)%e)%e := Nat.add_mod ..
        _=((g*r)%e+(g*c)%e)%e := by rw [md]
        _=(g*r+g*c)%e := (Nat.add_mod ..).symm
        _=0 := by rw [←Nat.mul_add,er,Nat.mul_mod_left]
    let plan : RoundPlan p f a := ⟨j,U,r,c,er,by dsimp [N,g] at bound;omega,bits,
      Nat.lt_of_lt_of_le pos (Nat.le_add_right ..),mulEven⟩
    have v:=round_order A one dom hp size qp ha plan n
    have ex : e*degreeOrder A one dom a (n+1)≤g*(q-r)*(q^(n+1)-1) := by
      change e*degreeOrder A one dom a (n+1)≤g*(1+c)*(q^(n+1)-1) at v
      rwa [show 1+c=q-r by dsimp [e] at er;omega] at v
    exact (compare hq eq critical ex).2
  have single (i : Nat) (mem : i∈xs) : j%f=i%f ∧ p^i%e=g%e := by
    obtain ⟨t,ts,rot,hmod⟩:=unit_residue hp.1 hq j i
    have rlt : p^t<q := Nat.pow_lt_pow_of_lt hp.1 ts
    have rle:=force [i] (List.singleton_sublist.mpr mem) (by simp) (p^t) rlt (by simpa [raw,total] using hmod)
    have tz : t=0 := by
      by_cases z:t=0
      · exact z
      · have := Nat.pow_lt_pow_of_lt hp.1 (by omega : 0<t)
        simp only [Nat.pow_zero] at this;omega
    subst t
    exact ⟨by simpa using rot,by simpa using hmod⟩
  refine ⟨noShift,?_⟩
  cases xs with
  | nil =>
    change 0=N at sval
    have ga : a=p^j := by dsimp [N,g] at sval;omega
    have nz : p^j%e≠0 := by rw [power_residue hp.1 hq];exact Nat.ne_of_gt (Nat.pow_pos hp0)
    exact False.elim (nz (Nat.mod_eq_zero_of_dvd (ga ▸ even)))
  | cons i xs =>
    obtain ⟨same,si⟩:=single i (by simp)
    cases xs with
    | nil =>
      change p^i+0=N at sval
      have lc : i<j := by
        apply (Nat.pow_lt_pow_iff_right hp.1).mp
        dsimp [N,g] at sval;omega
      have dj:=Nat.mod_add_div j f
      have di:=Nat.mod_add_div i f
      rw [same] at dj
      have lt : i/f<j/f := by
        by_cases le : j/f≤i/f
        · have:=Nat.mul_le_mul_left f le;omega
        · omega
      refine ⟨i,j/f-i/f,by omega,?_,?_⟩
      · rw [Nat.mul_sub];omega
      · dsimp [N,g] at sval;omega
    | cons b zs =>
      have sb:=(single b (by simp)).2
      have sub : [i,b].Sublist (i::b::zs) := List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))
      have vv : raw p [i,b]%e=(g*2)%e := by
        change (p^i+(p^b+0))%e=_
        rw [Nat.add_zero,Nat.add_mod,si,sb,←Nat.add_mod,Nat.mul_two]
      have := force [i,b] sub (by simp) 2 hq vv
      omega

end MZV.ThakurVisibility
