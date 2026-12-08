import ThakurRegularDoublePairs
import ThakurEvenTwoPackets
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint CarlitzCanonical WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K)
variable {f : Nat} (hp : PrimeBase 2) (size : A.elems.length=2^f) (large : 2<A.elems.length)
local notation "q₀" => A.elems.length
include hp size large one hd

/-- Under an actual prefixed relation the longer bare staircase can only
be smaller. Its inequality is strict as soon as a prefix letter is present. -/
theorem bare_slope_of_link {P I J : Word} (len : I.length<J.length)
    (rel : Linked (zeta A) (P++I) (P++J)) :
    let v:=degreeOrder A one hd
    (P=[] → minChainOrder v I=minChainOrder v J) ∧ (P≠[] → minChainOrder v J<minChainOrder v I) := by
  let v:=degreeOrder A one hd
  have grow:=SheatsExchange.degree_growth A hp size (by omega) one hd
  have os:=zeta_order A one hd grow _ rel.1 rel.2.2.1
  have ot:=zeta_order A one hd grow _ rel.2.1 rel.2.2.2.1
  have eq : minChainOrder v (P++I)=minChainOrder v (P++J):=by
    rcases rel.2.2.2.2 with ⟨_,nz,e⟩|⟨_,nz,e⟩
    · exact order_eq_of_scaled hd nz os ot e
    · exact (order_eq_of_scaled hd nz ot os e).symm
  constructor
  · intro e;subst P;exact eq
  · intro ne;cases P with
    | nil=>exact False.elim (ne rfl)
    | cons x P=>
      have pos : Positive (x::P):=fun z hz=>rel.2.2.1 z (List.mem_append_left _ hz)
      have tail (u : Word) (pu : Positive u) (low : minChainOrder v I≤minChainOrder v J) :
          minChainOrder v (u++I)≤minChainOrder v (u++J) := by
        induction u with
        | nil=>exact low
        | cons b us ih=>
          change v b (us++I).length+minChainOrder v (us++I)≤v b (us++J).length+minChainOrder v (us++J)
          exact Nat.add_le_add (Nat.le_of_lt (grow b (pu b (by simp)) _ _ (by simp;omega))) (ih (fun y hy=>pu y (List.mem_cons_of_mem _ hy)))
      apply Nat.lt_of_not_ge;intro le
      have low:=tail P (fun y hy=>pos y (List.mem_cons_of_mem _ hy)) le
      have strict:=grow x (pos x (by simp)) (P++I).length (P++J).length (by simp;omega)
      change v x (P++I).length+minChainOrder v (P++I)=v x (P++J).length+minChainOrder v (P++J) at eq
      change v x (P++I).length<v x (P++J).length at strict;omega

/-- Necessary arithmetic data of any larger even-field collision between
a singleton and a double. Equalities and strict inequalities distinguish
the empty and nonempty prefix without introducing a period hypothesis. -/
theorem even_singleton_collision {C a b j : Nat} (pC : 0<C) (pa : 0<a) (pb : 0<b) (ev : q₀-1∣a)
    (J : Word) (len : J.length=2) (st : minChainOrder (degreeOrder A one hd) J=(q₀-1)*2^j)
    (small : a<2^(j+1)) (shift : a≤b+2^j) (P : Word) (rel : Linked (zeta A) (P++[a,(q₀-1)*C]) (P++b::J)) :
    let q:=q₀;let H:=2^j;let v:=degreeOrder A one hd
    ∃ i k,0<k ∧ 2*H=q^k*2^i ∧ a=2*H-2^i ∧ v a 1=2*((q-1)*H) ∧
      (P=[]→v b 2=(q-1)*H) ∧ (P≠[]→v b 2<(q-1)*H) := by
  let H:=2^j
  let q:=q₀
  let L:=(q-1)*H
  let v:=degreeOrder A one hd
  let c:=(q-1)*C
  have pc : 0<c:=Nat.mul_pos (by dsimp[q];omega) pC
  have len':([a,c]:Word).length<(b::J).length:=by simp [len]
  have bounds:=bare_slope_of_link one hd A hp size large len' rel
  change (P=[]→v a 1+(v c 0+0)=v b J.length+minChainOrder v J) ∧
    (P≠[]→v b J.length+minChainOrder v J<v a 1+(v c 0+0)) at bounds
  rw [show v c 0=0 from degreeOrder_zero A one hd pc,Nat.zero_add,Nat.add_zero,len,st] at bounds
  change (P=[]→v a 1=v b 2+L) ∧ (P≠[]→v b 2+L<v a 1) at bounds
  have le : v b 2+L≤v a 1:=by by_cases pe:P=[];exact Nat.le_of_eq (bounds.1 pe).symm;exact Nat.le_of_lt (bounds.2 pe)
  obtain ⟨m,br⟩:=degree_order_residue one hd A hp size (by omega) pb 2
  change v b 2=2*b+(q-1)*m at br
  rcases even_endpoint_first one hd A hp size large j a pa small ev with low|out
  · change v a 1<q*H at low
    have qs : L+H=q*H:=by dsimp[L];rw [←Nat.succ_mul,show (q-1).succ=q by dsimp[q];omega]
    have high : 3*H≤2*a:=by
      apply Nat.le_of_not_lt;intro hi
      have vsmall:v a 1≤L:=by
        by_cases h:a≤H
        · have hpH : 0<H:=Nat.pow_pos (by decide)
          have eh : 2*H≤L:=Nat.mul_le_mul_right _ (by dsimp[q];omega)
          exact small_first one hd A hp size (by omega) (field_minimum A hp size (by omega)) ⟨j,rfl⟩ pa ev (Or.inl h) (by change a<L;omega)
        · exact half_first one hd A hp size (by omega) rfl large ⟨j,rfl⟩ (by omega) hi ev
      omega
    change a≤b+H at shift;omega
  · obtain ⟨i,k,pk,full,delta,nu⟩:=out
    have pow : 2^(j+1)=2*H:=Nat.pow_succ' ..
    rw [pow] at full delta nu
    refine ⟨i,k,pk,full,delta,?_,?_,?_⟩
    · change v a 1=2*L;change v a 1=(q-1)*(2*H) at nu;rw [nu];dsimp[L];ac_rfl
    · intro pe;have h:=bounds.1 pe;change v b 2=L
      change v a 1=(q-1)*(2*H) at nu
      have o : v a 1=2*L:=nu.trans (by dsimp[L];ac_rfl)
      omega
    · intro pe;have h:=bounds.2 pe;change v b 2<L
      change v a 1=(q-1)*(2*H) at nu
      have o : v a 1=2*L:=nu.trans (by dsimp[L];ac_rfl)
      omega


omit [CutoffRing K] one hd A hp size large in
private theorem odd_not_dvd_two_power {e:Nat} (large:1<e) (odd:e%2=1) (j:Nat) : ¬e∣2^j := by
  induction j with
  | zero=>intro d;have v:=Nat.le_of_dvd (by decide:0<2^0) d;omega
  | succ k ih=>
    rintro ⟨n,eq⟩
    have z : n%2=0:=by
      have q:=congrArg (·%2) eq
      change 2^(k+1)%2=(e*n)%2 at q
      rw [Nat.pow_succ',Nat.mul_mod_right,Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod] at q;exact q.symm
    have d : n=2*(n/2):=by have h:=Nat.mod_add_div n 2;omega
    have t : 2*2^k=2*(e*(n/2)):=by rw [←Nat.pow_succ',eq];rw [d] at eq;calc e*n=e*(2*(n/2)):=congrArg (e*·) d
                                                                        _=2*(e*(n/2)):=by ac_rfl
    exact ih ⟨n/2,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) t⟩

/-- The exceptional binary digit shape, the strict bare-valuation gap,
and the necessity of a nonempty prefix are all forced. -/
structure EvenCollision (a b H : Nat) (P : Word) : Prop where
  nonempty : P≠[]
  unit : ∃i k,0<k ∧ 2*H=q₀^k*2^i ∧ a=2*H-2^i
  first : degreeOrder A one hd a 1=2*((q₀-1)*H)
  second : degreeOrder A one hd b 2<(q₀-1)*H

theorem even_endpoint_necessary {C a b H : Nat} (pC : 0<C) (pa : 0<a) (pb : 0<b)
    (W : Word) (powers : ∃j,H=2^j) (pw : Positive W) (ev : ∀x∈W,q₀-1∣x) (len : W.length=2)
    (st : minChainOrder (degreeOrder A one hd) W=(q₀-1)*H) (small : a≤2*H) (shift : a≤b+H)
    (lam : K) (nz : lam≠0) (wt : a+(q₀-1)*C=b+W.sum)
    (per : Analytic.Jets.PeriodLine q₀ (a+(q₀-1)*C) (strictResidual A a b [(q₀-1)*C] W lam))
    (P : Word) (rel : Linked (zeta A) (P++[a,(q₀-1)*C]) (P++b::W)) : EvenCollision one hd A a b H P := by
  have hq : 1<q₀:=by omega
  have cp : 0<(q₀-1)*C:=Nat.mul_pos (by omega) pC
  have ps : Positive [(q₀-1)*C]:=by intro x hx;rw [List.mem_singleton.mp hx];exact cp
  have heads:=adjacent_heads_even one hd A hp size hq pa pb ps pw
    (fun x hx=>List.mem_singleton.mp hx ▸ Nat.dvd_mul_right (q₀-1) C) ev len
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) nz
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per)
  obtain ⟨j,rfl⟩:=powers
  have pf : 0<f:=by apply Nat.pos_of_ne_zero;intro z;rw [z,Nat.pow_zero] at size;omega
  obtain ⟨d,ed⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:f≠0)
  have odd : (q₀-1)%2=1:=by rw [size,ed,Nat.pow_succ'];have y:=Nat.pow_pos (by decide:0<2) (n:=d);omega
  have sma : a<2^(j+1):=by
    rw [Nat.pow_succ'];apply Nat.lt_of_le_of_ne small
    intro e;apply odd_not_dvd_two_power (by omega:1<q₀-1) odd (j+1)
    rw [Nat.pow_succ',←e];exact heads.1
  obtain ⟨i,k,pk,fm,am,v,s,t⟩:=even_singleton_collision one hd A hp size large pC pa pb heads.1 W len st sma shift P rel
  have ne : P≠[]:=fun pe=>even_second_order_ne one hd A hp size large b j pb heads.2 (s pe)
  exact ⟨ne,⟨i,k,pk,fm,am⟩,v,t ne⟩


/-- Every possible even-field collision for a singleton against either
kind of nondiagonal double has the exceptional one-bit shape. -/
theorem regular_even_collision {V : Word} {B g : Nat} (R : RegularTail one hd A (p:=2) (by omega:1<q₀) V B g 1)
    (C a b : Nat) (pC : 0<C) (lam : K) (nz : lam≠0) :
    let c:=(q₀-1)*C
    a+1+c=b+1+V.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] V lam) →
    ∀P,Linked (zeta A) (P++[a+1,c]) (P++(b+1)::V) → EvenCollision one hd A (a+1) (b+1) B P := by
  dsimp only;intro wt per P rel
  have h:=singleton_regular_cap one hd A hp size (by omega) R C a b pC large lam nz wt per
  have cap: a+1≤2*B:=by have:=h.2;have:=Nat.sub_le B ((q₀-1)*Terminal.lucasMaximum 2 q₀ C);omega
  have ord:=h.1
  change q₀*(C-Terminal.lucasMaximum 2 q₀ C)=q₀*B at ord
  have cb : B≤C:=by have:=Nat.eq_of_mul_eq_mul_left (by omega:0<q₀) ord;omega
  have shift : a+1≤b+1+B:=by
    have mc:=Nat.mul_le_mul_left (q₀-1) cb
    have full : (q₀-1)*B+B=q₀*B:=by rw [←Nat.succ_mul,show (q₀-1).succ=q₀ by omega]
    have wm:=R.weight;rw [show B*q₀^1=q₀*B by simp [Nat.mul_comm]] at wm
    omega
  have st:=R.stair
  change minChainOrder (degreeOrder A one hd) V=B*q₀^1-B+0 at st
  have sto : minChainOrder (degreeOrder A one hd) V=(q₀-1)*B:=by rw [st];simp [Nat.sub_mul,Nat.mul_sub,Nat.mul_comm]
  have pv : Positive V:=by obtain ⟨_,_,_,_,pv,_⟩:=R.profile;exact pv
  exact even_endpoint_necessary one hd A hp size large pC (by omega) (by omega) V R.power pv R.even R.length sto cap shift
    lam nz wt per P rel

/-- Analogous full reduction for the diagonal exceptional double. -/
theorem diagonal_even_collision (i C a b : Nat) (pC : 0<C) (lam : K) (nz : lam≠0) :
    let q:=q₀;let e:=q-1;let J:=2^i;let H:=q*J;let c:=e*C;let W:=[e*J,e*(e*J)]
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    ∀P,Linked (zeta A) (P++[a+1,c]) (P++(b+1)::W) → EvenCollision one hd A (a+1) (b+1) H P := by
  dsimp only;intro wt per P rel
  let q:=q₀;let e:=q-1;let J:=2^i;let H:=q*J;let c:=e*C;let W:=[e*J,e*(e*J)]
  have cap:=singleton_diagonal_cap one hd A hp size (by omega) i C a b pC large lam nz wt per
  change b+1≤H ∧ a+1<2*H at cap
  have ep : 0<e:=by dsimp[e,q];omega
  have jp : 0<J:=Nat.pow_pos (by decide)
  have pc : 0<c:=Nat.mul_pos ep pC
  have ps : Positive [c]:=by intro x hx;rw [List.mem_singleton.mp hx];exact pc
  have pr : TerminalProfile A 2 [c] (Terminal.terminalOrder 2 q C):=⟨[],C,rfl,rfl,ps,singleton_all_euler one hd A hp size (by omega) pC⟩
  have dio:=diagonal_terminal_profile one hd A hp size (by omega) i
  have scale:=terminal_profiles_equal one hd A hp size (by omega) pr dio a b (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) lam nz
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per)
  change q*(C-Terminal.lucasMaximum 2 q C)=q*(e*J) at scale
  have Cbound : e*J≤C:=by have:=Nat.eq_of_mul_eq_mul_left (by dsimp[q];omega:0<q) scale;omega
  have h : e*J+J=H:=by change e*J+J=q*J;rw [←Nat.succ_mul,show e.succ=q by dsimp[e];omega]
  have shift : a+1≤b+1+H:=by
    have z:=Nat.mul_le_mul_left e Cbound
    change a+1+c=b+1+(e*J+(e*(e*J)+0)) at wt
    change e*(e*J)≤c at z;omega
  obtain ⟨_,_,_,_,pw,_⟩:=dio
  have ev : ∀x∈W,e∣x:=by intro x hx;simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with h|h;rw [h];exact Nat.dvd_mul_right ..;rw [h];exact Nat.dvd_mul_right ..
  have pp : ∃j,H=2^j:=⟨f+i,by dsimp[H,J,q];rw [size,Nat.pow_add]⟩
  have st : minChainOrder (degreeOrder A one hd) W=e*H:=special_double_stair one hd A hp size (by omega)
    ⟨i,rfl⟩ (Nat.mul_pos ep (Nat.mul_pos ep jp))
  exact even_endpoint_necessary one hd A hp size large pC (by omega) (by omega) W pp pw ev rfl st
    (Nat.le_of_lt cap.2) shift lam nz wt per P rel

end MZV.ThakurGauss

