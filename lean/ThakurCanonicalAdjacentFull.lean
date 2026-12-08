import ThakurNestedJets
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open GeneralGrowth Packets

/-- For 2R<a<3R and R a binary place, the trial packet (q−1)R−a
has no carries with a−1 whenever q is a multiple of four. The lower
block is the bitwise complement and the upper block is q−4, disjoint
from the single bit 2. -/
theorem binary_half_packet {q a : Nat} (ql : 4≤q) (dq : 4∣q) (j : Nat) (lo : 2*2^j<a) (hi : a<3*2^j)
    (i : Nat) : digit 2 (a-1) i+digit 2 ((q-1)*2^j-a) i<2 := by
  let R:=2^j
  let e:=q-1
  let L:=a-1-2*R
  have rs:0<R:=Nat.pow_pos (by decide)
  have lp:L<R:=by change a<3*R at hi;dsimp [L];omega
  have dec:a-1=L+R*2:=by change 2*R<a at lo;dsimp [L];omega
  have prod:e*R=3*R+(q-4)*R:=by rw [←Nat.add_mul];congr 1;dsimp[e];omega
  have val:e*R-a=R-1-L+R*(q-4) :=by rw [prod,Nat.mul_comm R];change 2*R<a at lo;change a<3*R at hi;dsimp[L];omega
  change digit 2 (a-1) i+digit 2 (e*R-a) i<2
  rw [dec,val,ImpurePackets.digit_block (by decide:1<2) j L 2 i lp,
    ImpurePackets.digit_block (by decide:1<2) j (R-1-L) (q-4) i (by omega)]
  by_cases ij:i<j
  · rw [if_pos ij,if_pos ij,complement_digit (by decide:1<2) j lp i ij]
    have z:digit 2 L i<2:=Nat.mod_lt _ (by decide);omega
  · rw [if_neg ij,if_neg ij]
    by_cases z:i-j=0
    · rw [z,show digit 2 2 0=0 by decide,Nat.zero_add];exact Nat.mod_lt _ (by decide)
    by_cases u:i-j=1
    · obtain ⟨n,hn⟩:=dq
      have d : digit 2 (q-4) 1=0 := by
        rw [hn];change ((4*n-4)/2)%2=0;omega
      rw [u,d,show digit 2 2 1=1 by decide];decide
    · have huge : 2<2^(i-j):=Nat.lt_of_lt_of_le (show 2<2^2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show digit 2 2 (i-j)=0 by simp [digit,Nat.div_eq_of_lt huge],Nat.zero_add]
      exact Nat.mod_lt _ (by decide)

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq one hd

theorem half_first (p2:p=2) (large:2<q₀) {H a : Nat} (pp:∃j,H=p^j)
    (lo:H<a) (hi:2*a<3*H) (even:q₀-1∣a) : degreeOrder A one hd a 1≤(q₀-1)*H := by
  subst p
  have q4 : 4∣q₀ := by
    have ff:2≤f:=by
      by_cases le:f≤1
      · have h:=Nat.pow_le_pow_right (show 0<2 by decide) le;rw [←size] at h;omega
      · omega
    exact ⟨2^(f-2),by rw [size,show 4=2^2 by decide,←Nat.pow_add,show 2+(f-2)=f by omega]⟩
  have ge : 4≤q₀ :=by obtain ⟨i,e⟩:=q4;omega
  obtain ⟨j,rfl⟩:=pp
  cases j with
  | zero=>simp only [Nat.pow_zero] at lo hi;omega
  | succ j=>
    let R:=2^j
    let q:=q₀
    let a':=(q-1)*R-a
    have eq : 2^(j+1)=2*R:=Nat.pow_succ' ..
    rw [eq] at lo hi ⊢
    have ar : a<3*R:=by omega
    have er : 3*R≤(q-1)*R:=Nat.mul_le_mul_right R (by change 3≤q₀-1;omega)
    have good : admissible 2 q a [a'] := ⟨⟨by dsimp[a'];omega,Nat.dvd_sub (Nat.dvd_mul_right _ _) even⟩,
      fun i=>binary_half_packet ge q4 j lo ar i,trivial⟩
    have ap:0<a:=by omega
    have ch:=characteristic_of_prime_power A one hd hp size
    obtain ⟨ks,least⟩:=least_from_finite hp.1 ap (field_minimum A hp size hq) ⟨[a'],rfl,good⟩
    have val:=unique_order (degreeOrder_spec A one hd ap 1) (order_from_least A hp.1 hq ch one hd ap least)
    have minimal:=least.least [a'] rfl good
    rw [val,Nat.one_mul]
    have low : offsetCost 0 ks≤a':=by simpa [offsetCost] using minimal
    have total : a+a'=(q-1)*R:=by dsimp[a'];omega
    exact Nat.le_trans (by omega:a+offsetCost 0 ks≤(q-1)*R)
      (Nat.mul_le_mul_left (q-1) (show R≤2*R by omega))

/-- Complete adjacent-depth comparison for the actual canonical tails
over every finite field of size greater than two. -/
theorem canonical_adjacent_complete {H g h : Nat} (hg : ∃j,g=p^j) (hh : ∃j,h=p^j)
    (k l r a b : Nat) (bg : q₀*H=q₀^(k+1)*g) (ch : H=q₀^(l+1)*h)
    (gb : g<q₀*H) (hc : h<H) (large : 2<q₀) (lam : K) (nz : lam≠0)
    (wt : a+1+(q₀*H*q₀^r-g)=b+1+(q₀*H*q₀^r-h))
    (per : Analytic.Jets.PeriodLine q₀ (a+1+(q₀*H*q₀^r-g))
      (strictResidual A (a+1) (b+1) (word q₀ (q₀*H) g r) (word q₀ H h (r+1)) lam)) (P : Word) :
    ¬Linked (zeta A) (P++(a+1)::word q₀ (q₀*H) g r) (P++(b+1)::word q₀ H h (r+1)) := by
  let q:=q₀
  let V:=q*H*q^r
  let U:=word q (q*H) g r
  let W:=word q H h (r+1)
  let v:=degreeOrder A one hd
  have posq : 0<q:=by dsimp[q];omega
  have top : H*q^(r+1)=V:=by dsimp [V];rw [Nat.pow_succ];ac_rfl
  have su : U.sum=V-g:=canonical_word_sum posq (Nat.le_of_lt gb) r
  have sw : W.sum=V-h:=(canonical_word_sum posq (Nat.le_of_lt hc) (r+1)).trans (congrArg (·-h) top)
  have eU:=canonical_even_entries hq k bg r
  have heads:=adjacent_heads_even one hd A hp size hq (by omega:0<a+1) (by omega:0<b+1) (canonical_positive hq gb _) (canonical_positive hq hc _)
    eU (canonical_even_entries hq l ch (r+1)) (by simp [word_length])
    (by change a+1+U.sum=b+1+W.sum;rw [su,sw];exact wt) nz (by change Analytic.Jets.PeriodLine q (a+1+U.sum) _;rw [su];exact per)
  by_cases old : a+1≤H ∨ (3≤p ∧ (3<q₀ ∨ a+1≠2*H))
  · exact canonical_adjacent_of_period one hd A hp size hq hg hh k l r bg ch gb hc large (by omega) (by omega) lam nz old wt per P
  have high : H<a+1:=Nat.lt_of_not_ge (fun d=>old (Or.inl d))
  have gH : H=q^k*g := by
    apply Nat.eq_of_mul_eq_mul_left posq
    rw [←Nat.mul_assoc,←Nat.pow_succ'];exact bg
  have gh : g≤H:=gH ▸ Nat.le_mul_of_pos_left g (Nat.pow_pos posq)
  have hqH : H≤q*H:=Nat.le_mul_of_pos_left _ posq
  have bv : q*H≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos posq)
  let t:=a+1-g
  have ja : t+g=a+1:=by dsimp[t];omega
  have ib : t+h=b+1:=by change a+1+(V-g)=b+1+(V-h) at wt;omega
  have wv : V+t=a+1+(V-g):=by omega
  have dt : q₀*H=H*q₀^(0+1):=by simp [Nat.mul_comm]
  have cap:=canonical_tail_cap one hd A hp size hq hg hh k l r 0 bg ch gb hc dt lam nz (t:=t)
    (by rw [show q₀*H*q₀^r+t=a+1+(V-g) from wv,ja,ib,show 0+1+r=r+1 by omega];exact per)
  have first : v (a+1) 1≤(q-1)*H := by
    by_cases max:g=H
    · have even : q-1∣a+1+(V-g) := by
        rw [←su]
        have sum : ∀I : Word,(∀x∈I,q-1∣x)→q-1∣I.sum := by
          intro I;induction I with
          | nil=>intro _;exact Nat.dvd_zero _
          | cons b W ih=>intro ev;exact Nat.dvd_add (ev _ (by simp)) (ih (fun x h=>ev _ (List.mem_cons_of_mem _ h)))
        exact Nat.dvd_add heads.1 (sum _ eU)
      have nested:=canonical_nested_bound one hd A hp size hq hg hh k l r (r+1) a b bg ch gb hc (by omega)
        top.symm (by rw [top];exact wt) (by change V<a+1+(V-g);omega) even lam nz per
      have growth:=SheatsExchange.degree_growth A hp size hq one hd
      have step:=growth (b+1) (by omega) 0 1 (by decide)
      rw [degreeOrder_zero A one hd (by omega)] at step
      change 0<v (b+1) 1 at step
      change min (v (a+1) 1+(V-q*H)) (v (b+1) 1+(V-H))≤min (V-g) (V-h) at nested
      have cost : q*H=(q-1)*H+H:=by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
      omega
    · have kk : 0<k := by
        by_cases z:k=0
        · rw [z,Nat.pow_zero,Nat.one_mul] at gH;omega
        · omega
      have qt : q*g≤H:=by
        rw [gH];apply Nat.mul_le_mul_right
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right posq (show 1≤k by omega)
      have noend : a+1≠2*H:=by omega
      have p2 : p=2:=by have:=hp.1;apply Classical.byContradiction;intro ne;exact old (Or.inr ⟨by omega,Or.inr noend⟩)
      have q4 : 4≤q := by
        by_cases ff : f≤1
        · have u:=Nat.pow_le_pow_right (show 0<2 by decide) ff;change 2^f≤2 at u;have zq:q₀=2^f:=size.trans (by rw [p2]);omega
        · have e:=Nat.pow_le_pow_right (show 0<2 by decide) (show 2≤f by omega)
          change 4≤2^f at e
          dsimp[q];rw [size,p2];exact e
      have fg:=Nat.le_trans (Nat.mul_le_mul_right g q4) qt
      have Hpow : ∃j,H=p^j:=by obtain ⟨i,ej⟩:=hh;exact ⟨f*(l+1)+i,by rw [ch,ej,size,Nat.pow_add p (f*(l+1)) i,Nat.pow_mul]⟩
      exact half_first one hd A hp size hq p2 large Hpow high (by omega) heads.1
  exact adjacent_first_order one hd A hp size hq hg hh ⟨k+1,bg⟩ ⟨l+1,ch⟩ gb hc heads.1 first r P

end MZV.ThakurGauss
