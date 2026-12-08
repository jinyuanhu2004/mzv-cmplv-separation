import PrimeGrowth
import CarlitzMomentSeries

/-! Explicit competing allocations below the Carlitz denominator degree. -/
namespace MZV.ImpurePackets
open Packets GeneralGrowth Thakur Carlitz FieldMoments Joint

theorem digit_block {p : Nat} (hp : 1<p) (h u z i : Nat) (hu : u<p^h) :
    digit p (u+p^h*z) i = if i<h then digit p u i else digit p z (i-h) := by
  induction h generalizing u i with
  | zero =>
    have e : u=0 := by simpa using hu
    simp [e]
  | succ h ih =>
    cases i with
    | zero => simp [digit,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    | succ i =>
      rw [next_digit,next_digit,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_div_left _ _ (by omega)]
      have hu' : u/p<p^h := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa only [Nat.pow_succ] using hu)
      rw [ih _ _ hu']
      simp

private theorem digit_bound {p : Nat} (hp : 1<p) (x i : Nat) : digit p x i<p := Nat.mod_lt _ (by omega)

private theorem no_carry_block {p f : Nat} (hp : 1<p) (r c : Nat) (rc : r+c=p^f-1)
    (t L : Nat) (hL : L<p^t) (i : Nat) :
    digit p (L+p^t*c) i + digit p (p^t*(r+p^f*c)) i < p := by
  have ppos : 0<p^f := Nat.pow_pos (by omega)
  have hr : r<p^f := by omega
  rw [digit_block hp t L c i hL,←Nat.zero_add (p^t*(r+p^f*c)),digit_block hp t 0 _ i (Nat.pow_pos (by omega))]
  by_cases e : i<t
  · simpa only [if_pos e,digit,Nat.zero_div,Nat.zero_mod,Nat.add_zero] using digit_bound hp L i
  · simp only [if_neg e]
    let j := i-t
    change digit p c j+digit p (r+p^f*c) j<p
    rw [digit_block hp f r c j hr]
    by_cases g : j<f
    · rw [if_pos g,show c=p^f-1-r by omega,complement_digit hp f hr j g]
      have := digit_bound hp r j
      omega
    · rw [if_neg g]
      have e' : digit p c j=0 := by
        have cmp := Nat.pow_le_pow_right (by omega : 0<p) (show f≤j by omega)
        have : c<p^j := by omega
        simp [digit,Nat.div_eq_of_lt this]
      rw [e',Nat.zero_add]
      exact digit_bound hp _ _

private theorem digitload_sum {p s : Nat} (hp : 1<p) (hs : 0<s) (q : Nat) (ks : List Nat)
    (hg : admissible p q s ks) (i : Nat) :
    digit p (s-1+ks.sum) i=digit p (s-1) i+digitLoad p i ks := by
  induction ks generalizing s with
  | nil => simp [digitLoad]
  | cons k ks ih =>
    rw [List.sum_cons,←Nat.add_assoc,show s-1+k=s+k-1 by omega,ih (s:=s+k) (by omega) hg.2.2,
      digit_sum_without_carry hp hs hg.2.1]
    simp only [digitLoad,Nat.add_assoc]

theorem insert {p q s : Nat} (hp : 1<p) (hs : 0<s) (ks : List Nat)
    (hg : admissible p q s ks) (k : Nat) (pos : 0<k) (dvd : q-1∣k)
    (hc : ∀ i, digit p (s-1+ks.sum) i + digit p k i<p) : admissible p q s (k::ks) := by
  obtain ⟨hpart,_⟩ := (admissible_iff_budget hp q s hs ks).mp hg
  apply (admissible_iff_budget hp q s hs _).mpr
  refine ⟨fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ ⟨pos,dvd⟩) (hpart j),?_⟩
  intro i
  have b := hc i
  rw [digitload_sum hp hs q ks hg] at b
  change digit p (s-1) i+(digit p k i+digitLoad p i ks)<p
  omega

private theorem cost_shift (j : Nat) (ks : List Nat) :
    offsetCost (j+1) ks = ks.sum+offsetCost j ks := by
  induction ks generalizing j with
  | nil => rfl
  | cons k ks ih => change ((j+1)+1)*k+offsetCost ((j+1)+1) ks=(k+ks.sum)+((j+1)*k+offsetCost (j+1) ks)
                    rw [Nat.succ_mul,ih]; omega

theorem cost_cons (k : Nat) (ks : List Nat) :
    offsetCost 0 (k::ks)=(k::ks).sum+offsetCost 0 ks := by
  change 1*k+offsetCost 1 ks=(k+ks.sum)+offsetCost 0 ks
  rw [Nat.one_mul,cost_shift 0]; omega

/-- A low-digit choice with room to save at least one unit at each successive
degree. Its high block splits the q−1 available digits into r and c. -/
structure Seed (p f s : Nat) where
  h : Nat
  U : Nat
  r : Nat
  c : Nat
  split : r+c=p^f-1
  low : s-1+U<p^h
  bits : ∀ i, digit p (s-1) i+digit p U i<p
  live : 0<U
  even : p^f-1∣U+p^h*c
  gain : p^h*(1+c)<s*p^f

/-- A carry-free packet below a power of p, followed by the repeated
complementary high blocks of the round-packet argument. -/
structure RoundPlan (p f s : Nat) where
  h : Nat
  U : Nat
  r : Nat
  c : Nat
  split : r+c=p^f-1
  low : s-1+U<p^h
  bits : ∀ i, digit p (s-1) i+digit p U i<p
  nonzero : 0<U+p^h*c
  even : p^f-1∣U+p^h*c

def roundRows {p f s : Nat} (S : RoundPlan p f s) : Nat → List Nat
  | 0 => [S.U+p^S.h*S.c]
  | n+1 => p^(S.h+f*n)*(S.r+p^f*S.c)::roundRows S n

theorem round_rows_feasible {p f s : Nat} (hp : 1<p) (hq : 1<p^f) (hs : 0<s)
    (S : RoundPlan p f s) (n : Nat) :
    (roundRows S n).length=n+1 ∧ admissible p (p^f) s (roundRows S n) ∧
      ∃ L, L<p^(S.h+f*n) ∧ s-1+(roundRows S n).sum=L+p^(S.h+f*n)*S.c := by
  have spos (i : Nat) : 0<p^i := Nat.pow_pos (by omega)
  have rc := S.split
  induction n with
  | zero =>
    let k := S.U+p^S.h*S.c
    have low := S.low
    have bu : S.U<p^S.h := by omega
    refine ⟨rfl,⟨⟨S.nonzero,S.even⟩,?_,trivial⟩,
      s-1+S.U,by simpa using S.low,by simp [roundRows,Nat.add_assoc]⟩
    intro i
    change digit p (s-1) i+digit p (S.U+p^S.h*S.c) i<p
    rw [digit_block hp S.h S.U S.c i bu]
    by_cases e : i<S.h
    · simpa only [if_pos e] using S.bits i
    · rw [if_neg e]
      have hpow := Nat.pow_le_pow_right (by omega : 0<p) (show S.h≤i by omega)
      have : s-1<p^i := by omega
      simpa only [digit,Nat.div_eq_of_lt this,Nat.zero_mod,Nat.zero_add] using digit_bound hp S.c (i-S.h)
  | succ n ih =>
    obtain ⟨hl,had,L,hL,hsum⟩ := ih
    let t := S.h+f*n
    let q := p^f
    let k := p^t*(S.r+q*S.c)
    have be : S.r+q*S.c=(q-1)*(1+S.c) := by
      have e : q=q-1+1 := by dsimp [q];omega
      have eq : q*S.c=(q-1)*S.c+S.c := by calc
        _ = (q-1+1)*S.c := congrArg (·*S.c) e
        _ = _ := by rw [Nat.add_mul,Nat.one_mul]
      rw [eq]
      rw [Nat.mul_add,Nat.mul_one]
      dsimp only [q] at *;omega
    have hk : 0<k := Nat.mul_pos (spos _) (by rw [be];exact Nat.mul_pos (by dsimp [q];omega) (by omega))
    have dv : q-1∣k := by
      dsimp only [k];rw [be]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
    have exp : p^(S.h+f*(n+1))=p^t*q := by rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_add]
    change (k::roundRows S n).length=_ ∧ admissible p q s (k::roundRows S n) ∧ _
    refine ⟨by simp [hl], insert hp hs _ had k hk dv (fun i => ?_), L+p^t*(q-1),?_,?_⟩
    · rw [hsum]
      exact no_carry_block hp S.r S.c rc t L hL i
    · rw [exp]
      have e : p^t*q=p^t*(q-1)+p^t := by rw [←Nat.mul_succ];congr 1;dsimp [q];omega
      rw [e];change L<p^t at hL;omega
    · rw [exp]
      change s-1+(k+(roundRows S n).sum)=_
      rw [Nat.add_comm k (roundRows S n).sum,←Nat.add_assoc,hsum]
      change L+p^t*S.c+k=_
      dsimp only [k]
      rw [Nat.mul_add,←Nat.mul_assoc]
      have e : p^t*S.c+p^t*S.r=p^t*(q-1) := by rw [←Nat.mul_add,Nat.add_comm S.c S.r,rc]
      omega

private def Seed.plan {p f s : Nat} (S : Seed p f s) : RoundPlan p f s :=
  ⟨S.h,S.U,S.r,S.c,S.split,S.low,S.bits,by have := S.live;omega,S.even⟩

private abbrev rows {p f s : Nat} (S : Seed p f s) := roundRows S.plan

private theorem rows_feasible {p f s : Nat} (hp : 1<p) (hq : 1<p^f) (hs : 0<s)
    (S : Seed p f s) (n : Nat) :
    (rows S n).length=n+1 ∧ admissible p (p^f) s (rows S n) ∧
      ∃ L, L<p^(S.h+f*n) ∧ s-1+(rows S n).sum=L+p^(S.h+f*n)*S.c :=
  round_rows_feasible hp hq hs S.plan n

/-- The cost of the competing allocation beats the Li order in every
positive degree, including degree one. -/
theorem competitor_of_seed {p f s : Nat} (hp : 1<p) (hq : 1<p^f) (hs : 0<s)
    (S : Seed p f s) (d : Nat) (hd : 0<d) :
    ∃ ks, ks.length=d ∧ admissible p (p^f) s ks ∧ d*s+offsetCost 0 ks<ellDegree (p^f) d*s := by
  let q := p^f
  have step (n : Nat) : s+(rows S n).sum<q^(n+1)*s := by
    obtain ⟨_,_,L,hL,he⟩ := rows_feasible hp hq hs S n
    have pt : p^(S.h+f*n)=p^S.h*q^n := by rw [Nat.pow_add,Nat.pow_mul]
    have upper : s+(rows S n).sum≤p^(S.h+f*n)*(1+S.c) := by rw [Nat.mul_add,Nat.mul_one];omega
    have g := Nat.mul_lt_mul_of_pos_right S.gain (Nat.pow_pos (by dsimp [q];omega) : 0<q^n)
    rw [pt] at upper
    apply Nat.lt_of_le_of_lt upper
    calc
      _ = p^S.h*(1+S.c)*q^n := by ac_rfl
      _ < (s*q)*q^n := g
      _ = q^(n+1)*s := by rw [Nat.pow_succ];ac_rfl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  obtain ⟨hl,had,_⟩ := rows_feasible hp hq hs S n
  refine ⟨_,hl,had,?_⟩
  change (n+1)*s+offsetCost 0 (rows S n)<ellDegree q (n+1)*s
  induction n with
  | zero =>
    have hh := step 0
    simpa only [Nat.one_mul,rows,roundRows,Seed.plan,offsetCost,Nat.add_zero,List.sum_cons,List.sum_nil,
      ellDegree,Nat.zero_add,Nat.pow_one] using hh
  | succ n ih =>
    have hh := step (n+1)
    have old := ih (by omega) (rows_feasible hp hq hs S n).1 (rows_feasible hp hq hs S n).2.1 (rows_feasible hp hq hs S n).2.2
    change _+offsetCost 0 (_::rows S n)<_
    rw [cost_cons,Nat.succ_mul,show ellDegree q (n+1+1)=q^(n+1+1)+ellDegree q (n+1) from rfl,Nat.add_mul (q^_) (ellDegree _ _)]
    change _+((rows S (n+1)).sum+_)<_
    omega

private theorem bracket {p s : Nat} (hp : 1<p) (hs : 1<s) (hn : ¬p∣s) :
    ∃ k, p^k<s ∧ s<p^(k+1) := by
  have aux (n : Nat) (hi : s<p^n) : ∃ k, p^k<s ∧ s<p^(k+1) := by
    induction n with
    | zero => simp at hi;omega
    | succ n ih =>
      by_cases h : s<p^n
      · exact ih h
      · refine ⟨n,?_,hi⟩
        apply Nat.lt_of_le_of_ne (by omega)
        intro e
        cases n with
        | zero => simp at e;omega
        | succ n => apply hn;rw [←e,Nat.pow_succ'];exact Nat.dvd_mul_right .. 
  exact aux s (Nat.lt_pow_self hp)

private theorem geometric (q n : Nat) (hq : 1<q) : ∃ v, q^n=1+(q-1)*v := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨1+q*v,by rw [Nat.pow_succ',hv,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q];omega⟩

private theorem rotate {p f : Nat} (hp : 1<p) (hf : 0<f) (h : Nat) :
    ∃ b v, 0<b ∧ b≤p^(f-1) ∧ p^h*b=1+(p^f-1)*v := by
  let j := h%f
  let k := if j=0 then 0 else f-j
  let n := if j=0 then h/f else h/f+1
  have jj : j<f := Nat.mod_lt _ hf
  have he := Nat.mod_add_div h f
  have hk : k<f := by dsimp [k];split <;> omega
  have en : h+k=f*n := by
    dsimp only [k,n];by_cases z : j=0
    · simp only [if_pos z,Nat.add_zero];change j+_=h at he;omega
    · simp only [if_neg z,Nat.mul_succ];change j+_=h at he;omega
  have hq : 1<p^f := Nat.lt_of_lt_of_le hp
    (by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤f by omega))
  obtain ⟨v,hv⟩ := geometric (p^f) n hq
  refine ⟨p^k,v,Nat.pow_pos (by omega),Nat.pow_le_pow_right (by omega) (by omega),?_⟩
  rw [←Nat.pow_add,en,Nat.pow_mul,hv]

/-- Use the top f digits of the complement, together with one available unit
in its low block. Rotation identifies the q-even congruence of this unit. -/
theorem seed_exists {p f s : Nat} (hp : 1<p) (hf : 0<f) (big : p^f<s) (nd : ¬p∣s) :
    Nonempty (Seed p f s) := by
  have pos (i : Nat) : 0<p^i := Nat.pow_pos (by omega)
  have hq : 1<p^f := Nat.lt_of_lt_of_le hp
    (by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤f by omega))
  obtain ⟨k,below,above⟩ := bracket hp (by omega) nd
  have fk : f≤k := by
    apply Classical.byContradiction
    intro no
    have := Nat.pow_le_pow_right (by omega : 0<p) (show k+1≤f by omega)
    omega
  let h := k+1
  let t := h-f
  let q := p^f
  let J := p^t
  let P := p^h
  let D := P-s
  let A := D/J
  let m := D%J
  let U := 1+J*A
  have ht : 0<t := by dsimp [t,h];omega
  have Jpos : 0<J := pos _
  have Jone : 1<J := Nat.lt_of_lt_of_le hp
    (by simpa [J] using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤t by omega))
  have scale : P=J*q := by dsimp [P,J,q];rw [←Nat.pow_add];congr 1;dsimp [t,h];omega
  have lower : J*p^(f-1)<s := by
    dsimp only [J];rw [←Nat.pow_add,show t+(f-1)=k by dsimp [t,h];omega];exact below
  have top : s<P := above
  have dparts : m+J*A=D := Nat.mod_add_div .. 
  have mlt : m<J := Nat.mod_lt _ Jpos
  have pdJ : p∣J := by
    dsimp only [J];obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    rw [hj,Nat.pow_succ'];exact Nat.dvd_mul_right .. 
  have pdP : p∣P := scale ▸ Nat.dvd_mul_right_of_dvd pdJ _
  have nrem : ¬p∣m := by
    intro hm
    have dv : p∣D := dparts ▸ Nat.dvd_add hm (Nat.dvd_mul_right_of_dvd pdJ _)
    exact nd ((show P-D=s by dsimp [D];omega) ▸ Nat.dvd_sub pdP dv)
  have mpos : 0<m := by
    apply Nat.pos_of_ne_zero
    intro hz;exact nrem (hz ▸ Nat.dvd_zero _)
  have small : U≤D := by dsimp [U];omega
  obtain ⟨b,v,bp,bb,rot⟩ := rotate hp hf h
  let r := A+b
  let c := q-1-r
  have rle : r≤q-1 := by
    have ht' : J*(A+b)<J*q := by
      rw [Nat.mul_add,←scale]
      have lb := Nat.mul_le_mul_left J bb
      dsimp only [D] at dparts
      omega
    have := (Nat.mul_lt_mul_left Jpos).mp ht'
    dsimp only [r];omega
  have rc : r+c=q-1 := by dsimp only [c];omega
  have lfit : s-1+U<P := by dsimp only [D] at small;omega
  have even : q-1∣U+P*c := by
    have eJ : J+(q-1)*J=P := by rw [scale,Nat.mul_comm J q,Nat.add_comm J,←Nat.succ_mul];congr 1;dsimp [q];omega
    have eA : J*A+(q-1)*(J*A)=P*A := by rw [←Nat.mul_assoc,←Nat.add_mul,eJ]
    have ev : P*b=1+(q-1)*v := rot
    have e : U+P*c+(q-1)*(J*A+v)=P*(q-1) := by
      change 1+J*A+P*c+(q-1)*(J*A+v)=_
      calc
        _ = P*A+P*b+P*c := by rw [Nat.mul_add];omega
        _ = P*(q-1) := by rw [←Nat.mul_add,←Nat.mul_add];exact congrArg (P*·) rc
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (q-1) (J*A+v))).mpr
    rw [e];exact Nat.dvd_mul_left _ _
  have gain : P*(1+c)<s*q := by
    rw [scale,Nat.mul_right_comm J q]
    apply Nat.mul_lt_mul_of_pos_right _ (pos f)
    have hz : 1+c+A≤q-1 := by dsimp only [r] at rc;omega
    have hv := Nat.mul_le_mul_left J hz
    rw [Nat.mul_add] at hv
    have con : J*(q-1)+J=P := by rw [←Nat.mul_succ,scale];congr 1;dsimp [q];omega
    dsimp only [D] at dparts
    omega
  refine ⟨⟨h,U,r,c,rc,lfit,?_,by dsimp [U];omega,even,gain⟩⟩
  intro i
  by_cases bh : i<h
  · have cd := complement_digit hp h (by dsimp only [P] at top;omega : s-1<p^h) i bh
    have eD : p^h-1-(s-1)=D := by dsimp only [D,P];omega
    rw [eD] at cd
    have units : digit p U i≤digit p D i := by
      rw [←dparts]
      change digit p (1+p^t*A) i≤digit p (m+p^t*A) i
      rw [digit_block hp t 1 A i Jone,digit_block hp t m A i mlt]
      by_cases it : i<t
      · simp only [if_pos it]
        cases i with
        | zero =>
          simp only [digit,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt hp]
          exact Nat.pos_of_ne_zero (fun z => nrem (Nat.dvd_of_mod_eq_zero z))
        | succ j =>
          have hi : 1<p^(j+1) := Nat.lt_of_lt_of_le hp
            (by simpa using Nat.pow_le_pow_right (by omega : 0<p) (show 1≤j+1 by omega))
          simp [digit,Nat.div_eq_of_lt hi]
      · simp only [if_neg it,Nat.le_refl]
    have hbd := digit_bound hp (s-1) i
    omega
  · have hpow := Nat.pow_le_pow_right (by omega : 0<p) (show h≤i by omega)
    have a : s-1<p^i := by dsimp [P] at top;omega
    simp only [digit,Nat.div_eq_of_lt a,Nat.zero_mod,Nat.zero_add]
    exact digit_bound hp _ _

private theorem unique_order {K : Type u} [CutoffRing K] {g : Series K} {a b : Nat}
    (ha : HasXOrder g a) (hb : HasXOrder g b) : a=b := by
  by_cases e : a<b
  · exact False.elim (ha.2 (hb.1 a e))
  by_cases e : b<a
  · exact False.elim (hb.2 (ha.1 b e))
  omega

/-- The first nonzero coefficient of an impure letter occurs strictly
before its Carlitz degree. The sole combinatorial input in extension
fields is finite Carlitz–Sheats uniqueness. -/
theorem impure_order_lt {K : Type u} [CutoffRing K] (A : Alphabet K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    (one : (1:K)≠0) (domain : DomainLaw K) (minimum : FiniteUniqueMinimum p A.elems.length)
    {s d v : Nat} (hs : 0<s) (hd : 0<d) (imp : ¬PureWeight p A.elems.length s)
    (order : HasXOrder (powerSum A d s) v) : v<ellDegree A.elems.length d*s := by
  have ch := characteristic_of_prime_power A one domain hp size
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    by_cases div : p∣s
    · obtain ⟨b,hb⟩ := div
      have bp : 0<b := by by_cases e : b=0 <;> simp_all <;> omega
      have small : b<s := by rw [hb];simpa using Nat.mul_lt_mul_of_pos_right hp.1 bp
      have imp' : ¬PureWeight p A.elems.length b := by
        rintro ⟨j,z,zp,zb,nd,eq⟩
        exact imp ⟨j+1,z,zp,zb,nd,by rw [hb,eq,Nat.pow_succ',Nat.mul_assoc]⟩
      have ord := degreeOrder_spec A one domain bp d
      have lt := ih b small bp imp' ord
      have power := CarlitzSubspace.powerSum_scale_prime_power A one domain hp size d b 1
      rw [Nat.pow_one,Nat.mul_comm b p,←hb,←CarlitzSubspace.series_pow] at power
      rw [power] at order
      have eo := unique_order order (pow_order one domain ord p)
      rw [eo,hb,Nat.mul_comm p b,←Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right lt (by have := hp.1;omega)
    · have big : p^f<s := by
        by_cases bound : s≤A.elems.length
        · exact False.elim (imp ⟨0,s,hs,bound,div,by simp⟩)
        · omega
      have hf : 0<f := by by_cases ef : f=0 <;> simp_all <;> omega
      obtain ⟨S⟩ := seed_exists hp.1 hf big div
      obtain ⟨ys,len,good,lt⟩ := competitor_of_seed hp.1 (size ▸ hq) hs S d hd
      rw [←size] at good lt
      obtain ⟨ks,least⟩ := least_from_finite hp.1 hs minimum ⟨ys,len,good⟩
      have eo := unique_order order (order_from_least A hp.1 hq ch one domain hs least)
      have bd := least.least ys len good
      omega

/-- Complete same-index classification for any finite field whose
Carlitz–Sheats finite minimum is available. -/
theorem mixed_same_index {K : Type u} [CutoffRing K] (A : Alphabet K) {p f : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
    (one : (1:K)≠0) (domain : DomainLaw K) (minimum : FiniteUniqueMinimum p A.elems.length)
    (w : List Nat) (positive : ∀ a∈w,0<a) (c : K) (nz : c≠0) :
    zeta A w=scale c (li A.elems.length w) ↔ (∀ a∈w,PureWeight p A.elems.length a) ∧ c=1 := by
  let v := degreeOrder A one domain
  have localCmp : LocalComparison A A.elems.length (PureWeight p A.elems.length) v := by
    constructor
    · exact fun s hs d => degreeOrder_spec A one domain hs d
    · exact degree_growth_of_carlitz_sheats A hp size hq one domain minimum
    · exact fun s _ pure d => CarlitzSubspace.pure_degree_factor A one domain hp size hq pure d
    · exact fun s hs no d hd => impure_order_lt A hp size hq one domain minimum hs hd no
        (degreeOrder_spec A one domain hs d)
  exact same_index_iff_pure_weights localCmp (by omega) one domain w positive c nz

/-- Over every prime field, the comparison theorem has no minimum,
interpolation, or degree-growth premise. -/
theorem mixed_same_index_prime {K : Type u} [CutoffRing K] (A : Alphabet K) {p : Nat}
    (hp : PrimeBase p) (size : A.elems.length=p) (one : (1:K)≠0) (domain : DomainLaw K)
    (w : List Nat) (positive : ∀ a∈w,0<a) (c : K) (nz : c≠0) :
    zeta A w=scale c (li A.elems.length w) ↔ (∀ a∈w,PureWeight p A.elems.length a) ∧ c=1 := by
  exact mixed_same_index A (f:=1) hp (by simpa using size) (size ▸ hp.1) one domain
    (by rw [size];exact PrimeGrowth.finite_minimum hp.1) w positive c nz

end MZV.ImpurePackets

