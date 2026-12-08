import ThakurVisibilityShape
import Reversal
import CarlitzAnalyticLeading
import CarlitzAnalyticJets

/-! The bivariate coefficient in the reversal obstruction. The two variables
are the reversal variable z (outer series) and the formal theta (inner series).
All products in this file are ordinary products of formal polynomials. -/
namespace MZV.ThakurVisibility.Reversed
open Thakur CutoffRing Carlitz Carlitz.Analytic FiniteFieldAverage FieldMoments PacketCoefficients

variable {K : Type u} {R : Type v} {T : Type w} [CutoffRing K] [CutoffRing R] [CutoffRing T]
private local instance {S : Type u} [CutoffRing S] : Std.Associative (fun a b : S=>a*b) := ⟨mul_assoc⟩
private local instance {S : Type u} [CutoffRing S] : Std.Commutative (fun a b : S=>a*b) := ⟨mul_comm⟩
abbrev Bi (K : Type u) := Series (Series K)
def bi (z t : Nat) : Bi K := monomial z (monomial t 1)

/-- One binomial factor, applied to an arbitrary function of its selected
multiplicity. This is Pascal's rule with alternating signs. -/
def choose : Nat → (Nat→R) → R
  | 0,F=>F 0
  | n+1,F=>choose n F-choose n (fun i=>F (i+1))

def fold (m : Nat) : Nat → (List Nat→R) → R
  | 0,F=>F []
  | n+1,F=>choose m (fun c=>fold m n (fun cs=>F (c::cs)))

theorem choose_map (M : R→T) (sub : ∀a b,M (a-b)=M a-M b) (n : Nat) (F : Nat→R) :
    M (choose n F)=choose n (fun c=>M (F c)) := by
  induction n generalizing F with
  | zero=>rfl
  | succ n ih=>simp only [choose,sub,ih]

theorem fold_map (M : R→T) (sub : ∀a b,M (a-b)=M a-M b) (n m : Nat) (F : List Nat→R) :
    M (fold m n F)=fold m n (fun cs=>M (F cs)) := by
  induction n generalizing F with
  | zero=>rfl
  | succ n ih=>simp only [fold,choose_map M sub,ih]

theorem choose_congr (n : Nat) {F G : Nat→R} (same : ∀i,F i=G i) : choose n F=choose n G :=
  congrArg (choose n) (funext same)

theorem fold_congr (m n : Nat) {F G : List Nat→R} (same : ∀cs,cs.length=n→F cs=G cs) :
    fold m n F=fold m n G := by
  induction n generalizing F G with
  | zero=>exact same [] rfl
  | succ n ih=>apply choose_congr;intro c;apply ih;intro cs l;exact same (c::cs) (by simp [l])

private theorem bi_mul (a b c d : Nat) : bi (K:=K) a b*bi c d=bi (a+c) (b+d) := by
  rw [bi,bi,mono_mul,mono_mul,mul_one];rfl

private theorem bi_pow (a b n : Nat) : powK (bi (K:=K) a b) n=bi (a*n) (b*n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [powK,ih,bi_mul,Nat.mul_succ,Nat.mul_succ,Nat.add_comm a,Nat.add_comm b]

theorem choose_pow (A : R) (n : Nat) : choose n (powK A)=powK (1-A) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change choose n (powK A)-choose n (fun i=>A*powK A i)=_
    rw [←choose_map (A*·) (mul_sub A),ih,powK,sub_mul,one_mul]

/-- The product with spacing u, descending to an ordinary binomial after
Frobenius when u is the characteristic-primary part of its exponent. -/
def product (q u m : Nat) : Nat → Nat → Bi K
  | _,0=>1
  | s,d+1=>powK (1-bi (u*q^s) u) m*product q u m (s+1) d

theorem expand (q u m d s : Nat) :
    product (K:=K) q u m s d=fold m d (fun cs=>bi (u*q^s*digitValue q cs) (u*cs.sum)) := by
  induction d generalizing s with
  | zero=>rfl
  | succ d ih=>
    let A:=bi (K:=K) (u*q^s) u
    let P:=product (K:=K) q u m (s+1) d
    change powK (1-A) m*P=choose m _
    rw [←choose_pow,choose_map (·*P) (fun a b=>sub_mul a b P)]
    apply choose_congr;intro c
    dsimp only [P];rw [ih,fold_map (powK A c*·) (mul_sub _)]
    apply fold_congr;intro cs _
    change powK (bi (u*q^s) u) c*bi (u*q^(s+1)*digitValue q cs) (u*cs.sum)=_
    rw [bi_pow,bi_mul]
    congr 1
    · change u*q^s*c+u*q^(s+1)*digitValue q cs=u*q^s*(c+q*digitValue q cs)
      rw [Nat.mul_add,Nat.pow_succ];ac_rfl
    · exact (Nat.mul_add ..).symm

private theorem choose_zero (m : Nat) : choose m (fun _=>(0:R))=0 := by
  induction m with
  | zero=>rfl
  | succ m ih=>change choose m _-choose m _=_;rw [ih,sub_eq_add_neg,neg_zero,add_zero]

private theorem choose_single_zero (b : R) (m : Nat) : choose m (fun c=>if c=0 then b else 0)=b := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    change choose m (fun c=>if c=0 then b else 0)-choose m (fun c=>if c+1=0 then b else 0)=_
    simp only [ih,Nat.succ_ne_zero,if_false,choose_zero,sub_eq_add_neg,neg_zero,add_zero]

private theorem choose_single_one (b : R) (m : Nat) : choose m (fun c=>if c=1 then b else 0)= -(natScalar m*b) := by
  induction m with
  | zero=>change 0= -(0*b);rw [zero_mul,neg_zero]
  | succ m ih=>
    change choose m (fun c=>if c=1 then b else 0)-choose m (fun c=>if c+1=1 then b else 0)=_
    have sh : (fun c : Nat=>if c+1=1 then b else 0)=(fun c=>if c=0 then b else 0) := by funext c;simp
    rw [sh,ih,choose_single_zero,natScalar,add_mul,one_mul,sub_eq_add_neg]
    apply neg_unique
    rw [show -(natScalar m*b)+ -b+(natScalar m*b+b)=(-(natScalar m*b)+(natScalar m*b))+(-b+b) by
      letI : Std.Associative (fun x y : R=>x+y) := ⟨add_assoc⟩
      letI : Std.Commutative (fun x y : R=>x+y) := ⟨add_comm⟩
      ac_rfl,left_neg,left_neg,add_zero]

private theorem path_sum (j h : Nat) : (List.replicate j 1++List.replicate h 0).sum=j := by
  induction j with
  | zero=>
    simp only [List.replicate_zero,List.nil_append]
    induction h with
    | zero=>rfl
    | succ h ih=>simp [List.replicate_succ,ih]
  | succ j ih=>simp [List.replicate_succ,ih,Nat.add_comm]

private theorem path_value (q j h : Nat) : digitValue q (List.replicate j 1++List.replicate h 0)=geometricDigits q j := by
  induction j with
  | zero=>
    simp only [List.replicate_zero,List.nil_append]
    induction h with
    | zero=>rfl
    | succ h ih=>simp [List.replicate_succ,digitValue,ih,geometricDigits]
  | succ j ih=>simp [List.replicate_succ,digitValue,geometricDigits,ih]

theorem fold_zero (m n : Nat) : fold m n (fun _=>(0:R))=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [fold,ih,choose_zero]

private theorem fold_match (m : Nat) (cs : List Nat) (b : R) (bounds : ∀i∈cs,i≤1) :
    fold m cs.length (fun xs=>if xs=cs then b else 0)=powK (-natScalar m) cs.sum*b := by
  induction cs with
  | nil=>change b=1*b;rw [one_mul]
  | cons a cs ih=>
    have hh:=ih (fun x hx=>bounds x (List.mem_cons_of_mem _ hx))
    have val : ∀ i, fold m cs.length (fun xs=>if i::xs=a::cs then b else 0)=
        if i=a then powK (-natScalar m) cs.sum*b else 0 := by
      intro i
      by_cases eq:i=a
      · subst i;simp only [List.cons.injEq,true_and,if_pos rfl];exact hh
      · simp only [List.cons.injEq,eq,false_and,if_false,fold_zero]
    change choose m (fun i=>fold m cs.length (fun xs=>if i::xs=a::cs then b else 0))=_
    rw [choose_congr m val]
    have ab:=bounds a (List.mem_cons_self ..)
    rcases (by omega : a=0 ∨ a=1) with rfl|rfl
    · rw [choose_single_zero];simp
    · rw [choose_single_one,List.sum_cons,Nat.one_add,powK,←neg_mul];ac_rfl

/-- The precise bidegree of the reversal witness. This is the coefficient
in the actual finite polynomial product, over every commutative coefficient
ring. Taking more than j factors leaves it unchanged. -/
theorem witness_coefficient {q u : Nat} (hq : 1<q) (hu : 0<u) (m j h : Nat) :
    ((product (K:=K) q u m 0 (j+h)).coeff (u*geometricDigits q j)).coeff (u*j)=powK (-natScalar m) j := by
  rw [expand]
  let f (S : Bi K) := (S.coeff (u*geometricDigits q j)).coeff (u*j)
  change f (fold m (j+h) _)=_
  rw [fold_map f (by intros;rfl)]
  let path := List.replicate j 1++List.replicate h 0
  have plen : path.length=j+h := by simp [path]
  have sums : path.sum=j := path_sum j h
  have vals : digitValue q path=geometricDigits q j := path_value q j h
  have hit (xs : List Nat) (xslen : xs.length=j+h) :
      f (bi (u*q^0*digitValue q xs) (u*xs.sum))=if xs=path then 1 else 0 := by
    by_cases eq:xs=path
    · subst xs
      simp [f,bi,monomial,vals,sums]
    · rw [if_neg eq]
      by_cases va : digitValue q xs=geometricDigits q j
      · have sm : xs.sum≠j := by
          intro ss
          obtain ⟨k,hk⟩:=(geometricDigits_no_carry q j hq xs va).2 ss
          have sz:=congrArg List.length hk
          simp only [List.length_append,List.length_replicate,xslen] at sz
          have kk : k=h := by omega
          exact eq (by rw [hk,kk])
        have no : u*j≠u*xs.sum := fun ee=>sm (Nat.eq_of_mul_eq_mul_left hu ee.symm)
        simp [f,bi,monomial,va,no]
      · have no : u*geometricDigits q j≠u*digitValue q xs := fun ee=>va (Nat.eq_of_mul_eq_mul_left hu ee.symm)
        simp [f,bi,monomial,no];rfl
  rw [fold_congr m (j+h) hit,←plen,fold_match, sums,mul_one]
  intro x mem
  cases List.mem_append.mp mem with
  | inl e=>have:=List.eq_of_mem_replicate e;omega
  | inr e=>have:=List.eq_of_mem_replicate e;omega


/-- Applying Frobenius to each ordinary factor (1−θz^{q^s})^L
gives the factor with spacing u=p^a when L=u·m. -/
theorem factor_frobenius {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (dom : ∀x y : K,x≠0→y≠0→x*y≠0) (q a m s d : Nat) :
    product (K:=K) q 1 (p^a*m) s d=product q (p^a) m s d := by
  have F : CarlitzSubspace.Frobenius (Bi K) p := ⟨hp,FieldFrobenius.pow_add_prime hp
    (FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic ch))
    (FieldFrobenius.series_domain (FieldFrobenius.series_domain dom))⟩
  induction d generalizing s with
  | zero=>rfl
  | succ d ih=>
    simp only [product,ih]
    congr 1
    rw [←CarlitzSubspace.pow_iters]
    congr 1
    have sb:=CarlitzInterpolation.iter_sub F a (1:Bi K) (bi (1*q^s) 1)
    simp only [CarlitzSubspace.iterate_power,CarlitzSubspace.pow_one_base,bi_pow,Nat.one_mul] at sb
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm] using sb

/-- A coefficient-free interval in the ordinary reversal product forces
the deficit L to be a q-power. The witness is an actual surviving
coefficient of a polynomial in theta. -/
theorem power_of_gap {p f N L m0 : Nat} (hp : 1<p) (hq : 2<p^(f+1)) (ch : HasCharacteristic p K)
    (dom : ∀x y : K,x≠0→y≠0→x*y≠0) (one : (1:K)≠0) (lp : 0<L)
    (small : L<(p^(f+1))^(N+1)) (bal : (p^(f+1)-1)*m0+L=(p^(f+1))^(N+1))
    (gap : ∀n,m0<n→n<(p^(f+1))^(N+1)-(p^(f+1))^N→
      (product (K:=K) (p^(f+1)) 1 L 0 (N+1)).coeff n=0) :
    ∃b,L=(p^(f+1))^b := by
  classical
  apply Classical.byContradiction
  intro bad
  let q:=p^(f+1)
  obtain ⟨a,t,nt,eq⟩:=Leading.prime_part hp lp
  have up : 0<p^a := Nat.pow_pos (by omega)
  have tp : 0<t := by by_cases z:t=0 <;> first | (subst t;simp_all) | omega
  obtain ⟨j,past,_,lo,hi⟩:=reversal_witness_exists p f N a L m0 hp hq (eq ▸ Nat.le_mul_of_pos_right _ tp)
    small bal (fun b h=>bad ⟨b,h⟩)
  have jj : j<N+1 := (Nat.pow_lt_pow_iff_right (by dsimp [q];omega : 1<q)).mp
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ up) past)
  have zero:=gap _ lo hi
  rw [eq,factor_frobenius hp ch dom,show N+1=(j+1)+((N+1)-(j+1)) by omega] at zero
  have test:=congrArg (fun S : Series K=>S.coeff (p^a*(j+1))) zero
  change ((product (K:=K) q (p^a) t 0 _).coeff (p^a*geometricDigits q (j+1))).coeff (p^a*(j+1))=0 at test
  rw [witness_coefficient (by dsimp [q];omega) up] at test
  have src:=Jets.scalar_nz hp ch nt
  have ng : -(natScalar (K:=K) t)≠0 := by
    intro z;have zz:=congrArg Neg.neg z;rw [negneg,neg_zero] at zz;exact src zz
  have live (i : Nat) : powK (-natScalar (K:=K) t) i≠0 := by
    induction i with
    | zero=>exact one
    | succ i ih=>exact dom _ _ ng ih
  exact live _ test

theorem value_dominates (q : Nat) (pos : 0<q) (cs : List Nat) : cs.sum≤digitValue q cs := by
  induction cs with
  | nil=>exact Nat.le_refl _
  | cons a cs ih=>exact Nat.add_le_add_left (Nat.le_trans ih (Nat.le_mul_of_pos_left _ pos)) _

/-- Every coefficient a_n of the reversal product has theta-degree ≤n. -/
theorem coefficient_bound (q L d n : Nat) (hq : 0<q) : Bounded ((product (K:=K) q 1 L 0 d).coeff n) n := by
  intro j lt
  rw [expand]
  let f (S : Bi K) := (S.coeff n).coeff j
  change f (fold L d _)=0
  rw [fold_map f (by intros;rfl)]
  apply Eq.trans _ (fold_zero (R:=K) L d)
  apply fold_congr
  intro cs _
  have b:=value_dominates q hq cs
  by_cases e : n=digitValue q cs
  · simp [f,bi,monomial,e,show j≠cs.sum by omega]
  · simp [f,bi,monomial,e];rfl

/-- The divisibility by a shifted node in the reversed polynomial gives
a recurrence for its coefficients. That recurrence and the proven degree
bound force the entire interval to vanish. -/
theorem gap_of_recurrence {q Q D L d m0 : Nat} (hq : 0<q)
    (rec : ∀n,m0<n→n<Q-D→(product (K:=K) q 1 L 0 d).coeff (n+D)=
      X Q*(product q 1 L 0 d).coeff n) :
    ∀n,m0<n→n<Q-D→(product (K:=K) q 1 L 0 d).coeff n=0 := by
  intro n lo hi
  apply Series.ext;funext i
  have z:=coefficient_bound (K:=K) q L d (n+D) hq (Q+i) (by omega)
  rw [rec n lo hi,Xcoeff,if_pos (by omega : Q≤Q+i),show Q+i-Q=i by omega] at z
  exact z

theorem power_of_recurrence {p f N L m0 : Nat} (hp : 1<p) (hq : 2<p^(f+1)) (ch : HasCharacteristic p K)
    (dom : ∀x y : K,x≠0→y≠0→x*y≠0) (one : (1:K)≠0) (lp : 0<L)
    (small : L<(p^(f+1))^(N+1)) (bal : (p^(f+1)-1)*m0+L=(p^(f+1))^(N+1))
    (rec : let q:=p^(f+1);let Q:=q^(N+1);let D:=q^N
           ∀n,m0<n→n<Q-D→(product (K:=K) q 1 L 0 (N+1)).coeff (n+D)=
             X Q*(product q 1 L 0 (N+1)).coeff n) :
    ∃b,L=(p^(f+1))^b :=
  power_of_gap hp hq ch dom one lp small bal (gap_of_recurrence (Nat.pow_pos (by omega : 0<p)) rec)


def spread (q : Nat) (F : Series R) : Series R :=
  ⟨fun n=>if n%q=0 then F.coeff (n/q) else 0⟩

theorem spread_sub (q : Nat) (F G : Series R) :
    spread q (F-G)=spread q F-spread q G := by
  apply Series.ext;funext n
  change (if n%q=0 then F.coeff (n/q)-G.coeff (n/q) else 0)=
    (if n%q=0 then F.coeff (n/q) else 0)-(if n%q=0 then G.coeff (n/q) else 0)
  by_cases e:n%q=0 <;> simp only [e,if_true,if_false,sub_eq_add_neg,neg_zero,add_zero]

private theorem spread_bi {q : Nat} (hq : 0<q) (a b : Nat) :
    spread q (bi (K:=K) a b)=bi (q*a) b := by
  apply Series.ext;funext n
  by_cases eq:n=q*a
  · subst n;simp [spread,bi,monomial,Nat.mul_div_cancel_left _ hq]
  · change (if n%q=0 then (if n/q=a then monomial b 1 else 0) else 0)=
      if n=q*a then monomial b 1 else 0
    rw [if_neg eq];by_cases z:n%q=0
    · rw [if_pos z,if_neg (by intro x;have:=Nat.mod_add_div n q;rw [z,x,Nat.zero_add] at this;exact eq this.symm)]
    · rw [if_neg z]

private theorem spread_product {q : Nat} (hq : 0<q) (u m s d : Nat) :
    spread q (product (K:=K) q u m s d)=product q u m (s+1) d := by
  rw [expand,expand,fold_map (spread q) (spread_sub q)]
  apply fold_congr;intro cs _
  rw [spread_bi hq,Nat.pow_succ]
  congr 1;ac_rfl

private theorem product_step (q u m s d : Nat) :
    product (K:=K) q u m s (d+1)=product q u m s d*powK (1-bi (u*q^(s+d)) u) m := by
  induction d generalizing s with
  | zero=>change _*1=1*_;rw [mul_one,one_mul,Nat.add_zero]
  | succ d ih=>
    change _*product q u m (s+1) (d+1)=(_*product q u m (s+1) d)*_
    rw [ih,show s+1+d=s+(d+1) by omega,mul_assoc]

private theorem bin_low (a b m i : Nat) (hi : i<a) :
    (powK (1-bi (K:=K) a b) m).coeff i=(1:Bi K).coeff i := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [powK,sub_mul,one_mul]
    change (powK (1-bi (K:=K) a b) m).coeff i-(monomial a (monomial b (1:K))*powK (1-bi a b) m).coeff i=_
    rw [monomial_mul_coeff,if_neg (by omega : ¬a≤i),sub_eq_add_neg,neg_zero,add_zero,ih]

private theorem product_stable {q : Nat} (u : Nat) (hu : 0<u) (L d i : Nat) (hi : i<q^d) :
    (product (K:=K) q u L 0 (d+1)).coeff i=(product q u L 0 d).coeff i := by
  rw [product_step]
  have eq:=Jets.coefficient_mul_agree (product (K:=K) q u L 0 d) _ 1 i
    (fun j h=>bin_low (u*q^(0+d)) u L j (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h hi)
      (by simpa using Nat.le_mul_of_pos_left (q^d) hu)))
  simpa only [mul_one] using eq

theorem product_constant {q : Nat} (qp : 0<q) (L d : Nat) : (product (K:=K) q 1 L 0 d).coeff 0=1 := by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [product_stable 1 (by decide) L d _ (Nat.pow_pos qp),ih]

theorem fixed_product {q : Nat} (hq : 1<q) (L d i : Nat) (hi : i<q^(d+1)) :
    (product (K:=K) q 1 L 0 (d+1)).coeff i=
      (powK (1-bi (K:=K) 1 1) L*spread q (product q 1 L 0 (d+1))).coeff i := by
  let F:=powK (1-bi (K:=K) 1 1) L
  have bre := Jets.coefficient_mul_agree F (spread q (product (K:=K) q 1 L 0 d))
    (spread q (product q 1 L 0 (d+1))) i (by
      intro j hj
      change (if j%q=0 then _ else 0)=(if j%q=0 then _ else 0)
      by_cases z:j%q=0
      · simp only [z,if_true]
        exact (product_stable 1 (by decide) L d (j/q) ((Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr
          (by rw [←Nat.pow_succ];exact Nat.lt_of_le_of_lt hj hi))).symm
      · simp only [z,if_false])
  rw [spread_product (by omega : 0<q)] at bre
  exact bre

/-- A unit-normalized solution to the forward reversed equation agrees,
through the full node precision, with the actual finite product. -/
theorem reversed_agreement {q : Nat} (hq : 1<q) (L d : Nat) (U : Bi K) (unit : U.coeff 0=1)
    (direct : ∀n,n<q^(d+1)→U.coeff n=(powK (1-bi 1 1) L*spread q U).coeff n) :
    ∀n,n<q^(d+1)→U.coeff n=(product (K:=K) q 1 L 0 (d+1)).coeff n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro small
    by_cases zz:n=0
    · subst n;rw [unit,product_constant (by omega)]
    rw [direct n small,fixed_product hq L d n small]
    apply Jets.coefficient_mul_agree;intro j bound
    change (if j%q=0 then _ else 0)=(if j%q=0 then _ else 0)
    by_cases z:j%q=0
    · simp only [z,if_true]
      have lt : j/q<n := by
        by_cases jz:j=0
        · subst j;simp;omega
        · exact Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) hq) bound
      exact ih _ lt (by omega)
    · simp only [z,if_false]

private theorem mono_frobenius {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K)
    (dom : ∀x y : K,x≠0→y≠0→x*y≠0) (i z t : Nat) :
    powK (1-bi (K:=K) z t) (p^i)=1-bi (z*p^i) (t*p^i) := by
  let F : CarlitzSubspace.Frobenius (Bi K) p:=⟨hp,FieldFrobenius.pow_add_prime hp
    (FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic ch))
    (FieldFrobenius.series_domain (FieldFrobenius.series_domain dom))⟩
  simpa only [CarlitzSubspace.iterate_power,CarlitzSubspace.pow_one_base,bi_pow] using
    CarlitzInterpolation.iter_sub F i (1:Bi K) (bi z t)

/-- Low coefficients of the reversed quotient, bounded by degree m0+D,
give the required interval recurrence. Both theta and the reversal variable
are kept explicit; the last equality is an identity of theta polynomials. -/
theorem power_of_reversed_quotient {p f N L m0 : Nat} (hp : 1<p) (hq : 2<p^(f+1)) (ch : HasCharacteristic p K)
    (dom : ∀x y : K,x≠0→y≠0→x*y≠0) (one : (1:K)≠0) (lp : 0<L)
    (small : L<(p^(f+1))^(N+1)) (bal : (p^(f+1)-1)*m0+L=(p^(f+1))^(N+1))
    (U V : Bi K) (unit : U.coeff 0=1)
    (direct : ∀n,n<(p^(f+1))^(N+1)→U.coeff n=(powK (1-bi 1 1) L*spread (p^(f+1)) U).coeff n)
    (factor : U=powK (1-bi 1 (p^(f+1))) ((p^(f+1)-1)*(p^(f+1))^N)*V)
    (degree : Bounded V (m0+(p^(f+1))^N)) : ∃b,L=(p^(f+1))^b := by
  let q:=p^(f+1)
  let Q:=q^(N+1)
  let D:=q^N
  let B:=1-bi (K:=K) 1 q
  have ex : q*D=Q := (Nat.pow_succ' ..).symm
  have total : D+(q-1)*D=Q := by rw [Nat.add_comm,←Nat.succ_mul,show (q-1).succ=q by dsimp [q];omega];exact ex
  have powD : powK B D=1-bi D Q := by
    have hh:=mono_frobenius hp ch dom ((f+1)*N) 1 q
    rwa [Nat.pow_mul,Nat.one_mul,ex] at hh
  have powQ : powK B Q=1-bi Q (q*Q) := by
    have hh:=mono_frobenius hp ch dom ((f+1)*(N+1)) 1 q
    simpa only [Nat.pow_mul,Nat.one_mul] using hh
  have eq : (1-bi D Q)*U=(1-bi Q (q*Q))*V := by rw [←powD,←powQ,factor,←mul_assoc,←pow_add,total]
  have agree:=reversed_agreement (by dsimp [q];omega : 1<q) L N U unit direct
  apply power_of_recurrence hp hq ch dom one lp small bal
  intro q' Q' D' n lo hi
  change n<Q-D at hi
  change (product (K:=K) q 1 L 0 (N+1)).coeff (n+D)=X Q*(product q 1 L 0 (N+1)).coeff n
  rw [←agree (n+D) (by omega),←agree n (by omega)]
  have atn:=congrArg (fun S : Bi K=>S.coeff (n+D)) eq
  rw [sub_mul,one_mul,sub_mul,one_mul] at atn
  change U.coeff (n+D)-(monomial D (X Q)*U).coeff (n+D)=V.coeff (n+D)-(monomial Q (X (q*Q))*V).coeff (n+D) at atn
  rw [monomial_mul_coeff,if_pos (by omega : D≤n+D),Nat.add_sub_cancel,monomial_mul_coeff,if_neg (by omega : ¬Q≤n+D),
    degree _ (by change m0+D<n+D;omega),show (0:Series K)-0=0 by rw [sub_eq_add_neg,neg_zero,add_zero]] at atn
  exact (sub_plus _ _).symm.trans (by rw [atn,zero_add])

end MZV.ThakurVisibility.Reversed
