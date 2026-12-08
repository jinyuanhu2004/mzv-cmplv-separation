import ThakurTwoNodePeriods
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues CarlitzPellarin
open OrdinaryGauge WordCuts
open MZV.Carlitz.Analytic (Bounded bounded_mul bounded_pow bounded_X)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type v} [CutoffRing S]
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

theorem shifted_product (q : Nat) (y t : S) (n : Nat) :
    (t-y)*product q (powK y q) t n=product q y t (n+1) := by
  induction n with
  | zero=>rw [product,product];rfl
  | succ n ih=>
    change (t-y)*((t-iterate q (powK y q) n)*product q (powK y q) t n)=(t-iterate q y (n+1))*product q y t (n+1)
    rw [←mul_assoc,mul_comm (t-y),mul_assoc,ih]
    congr 2
    rw [iterate_power,iterate_power,pow_iters,Nat.pow_succ']

def nodeProduct (q n L : Nat) (t : S) : Poly S :=
  powK (product q Polynomial.Z (Polynomial.consts.cast t) n) L

def nodeCandidate (q Q n L : Nat) (t : S) : Poly S :=
  powK (lin (powK t q)) Q*nodeProduct q n L t

theorem nodeProduct_eval (q n L : Nat) (t y : S) :
    (Polynomial.evaluate y).cast (nodeProduct q n L t)=powK (product q y t n) L := by
  rw [nodeProduct,(Polynomial.evaluate y).pow,map_product,Polynomial.eval_Z,Polynomial.eval_const]

private theorem sum_succ {q : Nat} (hq : 1<q) (n : Nat) :
    geometricDigits q (n+1)=q^n+geometricDigits q n := by
  have g:=geometricDigits_mul q n hq
  have e:q=(q-1)+1:=by omega
  rw [geometricDigits]
  have qq : q*geometricDigits q n=(q-1)*geometricDigits q n+geometricDigits q n := by
    conv => lhs;lhs;rw [e]
    rw [Nat.add_mul,Nat.one_mul]
  omega

theorem nodeProduct_bound {q : Nat} (hq : 1<q) (n L : Nat) (t : S) :
    Bounded (nodeProduct q n L t).val (L*geometricDigits q n) := by
  have bp (n : Nat) : Bounded (product q (CarlitzSubspace.X 1) (Lift t) n) (geometricDigits q n) := by
    induction n with
    | zero=>exact bounded_X 0
    | succ n ih=>
      rw [product,iterate_power,Xpow,Nat.one_mul,sum_succ hq]
      apply bounded_mul _ ih
      intro i hi
      change (if i=0 then t else 0)-(if i=q^n then (1:S) else 0)=0
      rw [if_neg (by omega),if_neg (by omega),sub_eq_add_neg,add_neg]
  change Bounded ((@Polynomial.incl S _).cast (powK _ L)) _
  rw [Polynomial.incl.pow,map_product]
  change Bounded (powK (product q (CarlitzSubspace.X 1) (Lift t) n) L) _
  rw [←series_pow];exact bounded_pow (bp n) L

/-- The candidate obeys the mixed equation up to an explicit scalar
multiple of the product of the prescribed binomials. -/
theorem candidate_identity {q : Nat} (fr : Frobenius S q) (t y : S) (n α N w : Nat)
    (balance : q^n*q^α=q^N) (total : w+q^α=q*q^N) :
    let L:=q^α;let Q:=q^N
    powK (powK t q-powK y q) Q*powK (product q (powK y q) t n) L =
      powK (t-y) w*(powK (powK t q-y) Q*powK (product q y t n) L)+
      (powK t L-powK t (q*Q))*(powK (t-y) w*powK (product q y t n) L) := by
  let Q:=q^N
  let L:=q^α
  let B:=powK (product q y t n) L
  have fro (a b : S) (i : Nat) : powK (a-b) (q^i)=powK a (q^i)-powK b (q^i) := by
    simpa only [iterate_power] using iter_sub fr i a b
  have lhs : powK (powK t q-powK y q) Q=powK (t-y) w*powK (t-y) L := by
    rw [←pow_sub fr,pow_iters,←FieldMoments.pow_add,total]
  have shift : powK (t-y) L*powK (product q (powK y q) t n) L=(powK t L-powK y Q)*B := by
    rw [←pow_mul,shifted_product,product,iterate_power,pow_mul,fro,pow_iters,balance]
  have v : powK (powK t q-y) Q=powK t (q*Q)-powK y Q := by rw [fro,pow_iters]
  change powK (powK t q-powK y q) Q*_=powK (t-y) w*(powK (powK t q-y) Q*B)+_*(powK (t-y) w*B)
  rw [lhs,mul_assoc,shift,v]
  have eq : (powK t (q*Q)-powK y Q)+(powK t L-powK t (q*Q))=powK t L-powK y Q := by rw [add_comm,sub_chain]
  rw [←eq]
  change powK (t-y) w*((_+_)*B)=_+_
  rw [add_mul,mul_add];ac_rfl

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

theorem polynomial_candidate {q : Nat} (fr : Frobenius R q) (n α N w : Nat)
    (balance : q^n*q^α=q^N) (total : w+q^α=q*q^N) :
    let P:=nodeCandidate q (q^N) n (q^α) θ
    spreadPoly q P=powK (lin θ) w*P+
      Polynomial.consts.cast (powK θ (q^α)-powK θ (q*q^N))*(powK (lin θ) w*nodeProduct q n (q^α) θ) := by
  apply node_equal one hd fr.size;intro d
  let y:=iterate q θ d
  let ev:=Polynomial.evaluate y
  rw [spreadPoly_eval (by have :=fr.size;omega)]
  dsimp only [nodeCandidate]
  simp only [ScalarMap.add,ScalarMap.mul,ScalarMap.pow,lin_eval,nodeProduct_eval,Polynomial.eval_const]
  exact candidate_identity fr θ y n α N w balance total

theorem forward_rigidity {q m w m0 r : Nat} (hq : 1<q) (balance : q*m=m+w) (gap : m0<r)
    (g H : Poly R) (bg : Bounded g.val m) (bH : Bounded H.val m)
    (rg : HasRoot g (powK θ q) r) (rH : HasRoot H (powK θ q) r)
    (nH : H.val≠0)
    (highG : ∀n,w+m0<n→(spread q g.val).coeff n=(powK (nodeFactor 1 θ) w*g.val).coeff n)
    (highH : ∀n,w+m0<n→(spread q H.val).coeff n=(powK (nodeFactor 1 θ) w*H.val).coeff n) :
    ∃c:R,g=Polynomial.consts.cast c*H := by
  let t:=powK θ q
  have vp : (powK (lin t) r).val=powK (nodeFactor 1 t) r := by
    change Polynomial.incl.cast (powK _ r)=_;rw [Polynomial.incl.pow];exact congrArg (powK · r) (lin_series t)
  obtain ⟨G',pg⟩:=rg
  obtain ⟨H',pH⟩:=rH
  have gg:=congrArg Subtype.val pg
  have hh:=congrArg Subtype.val pH
  change g.val=(powK (lin t) r).val*G'.val at gg
  change H.val=(powK (lin t) r).val*H'.val at hh
  rw [vp] at gg hh
  have top:=ThakurVisibility.Reversed.large_root_full hq balance θ t H.val H'.val bH nH H'.property hh gap highH
  obtain ⟨i,ii⟩:=inverse_exists one hd (H.val.coeff m) top
  let c:=g.val.coeff m*i
  let Q:=g-Polynomial.consts.cast c*H
  let J:=G'-Polynomial.consts.cast c*H'
  have eq : Q.val=g.val-Lift c*H.val:=rfl
  have sub : Q.val=powK (nodeFactor 1 t) r*J.val := by
    rw [eq,gg,hh];change _=_*(G'.val-Lift c*H'.val);rw [mul_sub];ac_rfl
  have bound : Bounded Q.val m:=by
    intro n hi;rw [eq];change g.val.coeff n-(Lift c*H.val).coeff n=0
    rw [lift_coeff,bg n hi,bH n hi,mul_zero,sub_eq_add_neg,add_neg]
  have hf (n : Nat) (hn : w+m0<n) : (spread q Q.val).coeff n=(powK (nodeFactor 1 θ) w*Q.val).coeff n := by
    rw [eq,mul_sub]
    have subh : spread q (g.val-Lift c*H.val)=spread q g.val-spread q (Lift c*H.val) :=
      ThakurVisibility.Reversed.spread_sub q _ _
    rw [subh,spread_scale]
    change (spread q g.val).coeff n-(Lift c*spread q H.val).coeff n=_-_
    rw [lift_coeff,highG n hn,highH n hn,←lift_coeff];congr 2;ac_rfl
  have z : Q.val=0:=by
    by_cases z:Q.val=0
    · exact z
    · apply False.elim
      apply ThakurVisibility.Reversed.large_root_full hq balance θ t Q.val J.val bound z J.property sub gap hf
      rw [eq];change g.val.coeff m-(Lift c*H.val).coeff m=0
      have cap : c*H.val.coeff m=g.val.coeff m:=by dsimp only [c];rw [mul_assoc,mul_comm i,ii,mul_one]
      rw [lift_coeff,cap,sub_eq_add_neg,add_neg]
  refine ⟨c,?_⟩
  have zQ:Q=0:=Subtype.ext z
  rw [←sub_plus g (Polynomial.consts.cast c*H),show g-Polynomial.consts.cast c*H=0 from zQ,zero_add]

private theorem const_mul_bound {S : Type u} [CutoffRing S] (c : S) {P : Poly S} {d : Nat}
    (b : Bounded P.val d) : Bounded (Polynomial.consts.cast c*P).val d := by
  intro i hi;change (Lift c*P.val).coeff i=0;rw [lift_coeff,b i hi,mul_zero]

private theorem power_val {S : Type u} [CutoffRing S] (t : S) (s : Nat) :
    (powK (lin t) s).val=powK (nodeFactor 1 t) s := by
  change Polynomial.incl.cast (powK _ s)=_;rw [Polynomial.incl.pow];exact congrArg (powK · s) (lin_series t)

private theorem gauge_high {q w m0 : Nat} {g F : Poly R}
    (eq : spreadPoly q g=powK (lin θ) w*g+F) (bd : Bounded F.val (w+m0)) (i : Nat) (hi : w+m0<i) :
    (spread q g.val).coeff i=(powK (nodeFactor 1 θ) w*g.val).coeff i := by
  have h:=congrArg (fun P : Poly R=>P.val.coeff i) eq
  change (spread q g.val).coeff i=((powK (lin θ) w).val*g.val).coeff i+F.val.coeff i at h
  rwa [power_val,bd i hi,add_zero] at h

/-- The forcing polynomial has the stated binomial factorization, up to a
constant, once the positive gap has been proved to be a q-power. -/
theorem forcing_factorization {q : Nat} (fr : Frobenius R q) (n α N w m m0 r : Nat)
    (balance : q^n*q^α=q^N) (total : w+q^α=q*q^N) (cut : q*m=m+w)
    (mdef : m0+q^N=m) (m0def : q^α*geometricDigits q n=m0) (gap : m0<r) (rle : r≤q^N)
    (g F : Poly R) (bg : Bounded g.val m) (bF : Bounded F.val (w+m0))
    (root : HasRoot g (powK θ q) r) (eq : spreadPoly q g=powK (lin θ) w*g+F) :
    ∃v:R,F=Polynomial.consts.cast v*(powK (lin θ) w*nodeProduct q n (q^α) θ) := by
  let L:=q^α
  let Q:=q^N
  let t:=powK θ q
  let B:=nodeProduct q n L θ
  let H:=nodeCandidate q Q n L θ
  let G:=powK (lin θ) w*B
  let z:=powK θ L-powK θ (q*Q)
  have rH : HasRoot H t r:=root_lower (n:=Q) ⟨B,rfl⟩ rle
  have bB : Bounded B.val m0:=m0def ▸ nodeProduct_bound fr.size n L θ
  have bH : Bounded H.val m:=by
    change Bounded ((powK (lin t) Q).val*B.val) m
    rw [power_val,←mdef];exact (powered_rev t _ bB Q).1
  have bG : Bounded G.val (w+m0):=by
    change Bounded ((powK (lin θ) w).val*B.val) (w+m0)
    rw [power_val,Nat.add_comm];exact (powered_rev θ _ bB w).1
  have iden : spreadPoly q H=powK (lin θ) w*H+Polynomial.consts.cast z*G :=
    polynomial_candidate one hd fr n α N w balance total
  have nH : H.val≠0 := by
    intro v
    have zH : H=0:=Subtype.ext v
    let ev:=Polynomial.evaluate (0:R)
    have vanish:ev.cast H=0:=by rw [zH,ev.zero]
    have nn : ∀ (a:R),a≠0→∀ k,powK a k≠0:=by
      intro a na k;induction k with
      | zero=>exact fracOrder_nonzero one hd (fracOrder_one one hd)
      | succ k ih=>exact ambient_domain one hd _ _ na ih
    have nt:=fracOrder_nonzero one hd (theta_order one hd)
    have zp (k : Nat) : product q (0:R) θ k≠0 := by
      induction k with
      | zero=>exact fracOrder_nonzero one hd (fracOrder_one one hd)
      | succ k ih=>
        rw [product,iterate_power,pow_zero_base (Nat.pow_pos (Nat.lt_trans (by decide) fr.size)),sub_eq_add_neg,neg_zero,add_zero]
        exact ambient_domain one hd _ _ nt ih
    change ev.cast (powK (lin t) Q*B)=0 at vanish
    rw [ev.mul,ev.pow,lin_eval,sub_eq_add_neg,neg_zero,add_zero,nodeProduct_eval] at vanish
    exact ambient_domain one hd _ _ (nn t (nn θ nt q) Q) (nn _ (zp n) L) vanish
  obtain ⟨c,cH⟩:=forward_rigidity one hd fr.size cut gap g H bg bH root rH nH
    (gauge_high one hd eq bF) (gauge_high one hd iden (const_mul_bound z bG))
  have scal : spreadPoly q (Polynomial.consts.cast c*H)=Polynomial.consts.cast c*spreadPoly q H :=
    Subtype.ext (spread_scale c q H.val)
  rw [cH,scal,iden,mul_add] at eq
  have common : Polynomial.consts.cast c*(powK (lin θ) w*H)=powK (lin θ) w*(Polynomial.consts.cast c*H) := by ac_rfl
  rw [common] at eq
  refine ⟨c*z,?_⟩
  have cp : Polynomial.consts.cast c*(Polynomial.consts.cast z*G)=F:=by
    rw [add_comm _ F,add_comm _ (Polynomial.consts.cast c*_)] at eq
    exact add_cancel eq
  rw [←cp,←mul_assoc,←Polynomial.consts.mul]

end MZV.ThakurGauss
