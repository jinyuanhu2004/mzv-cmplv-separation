import ThakurHeadCongruence
import ThakurCriticalTransport
import CarlitzAnalyticJets
import Reversal

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type u} [CutoffRing S]

private theorem sum_first (f : Nat→S) (r : Nat) (hz : ∀i,0<i → f i=0) :
    degreeSum f (r+1)=f 0 := by
  induction r with
  | zero=>exact zero_add _
  | succ r ih=>rw [degreeSum,ih,hz (r+1) (by omega),add_zero]

theorem residueHead_at_zero {q : Nat} (hq : 1<q) (k : Nat) : residueHeadAt (0:S) q k=1 := by
  induction k with
  | zero=>rw [residueHeadAt,if_pos rfl]
  | succ k ih=>
    rw [residueHeadAt,if_neg (Nat.succ_ne_zero k),sum_first]
    · rw [dif_pos (by simp),residueGAt,Nat.pow_zero,Nat.add_sub_cancel,ih,one_mul]
    · intro i hi
      split
      · cases i with
        | zero=>omega
        | succ i=>rw [residueGAt,pow_zero_base (Nat.pow_pos (by omega)),zero_mul]
      · rfl

theorem residueHeadPoly_one {q : Nat} (hq : 1<q) (k : Nat) :
    (Polynomial.evaluate (1:S)).cast (residueHeadPoly q k)=1 := by
  rw [residueHeadPoly,map_residueHeadAt,lin_eval,sub_eq_add_neg,add_neg,residueHead_at_zero hq]

private theorem coprime_cancel (D : DomainLaw S) {V f g : S} (nv : V≠0) (eq : V*f=V*g) : f=g := by
  by_cases e : f-g=0
  · rw [←sub_plus f g,e,zero_add]
  · exact False.elim (D _ _ nv e (by rw [mul_sub,eq,sub_eq_add_neg,add_neg]))

private theorem root_evaluate {P : Poly S} {t : S} {n : Nat} (r : HasRoot P t n) (pn : 0<n) :
    (Polynomial.evaluate t).cast P=0 := by
  obtain ⟨Q,e⟩:=r
  rw [e,(Polynomial.evaluate t).mul,(Polynomial.evaluate t).pow,lin_eval,sub_eq_add_neg,add_neg,pow_zero_base pn,zero_mul]

private theorem poly_pow_nz (one : (1:S)≠0) (D : DomainLaw S) (n : Nat) :
    powK (lin (1:S)) n≠0 := by
  induction n with
  | zero=>intro eq;exact one (congrArg (fun F : Poly S=>F.val.coeff 0) eq)
  | succ n ih=>exact poly_domain D _ _ (root_nonzero one _) ih

theorem remove_common_root (one : (1:S)≠0) (D : DomainLaw S) {P : Poly S} (v t : Nat)
    (h : HasRoot (powK (lin (1:S)) v*P) 1 (v+t)) : HasRoot P 1 t := by
  obtain ⟨Q,eq⟩:=h
  rw [FieldMoments.pow_add,mul_assoc] at eq
  exact ⟨Q,coprime_cancel (poly_domain D) (poly_pow_nz one D _) eq⟩

theorem root_le_of_unit_factor (one : (1:S)≠0) (D : DomainLaw S) (P U : Poly S) (t a : Nat)
    (h : HasRoot P 1 t) (eq : P=powK (lin (1:S)) a*U)
    (u : (Polynomial.evaluate (1:S)).cast U≠0) : t≤a := by
  by_cases le : t≤a
  · exact le
  · rw [eq] at h
    have m:=remove_common_root one D a (t-a) ((show a+(t-a)=t by omega) ▸ h)
    exact False.elim (u (root_evaluate m (by omega)))

/-- The geometric-series factor of 1−Z^(Bn), with its exact value at one. -/
def geometricPoly (X : Poly S) (n : Nat) := degreeSum (powK X) n

theorem geometricPoly_one (X : Poly S) (ev : (Polynomial.evaluate (1:S)).cast X=1) (n : Nat) :
    (Polynomial.evaluate (1:S)).cast (geometricPoly X n)=PacketCoefficients.natScalar n := by
  induction n with
  | zero=>exact (Polynomial.evaluate (1:S)).zero
  | succ n ih=>
    change (Polynomial.evaluate (1:S)).cast (geometricPoly X n+powK X n)=_
    rw [(Polynomial.evaluate _).add,(Polynomial.evaluate _).pow,ev,pow_one_base,ih];rfl

theorem power_binomial_factor {p : Nat} (F : Frobenius (Poly S) p) {B : Nat} (power : ∃ e,B=p^e) (n : Nat) :
    (1:Poly S)-powK Polynomial.Z (B*n)=powK (lin (1:S)) B*geometricPoly (powK Polynomial.Z B) n := by
  have fr : powK (lin (1:S)) B=1-powK Polynomial.Z B := by
    obtain ⟨e,rfl⟩:=power
    change powK (1-Polynomial.Z:Poly S) (p^e)=_
    rw [←iterate_power,iter_sub F,iterate_one,iterate_power]
  have identity (u : Poly S) (m : Nat) : (1-u)*geometricPoly u m=1-powK u m := by
    induction m with
    | zero=>change (1-u)*0=1-1;rw [mul_zero,sub_eq_add_neg,add_neg]
    | succ m ih=>
      change (1-u)*(geometricPoly u m+powK u m)=_
      rw [mul_add,ih,sub_mul,one_mul,sub_chain];rfl
  rw [fr,←pow_iters];exact (identity (powK (Polynomial.Z : Poly S) B) n).symm

theorem binomial_le (one : (1:S)≠0) (D : DomainLaw S) {p B n t : Nat} (F : Frobenius (Poly S) p)
    (power : ∃ j,B=p^j) (nt : PacketCoefficients.natScalar (K:=S) n≠0)
    (U : Poly S) (eu : (Polynomial.evaluate (1:S)).cast U≠0)
    (root : HasRoot (U*(1-powK Polynomial.Z (B*n))) 1 t) : t≤B := by
  let G:=geometricPoly (powK Polynomial.Z B:Poly S) n
  have eval : (Polynomial.evaluate (1:S)).cast G≠0 := by
    rw [show (Polynomial.evaluate (1:S)).cast G=PacketCoefficients.natScalar n from
      geometricPoly_one _ (by rw [(Polynomial.evaluate _).pow,Polynomial.eval_Z,pow_one_base]) n];exact nt
  apply root_le_of_unit_factor one D _ (U*G) t B root
  · rw [power_binomial_factor F power n]
    change U*(powK (lin (1:S)) B*G)=powK (lin (1:S)) B*(U*G)
    rw [←mul_assoc,mul_comm U _,mul_assoc]
  · rw [(Polynomial.evaluate _).mul];exact D _ _ eu eval

private theorem sub_zero_iff (a b : S) : a-b=0 ↔ a=b := by
  constructor
  · intro e;rw [←sub_plus a b,e,zero_add]
  · intro e;rw [e,sub_eq_add_neg,add_neg]

private theorem root_negate {P : Poly S} {t : S} {n : Nat} (h : HasRoot P t n) : HasRoot (-P) t n := by
  obtain ⟨Q,e⟩:=h;exact ⟨-Q,by rw [e,mul_neg]⟩

private theorem reverse_sub (a b : S) : -(a-b)=b-a := by
  symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]

private theorem root_swap {P Q : Poly S} {m : Nat} (h : HasRoot (P-Q) 1 m) : HasRoot (Q-P) 1 m := by
  rw [←reverse_sub];exact root_negate h

/-- Multiplying both heads by monomials leaves only their difference of
exponents. A positive common jet first identifies their scalars at one. -/
theorem unequal_head_cap (one : (1:S)≠0) (D : DomainLaw S)
    {p B n t v j r s : Nat} (F : Frobenius (Poly S) p) (power : ∃j,B=p^j)
    (nt : PacketCoefficients.natScalar (K:=S) n≠0) (P Q : Poly S)
    (pu : (Polynomial.evaluate (1:S)).cast P=1) (qu : (Polynomial.evaluate (1:S)).cast Q=1)
    (c e : S) (cn : c≠0) (shift : HasRoot (Q-powK Polynomial.Z j*P) 1 t)
    (gap : r+j=s+B*n ∨ s=r+j+B*n)
    (h : HasRoot (powK (lin (1:S)) v*
      (Polynomial.consts.cast c*powK Polynomial.Z r*Q-
       Polynomial.consts.cast e*powK Polynomial.Z s*P)) 1 (v+t)) : t≤B := by
  by_cases pos : 0<t
  · let X : Poly S:=Polynomial.Z
    let E:=Polynomial.evaluate (1:S)
    have ev (l : Nat) : E.cast (powK X l)=1 := by rw [E.pow,Polynomial.eval_Z,pow_one_base]
    have h₀:=remove_common_root one D v t h
    have he:=root_evaluate h₀ pos
    rw [map_sub,E.mul,E.mul,E.mul,E.mul,pu,qu,ev,ev,Polynomial.eval_const,
      Polynomial.eval_const,mul_one,mul_one,mul_one,mul_one] at he
    have eq : c=e := (sub_zero_iff _ _).1 he
    subst e
    let C : Poly S:=Polynomial.consts.cast c
    have normalize (m l : Nat) :
        C*powK X m*(powK X l*P)=C*powK X (m+l)*P := by rw [FieldMoments.pow_add];simp only [mul_assoc]
    have hi:=root_product (root_negate shift) (C*powK X r)
    rw [reverse_sub,mul_sub,normalize] at hi
    have sum:=root_add hi h₀
    change HasRoot ((C*powK X (r+j)*P-C*powK X r*Q)+(C*powK X r*Q-C*powK X s*P)) 1 t at sum
    rw [sub_chain] at sum
    have core (b : Nat) (h : HasRoot (C*powK X b*P-C*powK X (b+B*n)*P) 1 t) : t≤B := by
      let U:=C*powK X b*P
      apply binomial_le one D F power nt U
      · change E.cast (C*powK X b*P)≠0
        rw [E.mul,E.mul,pu,ev,Polynomial.eval_const,mul_one,mul_one];exact cn
      · have eq : U*powK X (B*n)=C*powK X (b+B*n)*P := by
          rw [FieldMoments.pow_add];change (C*powK X b*P)*_=_
          rw [mul_assoc,mul_comm P];simp only [mul_assoc]
        rwa [mul_sub,mul_one,eq]
    rcases gap with g|g
    · rw [g] at sum;exact core s (root_swap sum)
    · rw [g] at sum;exact core (r+j) sum
  · omega

private theorem deficit_gap {q B g h r s k : Nat} (hq : 1<q)
    (first : q*g+(q-1)*r=B*q^k) (second : q*h+(q-1)*s=B) :
    (∃ m,g=h+(q-1)*m ∧ r+q*m=s+B*geometricDigits q k) ∨
    (∃ m,h=g+(q-1)*m ∧ r=s+q*m+B*geometricDigits q k) := by
  let e:=q-1
  let d:=B*geometricDigits q k
  have eq : q*g+e*r=q*h+e*s+e*d := by
    change q*g+(q-1)*r=q*h+(q-1)*s+(q-1)*(B*geometricDigits q k)
    rw [first,second,←geometricDigits_mul q k hq,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm B (q-1),Nat.add_comm]
  have qe : q=e+1 := by dsimp [e];omega
  have mult : g+e*(g+r)=h+e*(h+s+d) := by
    rw [qe,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul] at eq
    simp only [Nat.mul_add];omega
  have mod:=congrArg (·%e) mult
  simp only [Nat.add_mul_mod_self_left] at mod
  have dg:=Nat.mod_add_div g e
  have dh:=Nat.mod_add_div h e
  have hdiv (u v : Nat) (le : v≤u) : e*u=e*v+e*(u-v) := by rw [←Nat.mul_add];congr 1;omega
  by_cases le : h/e≤g/e
  · let m:=g/e-h/e
    have rel : g=h+e*m := by have w:=hdiv (g/e) (h/e) le;dsimp [m];omega
    refine Or.inl ⟨m,rel,?_⟩
    rw [rel,Nat.mul_add,Nat.mul_left_comm q e] at eq
    have z : e*(r+q*m)=e*(s+d) := by simp only [Nat.mul_add];omega
    exact Nat.eq_of_mul_eq_mul_left (show 0<e by dsimp [e];omega) z
  · let m:=h/e-g/e
    have rel : h=g+e*m := by have w:=hdiv (h/e) (g/e) (by omega);dsimp [m];omega
    refine Or.inr ⟨m,rel,?_⟩
    rw [rel,Nat.mul_add,Nat.mul_left_comm q e] at eq
    have z : e*r=e*(s+q*m+d) := by simp only [Nat.mul_add];omega
    exact Nat.eq_of_mul_eq_mul_left (show 0<e by dsimp [e];omega) z

/-- Finite-field unequal-depth cap for canonical and singleton tails with
the indicated origin monomials. All arithmetic of the unequal depth and
the head class is inferred from the two monomial exponents. -/
theorem tail_cap_of_positive_heads {K : Type w} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
    (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h r s k v t : Nat} (pp : ∃j,B=p^j)
    (gp : 0<t+g) (hh : 0<t+h)
    (first : A.elems.length*g+(A.elems.length-1)*r=B*A.elems.length^(k+1))
    (second : A.elems.length*h+(A.elems.length-1)*s=B)
    (c d : Coefficient one hd) :
    let q:=A.elems.length; letI : CutoffRing (Coefficient one hd):=ambientRing one hd
    c≠0 → d≠0 →
    HasRoot (powK (lin (1:Coefficient one hd)) v*
      (Polynomial.consts.cast c*powK Polynomial.Z r*residueHeadPoly q (t+g-1)-
       Polynomial.consts.cast d*powK Polynomial.Z s*residueHeadPoly q (t+h-1))) 1 (v+t) → t≤B := by
  let q:=A.elems.length
  letI : CutoffRing (Coefficient one hd):=ambientRing one hd
  let R:=Coefficient one hd
  have ch:=scalar_characteristic one hd (characteristic_of_prime_power A one hd hp size)
  have D:=ambient_domain one hd
  have un:=fracOrder_nonzero one hd (fracOrder_one one hd)
  have fp : 0<f := by
    by_cases z : f=0
    · rw [z,Nat.pow_zero] at size;omega
    · omega
  have pq : p∣q := by exact ⟨p^(f-1),by rw [show q=p^f from size,←Nat.pow_succ',show (f-1).succ=f by omega]⟩
  have nt : PacketCoefficients.natScalar (K:=R) (geometricDigits q (k+1))≠0 := by
    apply Carlitz.Analytic.Jets.scalar_nz hp.1 ch
    intro dv
    change p∣1+q*geometricDigits q k at dv
    have ppd:=Nat.dvd_mul_right_of_dvd pq (geometricDigits q k)
    have bad:=Nat.dvd_sub dv ppd
    simp only [Nat.add_sub_cancel] at bad
    have p1:=Nat.le_of_dvd (by decide : 0<1) bad
    have:=hp.1;omega
  have F : Frobenius (Poly R) p := by
    refine ⟨hp.1,fun x y=>Subtype.ext ?_⟩
    change Polynomial.incl.cast (powK (x+y) p)=Polynomial.incl.cast (powK x p+powK y p)
    rw [Polynomial.incl.pow,Polynomial.incl.add,
      FieldFrobenius.pow_add_prime hp.1 (FieldFrobenius.series_characteristic ch) (FieldFrobenius.series_domain D),
      Polynomial.incl.add,Polynomial.incl.pow,Polynomial.incl.pow]
  dsimp only
  intro cn dn root
  rcases deficit_gap hq first second with ⟨m,rel,ex⟩|⟨m,rel,ex⟩
  · have shift:=field_residue_shift one hd A hp size hq (t+h-1) m
    have eq : (t+h-1)+(q-1)*m=t+g-1 := by change g=h+(q-1)*m at rel;omega
    dsimp only at shift
    dsimp [q] at eq
    rw [eq] at shift
    exact unequal_head_cap un D F pp nt _ _ (residueHeadPoly_one hq _) (residueHeadPoly_one hq _)
      _ _ cn (root_lower shift (by omega)) (Or.inl ex) root
  · have shift:=field_residue_shift one hd A hp size hq (t+g-1) m
    have eq : (t+g-1)+(q-1)*m=t+h-1 := by change h=g+(q-1)*m at rel;omega
    dsimp only at shift
    dsimp [q] at eq
    rw [eq] at shift
    obtain ⟨P,eq₀⟩:=root
    have rev : HasRoot (powK (lin (1:R)) v*
      (Polynomial.consts.cast d*powK Polynomial.Z s*residueHeadPoly q (t+h-1)-
       Polynomial.consts.cast c*powK Polynomial.Z r*residueHeadPoly q (t+g-1))) 1 (v+t) := by
      refine ⟨-P,?_⟩;rw [←reverse_sub,mul_neg,eq₀,mul_neg]
    exact unequal_head_cap un D F pp nt _ _ (residueHeadPoly_one hq _) (residueHeadPoly_one hq _)
      _ _ dn (root_lower shift (by omega)) (Or.inr ex) rev

theorem tail_cap {K : Type w} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
    (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h r s k v t : Nat} (pp : ∃j,B=p^j)
    (gp : 0<g) (hh : 0<h)
    (first : A.elems.length*g+(A.elems.length-1)*r=B*A.elems.length^(k+1))
    (second : A.elems.length*h+(A.elems.length-1)*s=B)
    (c d : Coefficient one hd) :
    let q:=A.elems.length; letI : CutoffRing (Coefficient one hd):=ambientRing one hd
    c≠0 → d≠0 →
    HasRoot (powK (lin (1:Coefficient one hd)) v*
      (Polynomial.consts.cast c*powK Polynomial.Z r*residueHeadPoly q (t+g-1)-
       Polynomial.consts.cast d*powK Polynomial.Z s*residueHeadPoly q (t+h-1))) 1 (v+t) → t≤B := by
  exact tail_cap_of_positive_heads one hd A hp size hq pp (by omega : 0<t+g) (by omega : 0<t+h) first second c d

end MZV.ThakurGauss


