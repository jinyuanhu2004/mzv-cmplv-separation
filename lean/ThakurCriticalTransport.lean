import ThakurCriticalRoot
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type u} [CutoffRing S]

theorem root_lower {P : Poly S} {t : S} {m n : Nat} (h : HasRoot P t n) (le : m≤n) : HasRoot P t m := by
  obtain ⟨Q,e⟩:=h
  refine ⟨powK (lin t) (n-m)*Q,?_⟩
  rwa [←mul_assoc,←FieldMoments.pow_add,Nat.add_sub_of_le le]

theorem root_product {P : Poly S} {t : S} {n : Nat} (h : HasRoot P t n) (T : Poly S) : HasRoot (T*P) t n := by
  obtain ⟨Q,e⟩:=h;refine ⟨T*Q,?_⟩
  rw [e,←mul_assoc,mul_comm T, mul_assoc]

theorem root_add {P Q : Poly S} {t : S} {n : Nat} (h : HasRoot P t n) (g : HasRoot Q t n) : HasRoot (P+Q) t n := by
  obtain ⟨T,e⟩:=h;obtain ⟨U,f⟩:=g;exact ⟨T+U,by rw [e,f,mul_add]⟩

noncomputable def spreadPoly (q : Nat) (P : Poly S) : Poly S :=
  ⟨spread q P.val,q*P.property.choose,spread_bound P.val P.property.choose_spec⟩

theorem spreadPoly_eval {q : Nat} (hq : 0<q) (a : S) (P : Poly S) :
    (Polynomial.evaluate a).cast (spreadPoly q P)=(Polynomial.evaluate (powK a q)).cast P := by
  obtain ⟨m,bd⟩:=P.property
  change Polynomial.chosenValue a _=Polynomial.chosenValue (powK a q) P
  rw [Polynomial.value_eq a _ (m:=q*m) (spread_bound P.val bd),Polynomial.value_eq _ P bd]
  change valueAt a (spread q P.val) (q*m)=_
  rw [value_spread,Nat.mul_div_cancel_left _ hq]
  apply same_sum;intro i _;rw [pow_iters]

theorem spread_root_power {q : Nat} (F : Frobenius (Series S) q) (t : S) (m : Nat) (P : Poly S) :
    spreadPoly q (powK (lin (powK t q)) m*P)=powK (lin t) (q*m)*spreadPoly q P := by
  have powmap (t : S) (n : Nat) : (powK (lin t) n).val=powK (nodeFactor 1 t) n := by
    change (@Polynomial.incl S _).cast (powK (lin t) n)=_
    rw [Polynomial.incl.pow];exact congrArg (powK · n) (lin_series t)
  apply Subtype.ext
  change spread q ((powK (lin (powK t q)) m).val*P.val)=(powK (lin t) (q*m)).val*spread q P.val
  rw [powmap,powmap]
  have qr:=node_power F t (show ∃j,q=q^j from ⟨1,(Nat.pow_one _).symm⟩)
  induction m with
  | zero=>simp only [Nat.mul_zero,powK,one_mul]
  | succ m ih=>
    rw [powK,mul_assoc,spread_node (Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_of_lt F.size)),
      Nat.mul_one,ih,Nat.mul_succ,FieldMoments.pow_add,qr]
    letI : Std.Associative (fun a b : Series S=>a*b) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun a b : Series S=>a*b) := ⟨mul_comm⟩
    ac_rfl

private theorem cancel {a b c : Poly S} (hd : DomainLaw S) (nz : a≠0) (eq : a*b=a*c) : b=c := by
  by_cases e : b-c=0
  · rw [←sub_plus b c,e,zero_add]
  · exact False.elim (poly_domain hd _ _ nz e (by rw [mul_sub,eq,sub_eq_add_neg,add_neg]))

private theorem pow_nz (one : (1:S)≠0) (hd : DomainLaw S) {t : S} (h : t≠0) (n : Nat) : powK t n≠0 := by
  induction n with
  | zero=>exact one
  | succ n ih=>exact hd _ _ h ih

private theorem poly_one (one : (1:S)≠0) : (1:Poly S)≠0 :=
  fun e=>one (congrArg (fun v : Poly S=>v.val.coeff 0) e)

/-- Under the q-power substitution, multiplicity transports exactly:
if the spread has a root of order m at t, the original polynomial has
a root of order s at t^q with q*s at least m. -/
theorem transport_root {q : Nat} (F : Frobenius (Series S) q) (one : (1:S)≠0) (hd : DomainLaw S)
    {t : S} {m : Nat} (P : Poly S) (h : HasRoot (spreadPoly q P) t m) :
    ∃s, m≤q*s ∧ HasRoot P (powK t q) s := by
  by_cases z : P=0
  · subst P;refine ⟨m,Nat.le_mul_of_pos_left _ (by have := F.size;omega),0,(mul_zero _).symm⟩
  obtain ⟨s,T,e,ev⟩:=exists_root_order (powK t q) P z
  refine ⟨s,?_,T,e⟩
  by_cases good : m≤q*s
  · exact good
  · obtain ⟨U,hU⟩:=h
    rw [e,spread_root_power F] at hU
    have div : spreadPoly q T=powK (lin t) (m-q*s)*U := by
      apply cancel hd (pow_nz (poly_one one) (poly_domain hd) (root_nonzero one t) (q*s))
      rwa [←mul_assoc,←FieldMoments.pow_add,Nat.add_sub_of_le (by omega)]
    have val:=congrArg (Polynomial.evaluate t).cast div
    rw [spreadPoly_eval (by have := F.size;omega), (Polynomial.evaluate t).mul,(Polynomial.evaluate t).pow,
      lin_eval,sub_eq_add_neg,add_neg,pow_zero_base (by omega),zero_mul] at val
    exact False.elim (ev val)

end MZV.ThakurGauss
