import ThakurBinaryOrbitDescent

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge
open CarlitzInterpolationAmbient ValueAlgebra WordCuts BinaryShape BinaryPrime TerminalLucas
open Carlitz.Analytic (Bounded)
variable {T : Type v} [CutoffRing T]

private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

theorem binary_factor (ch : (1:T)+1=0) (a : T) (w : Nat) : nodeFactor w a=Lift a+X w:=by
  have cs:(1:Series T)+1=0:=by change constants.cast 1+constants.cast 1=(0:Series T);rw [←constants.add,ch,constants.zero]
  have h:=congrArg (fun z:Series T=>z*X w) cs
  rw [nodeFactor,sub_eq_add_neg,show -(X w:Series T)=X w from (neg_unique (by simpa only [add_mul,one_mul,zero_mul] using h : (X w:Series T)+X w=0)).symm]

theorem linear_band (ch : (1:T)+1=0) (a : T) (n : Nat) : linearFactors (Lift a) (X 1) n=orbitBand a 1 n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [linearFactors,orbitBand,ih,Xpow,Nat.one_mul,binary_factor ch,show 1+n=n+1 by omega]

theorem square_factor (ch : (1:T)+1=0) (a : T) (w : Nat) :
    nodeFactor w a*nodeFactor w a=Lift (powK a 2)+X (2*w) := by
  have cs:(1:Series T)+1=0:=by change constants.cast 1+constants.cast 1=(0:Series T);rw [←constants.add,ch,constants.zero]
  have sq (x : Series T) : x*x=powK x 2:=by change _=x*(x*1);rw [mul_one]
  rw [sq,binary_factor ch,(binary_frobenius cs).add,←constants.pow,Xpow,Nat.mul_comm]

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

theorem rel_bound (rel : R→T→Prop) (zero : rel 0 0) (fn : ∀{s v u},rel s v→rel s u→v=u)
    {F : Series R} {G : Series T} {w : Nat} (fg : EqCoeffs rel F G) (b : Bounded F w) : Bounded G w:=by
  intro i hi;have z:=fg i;rw [b i hi] at z;exact fn z zero

/-- The actual degree-prime equation after removing all n orbit factors.
The degree bound on S is N+1, and the normalized right side is the product
of the three specialized, regular cutoff polynomials. -/
theorem saturated_reduced (A : Alphabet K) (size : A.elems.length=2) {p b k e : Nat}
    (P : Place K (k+1)) (big : 2≤k+1) (o : Obstruction A [p] b (2^(k+1)+e))
    (odd : ¬2∣e) (cap : e+1<2^(k+1)-1) (ps : p<2^(k+1)-1) (bs : b<2^(k+1))
    (sat : p+b+(2^(k+1)+e)=2*2^(k+1)) :
    let V:=P.rel one hd big;let M:=mapNodes constants (nodes one hd (by decide : 1<2))
    let C:=2^(k+1);let a:=P.α
    ∃Gp Pp Pb A₀ S : Series P.R,
      EqCoeffs V (cutoffCoeff M (X 1) p) Gp ∧
      EqCoeffs V (interpolator M (X 1) (p-1)) Pp ∧
      EqCoeffs V (interpolator M (X 1) (b-1)) Pb ∧
      EqCoeffs V (cutoffCoeff M (X 1) (e+1)) A₀ ∧ Bounded S (C+1) ∧
      spread 2 S+(nodeFactor 1 a*nodeFactor C a)*S=Pb*(A₀*(Gp+Pp)) := by
  let n:=k+1;let C:=2^n;let a:=P.α;let V:=P.rel one hd big;let N:=nodes one hd (by decide : 1<2);let M:=mapNodes constants N
  obtain ⟨Gp,Pp,Pb,A₀,σ,H,h₁,h₂,h₃,h₄,σu,bh,eq⟩:=saturated_place one hd A size P big o odd cap ps bs sat
  have law:=P.laws one hd big
  have pc (r : Nat) : Bounded (cutoffCoeff M (X 1) r) (2*r):=by simpa using cutoff_bounded (by decide : 1<2) N r
  have pp (r : Nat) : Bounded (interpolator M (X 1) r) (2*r):=by simpa using interpolator_bounded (by decide : 1<2) N r
  have onepoly {X : Series R} {Y : Series P.R} {d : Nat} (h : EqCoeffs V X Y) (bound : Bounded X d) : isPoly Y:=
    ⟨d,rel_bound one hd V law.zero (P.functional one hd big) h bound⟩
  have pG:=onepoly h₁ (pc _);have pP:=onepoly h₂ (pp _);have bP:=onepoly h₃ (pp _);have eG:=onepoly h₄ (pc _)
  let F:=Pb*(A₀*(Gp+Pp))
  have fp:isPoly F:=isPoly_mul bP (isPoly_mul eG (isPoly_add pG pP))
  obtain ⟨z,sz⟩:=σu
  let J:=Lift z*H
  have jb:Bounded J (C+1+(2^n-1)):=by
    intro j hi;dsimp only [J];rw [lift_coeff]
    rw [bh j (by have pp:0<C:=Nat.pow_pos (by decide);change C+1+(C-1)<j at hi;change 2*C<j;omega),mul_zero]
  have je:spread 2 J+(nodeFactor C a*nodeFactor C a)*J=orbitBand a 1 n*F:=by
    dsimp only [J];rw [square_factor P.characteristic,spread_scale]
    change Lift z*spread 2 H+(Lift (powK a 2)+X (2*C))*(Lift z*H)=_
    rw [show (Lift (powK a 2)+X (2*C))*(Lift z*H)=Lift z*((Lift (powK a 2)+X (2*C))*H) by ac_rfl,←mul_add,eq]
    rw [linear_band P.characteristic];change Lift z*((Lift σ*orbitBand a 1 n)*F)=_
    calc _=(Lift z*Lift σ)*(orbitBand a 1 n*F):=by ac_rfl
         _=_:=by rw [←constants.mul,mul_comm z σ,sz,constants.one,one_mul]
  obtain ⟨S,bd,_,eg⟩:=orbit_descent a P.characteristic (P.alpha_unit big) n (C+1) J (nodeFactor C a) F (isPoly_node ..) fp jb je
  exact ⟨Gp,Pp,Pb,A₀,S,h₁,h₂,h₃,h₄,bd,eg⟩

end MZV.ThakurVisibility.BinaryPole
