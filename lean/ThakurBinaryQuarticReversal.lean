import ThakurBinaryQuarticValues
namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues OrdinaryGauge BinaryPrime BinaryShape
open Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {T : Type u} [CutoffRing T]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

theorem reversed_factor_coeff (ch : (1:T)+1=0) (d : Nat) (a : T) (Q : Series T) (j : Nat) :
    (reverseFactor d a*Q).coeff j=Q.coeff j+(if d≤j then a*Q.coeff (j-d) else 0) := by
  rw [reverseFactor,sub_mul,one_mul]
  change (monomial d a*Q).coeff j-Q.coeff j=_
  rw [monomial_mul_coeff,sub_eq_add_neg,(neg_unique (twice ch (Q.coeff j))).symm,add_comm]

/-- High coefficients of the quartic equation, read from the top down. -/
theorem quartic_reversed (ch:(1:T)+1=0) {m:Nat} (mp:0<m) (a b c:T) (Q F:Series T)
    (bq:Bounded Q (m-1)) (bf:Bounded F m)
    (eq:(nodeFactor 1 a*nodeFactor 1 b)*spread 2 Q+(nodeFactor 1 c*nodeFactor m a)*Q=F) :
    let R:=reverseAt (m-1) Q
    ∀i,i<m→(reverseFactor 1 a*(reverseFactor 1 b*spread 2 R)).coeff i=(reverseFactor 1 c*R).coeff i := by
  let R:=reverseAt (m-1) Q
  let A:=nodeFactor 1 a*(nodeFactor 1 b*spread 2 Q);let B:=nodeFactor m a*(nodeFactor 1 c*Q)
  have ar:reverseAt (2*m) A=reverseFactor 1 a*(reverseFactor 1 b*spread 2 R):=by
    dsimp only [A];rw [show 2*m=2*(m-1)+1+1 by omega,reverse_node 1 a _ (bound_node 1 b _ (spread_bound _ bq)),
      reverse_node 1 b _ (spread_bound _ bq),reverse_spread (by decide : 0<2)]
  have br:reverseAt (2*m) B=reverseFactor m a*(reverseFactor 1 c*R):=by
    dsimp only [B];rw [show 2*m=m-1+1+m by omega,reverse_node m a _ (bound_node 1 c _ bq),reverse_node 1 c _ bq]
  have full:A+B=F:=by dsimp only [A,B];rw [←eq];congr 1 <;> ac_rfl
  dsimp only
  intro i hi
  have er:=congrArg (fun S:Series T=>S.coeff (2*m-i)) full
  change A.coeff _+B.coeff _=F.coeff _ at er
  have iz:i≤2*m:=by omega
  have rv (S:Series T): (reverseAt (2*m) S).coeff i=S.coeff (2*m-i):=if_pos iz
  rw [bf _ (by omega),←rv A,←rv B,ar,br,reversed_factor_coeff ch m a,if_neg (by omega),add_zero] at er
  exact (neg_unique er).trans (neg_unique (twice ch _)).symm

/-- Coefficients of the universal, constant-one solution, defined without
division. This recurrence works over every characteristic-two residue ring. -/
def quarticCoefficient (a b c:T) : Nat→T
  | 0=>1
  | n+1=>
    ((if (n+1)%2=0 then quarticCoefficient a b c ((n+1)/2) else 0)
        +b*(if n%2=0 then quarticCoefficient a b c (n/2) else 0))+
    a*((if n%2=0 then quarticCoefficient a b c (n/2) else 0)+
       (if 0<n then b*(if (n-1)%2=0 then quarticCoefficient a b c ((n-1)/2) else 0) else 0))+
    c*quarticCoefficient a b c n
termination_by n=>n
decreasing_by all_goals omega

private theorem scale_spread (z : T) {r : Nat} (F : Series T) (G : Nat→T)
    (small : ∀i,i<r→F.coeff i=z*G i) (i : Nat) (lt:i/2<r) :
    (spread 2 F).coeff i=z*(if i%2=0 then G (i/2) else 0):=by
  change (if i%2=0 then F.coeff (i/2) else 0)=_;split
  · exact small _ lt
  · exact (mul_zero _).symm

theorem quartic_coeff_scaled (ch:(1:T)+1=0) {m:Nat} (a b c:T) (F:Series T)
    (equ:∀i,i<m→(reverseFactor 1 a*(reverseFactor 1 b*spread 2 F)).coeff i=(reverseFactor 1 c*F).coeff i) :
    ∀i,i<m→F.coeff i=F.coeff 0*quarticCoefficient a b c i:=by
  let z:=F.coeff 0;let G:=quarticCoefficient a b c
  intro i;induction i using Nat.strongRecOn with
  | ind i ih=>
    intro lo
    cases i with
    | zero=>rw [quarticCoefficient,mul_one]
    | succ n=>
      have sm (i:Nat) (lt:i<n+1):F.coeff i=z*G i:=ih i lt (by omega)
      have s₁:=scale_spread z F G sm (n+1) (by omega)
      have s₂:=scale_spread z F G sm n (by omega)
      have s₃:=scale_spread z F G sm (n-1) (by omega)
      have e:=equ (n+1) lo
      rw [reversed_factor_coeff ch 1 a,reversed_factor_coeff ch 1 b,reversed_factor_coeff ch 1 c,
        if_pos (by omega),Nat.add_sub_cancel,reversed_factor_coeff ch 1 b,if_pos (by omega)] at e
      rw [s₁,s₂,s₃,sm n (by omega)] at e
      change F.coeff (n+1)=z*quarticCoefficient a b c (n+1)
      rw [quarticCoefficient]
      rw [if_pos (by omega : 1≤n+1)] at e
      have ee:=congrArg (·+(c*(z*G n))) e
      dsimp only at ee
      rw [add_assoc (F.coeff (n+1)),twice ch,add_zero] at ee
      rw [←ee];simp only [mul_add,G]
      by_cases pn:0<n
      · rw [if_pos pn,if_pos (by omega : 1≤n)];ac_rfl
      · rw [if_neg pn,if_neg (by omega : ¬1≤n)];simp only [mul_zero,add_zero];ac_rfl

/-- Universal obstruction polynomial evaluated over any coefficient ring. -/
def quarticTest (a:T) (m:Nat) : T :=
  degreeSum (fun i=>quarticCoefficient a (powK a 2) (powK (powK a 2) 2) (m-1-i)*powK (powK a 8) i) m

theorem quartic_root_test (ch:(1:T)+1=0) (a:T) {m:Nat} (mp:0<m) (Q F:Poly T)
    (bq:Bounded Q.val (m-1)) (bf:Bounded F.val m) (faithful:∀t:T,Polynomial.consts.cast t*F=0→t=0)
    (root:(Polynomial.evaluate (powK a 8)).cast Q=0)
    (eq:(nodeFactor 1 a*nodeFactor 1 (powK a 2))*spread 2 Q.val+
       (nodeFactor 1 (powK (powK a 2) 2)*nodeFactor m a)*Q.val=F.val) : quarticTest a m=0:=by
  let b:=powK a 2;let c:=powK b 2;let U:=quarticCoefficient a b c
  let R:=reverseAt (m-1) Q.val;let t:=R.coeff 0
  have rev:=quartic_reversed ch mp a b c Q.val F.val bq bf eq
  have qs:=quartic_coeff_scaled ch a b c R rev
  have atj (i:Nat) (small:i<m) : Q.val.coeff i=t*U (m-1-i):=by
    have ri:m-1-i<m:=by omega
    have r:=qs (m-1-i) ri
    change (if m-1-i≤m-1 then Q.val.coeff (m-1-(m-1-i)) else 0)=_ at r
    rwa [if_pos (by omega),show m-1-(m-1-i)=i by omega] at r
  let v:=quarticTest a m
  have scale (n:Nat) (le:n≤m) : degreeSum (fun i=>Q.val.coeff i*powK (powK a 8) i) n=
      t*degreeSum (fun i=>U (m-1-i)*powK (powK a 8) i) n:=by
    induction n with
    | zero=>exact (mul_zero _).symm
    | succ n ih=>
      change _+Q.val.coeff n*powK (powK a 8) n=t*(_+_)
      rw [ih (by omega),atj n (by omega),mul_add];ac_rfl
  have test:t*v=0:=by
    have atq:=Polynomial.value_eq (powK a 8) Q bq
    change (Polynomial.evaluate (powK a 8)).cast Q=degreeSum (fun i=>Q.val.coeff i*powK (powK a 8) i) (m-1+1) at atq
    rw [show m-1+1=m by omega,scale m (Nat.le_refl _),root] at atq;exact atq.symm
  have vq:Lift v*Q.val=0:=by
    apply Series.ext;funext i;rw [lift_coeff]
    by_cases sm:i<m
    · rw [atj i sm,←mul_assoc,mul_comm v t,test,zero_mul];rfl
    · rw [bq i (by omega),mul_zero];rfl
  apply faithful v;apply Subtype.ext
  change Lift v*F.val=0
  rw [←eq,mul_add]
  let B:=nodeFactor 1 a*nodeFactor 1 b;let D:=nodeFactor 1 c*nodeFactor m a
  change Lift v*(B*spread 2 Q.val)+Lift v*(D*Q.val)=0
  rw [show Lift v*(B*spread 2 Q.val)=B*(Lift v*spread 2 Q.val) by ac_rfl,
    show Lift v*(D*Q.val)=D*(Lift v*Q.val) by ac_rfl,←spread_scale,vq]
  have sp:spread 2 (0:Series T)=0:=by apply Series.ext;funext i;change (if i%2=0 then (0:T) else 0)=0;simp
  rw [sp,mul_zero,mul_zero,add_zero]

variable {K : Type v} [CutoffRing K]

/-- Every exact-degree point must annihilate this same explicit universal
polynomial if a saturated singleton obstruction exists. -/
theorem saturated_test_vanishes (one:(1:K)≠0) (hd:DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
    {p b k e i j : Nat} (P : Place K (k+1)) (big : 2≤k) (o : Obstruction A [p] b (2^(k+1)+e))
    (odd : ¬2∣e) (op : ¬2∣p) (pp : 0<p) (bp : 0<b) (be : 2∣b)
    (cap : e+1<2^(k+1)-1) (ps : p<2^(k+1)-1) (bs : b<2^(k+1))
    (sat : p+b+(2^(k+1)+e)=2*2^(k+1)) (dy : p+e=2^i) (head : 2^(k+1)=2^(j+1)*(p+e)) :
    quarticTest P.α (2^(k-1))=0 := by
  obtain ⟨Q,F,bq,bf,faith,root,eq⟩:=saturated_quartic_obstruction one hd A size P big o odd op pp bp be cap ps bs sat dy head
  exact quartic_root_test P.characteristic _ (Nat.pow_pos (by decide:0<2)) Q F bq bf faith root eq

end MZV.ThakurVisibility.BinaryPole
