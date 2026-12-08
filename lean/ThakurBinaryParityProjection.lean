import ThakurBinaryAffinePlace
import ThakurFrobeniusRational

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CutoffRing CarlitzResidues FieldMoments FiniteFieldAverage
open CarlitzPellarin CarlitzSubspace CarlitzCanonical ValueAlgebra Joint
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
local notation "S" => Series K
local notation "xx" => CarlitzSubspace.X (K:=K)
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x+y) := ⟨add_comm⟩

private theorem shift_support (n : Nat) : supported 2 n (xx n) := by
  intro i ni
  change (if i=n then 1 else 0)=0
  rw [if_neg (show i≠n by intro eq;subst i;exact ni rfl)]

private def trunc (G : S) : Nat→S
  | 0=>0
  | n+1=>trunc G n+monomial n (G.coeff n)

include one hd size
theorem square_supported_even (F : S) : supported 2 0 (F*F) := by
  have tc (i n : Nat) : (trunc F n).coeff i=if i<n then F.coeff i else 0:=by
    induction n with
    | zero=>simp [trunc];rfl
    | succ n ih=>
      change (trunc F n).coeff i+(if i=n then F.coeff n else 0)=_
      rw [ih];by_cases h:i=n
      · subst i;simp [zero_add]
      · by_cases lt:i<n <;> simp [lt,h,show i<n+1 ↔ i<n by omega,add_zero]
  have fr:=series_frobenius A one hd prime_two (f:=1) (by simpa using size) (by omega)
  have sup (n : Nat) : supported 2 0 (powK (trunc F n) 2):=by
    induction n with
    | zero=>rw [show trunc F 0=0 from rfl,pow_zero_base (by decide)];exact fun _ _=>rfl
    | succ n ih=>
      change supported 2 0 (powK (trunc F n+monomial n (F.coeff n)) 2)
      have e:=fr.add (trunc F n) (monomial n (F.coeff n))
      rw [size] at e
      rw [e];apply support_add ih
      rw [show powK (monomial n (F.coeff n)) 2=monomial (n+n) (F.coeff n*F.coeff n) by simp only [powK,mul_one,Analytic.mono_mul]]
      intro k hk;change (if k=n+n then _ else 0)=0;rw [if_neg (by omega)]
  intro i ni
  have near : Analytic.Weak.agrees i (trunc F (i+1)) F:=fun j hj=>by change (trunc F (i+1)).coeff j=F.coeff j;rw [tc,if_pos (by omega)]
  have eq:=(Analytic.Weak.agrees_ring i).mul near near i (Nat.le_refl _)
  rw [←eq]
  simpa only [powK,mul_one] using sup (i+1) i ni

/-- Projection onto either parity class preserves rational proportionality
to an even series, after squaring the initial polynomial denominator. -/
theorem part_rational_multiple {Z G : S} (evenG : supported 2 0 G) (per : Geometric.RationalMultiple Z G) (r : Nat) :
    Geometric.RationalMultiple (part 2 r Z) G := by
  obtain ⟨D,P,d,p,dd,pp,unit,eq⟩:=per
  let Q:=D*D
  let B:=D*P
  have e:Q*Z=B*G:=by change (D*D)*Z=(D*P)*G;rw [mul_assoc,eq,mul_assoc]
  have pr:=congrArg (part 2 r) e
  rw [part_mul_zero (square_supported_even A one hd size D),mul_comm B G,part_mul_zero evenG,mul_comm G] at pr
  refine ⟨Q,part 2 r B,d+d,d+p,bounded_mul dd dd,?_,?_,pr⟩
  · intro i hi;change (if _ then B.coeff i else 0)=0
    split
    · exact bounded_mul dd pp i hi
    · rfl
  · change (D*D).coeff 0=1;rw [mul_constant,unit,mul_one]

omit one hd size in
theorem parity_project_affine {E Y Z : S} {v : Nat} (even : 2∣v) (pv : 0<v)
    (se : supported 2 0 E) (sy : supported 2 0 Y)
    (ch : ∀F:S,F+F=0)
    (eq : Z=(1+xx (2*v-1))*E+(xx v+xx (2*v-1))*Y) :
    xx (v-1)*part 2 0 Z+part 2 1 Z = xx (v-1)*((1+xx v)*E) := by
  let X:=xx v;let M:=xx (2*v-1);let H:=xx (v-1)
  have mv:(2*v-1)%2=1:=by omega
  have vv:v%2=0:=Nat.mod_eq_zero_of_dvd even
  have sX : supported 2 0 X:=by intro i hi;exact shift_support v i (by simpa only [vv,Nat.zero_mod] using hi)
  have sM : supported 2 1 M:=by intro i hi;exact shift_support (2*v-1) i (by simpa only [mv] using hi)
  have ee : supported 2 0 (E+X*Y):=support_add se (support_mul sX sy)
  have oe : supported 2 1 (M*(E+Y)):=support_mul sM (support_add se sy)
  have zz : Z=(E+X*Y)+M*(E+Y):=by rw [eq];change (1+M)*E+(X+M)*Y=_;simp only [add_mul,mul_add,one_mul,add_assoc];congr 1;rw [←add_assoc,add_comm (M*E),add_assoc]
  have exp : H*X=M:=by change xx (v-1)*xx v=xx (2*v-1);rw [Xadd];congr 1;omega
  rw [zz,part_add 2 0 (E+X*Y) _,part_add 2 1 (E+X*Y) _,part_support ee,part_support oe,part_other (by decide:0%2≠1%2) oe,
    part_other (by decide:1%2≠0%2) ee,zero_add,add_zero]
  change H*(E+X*Y)+M*(E+Y)=H*((1+X)*E)
  rw [←exp];simp only [mul_add,add_mul,one_mul]
  calc
    _ = (H*E+H*(X*E))+(H*(X*Y)+H*(X*Y)) := by ac_rfl
    _ = _ := by rw [ch,add_zero]


omit one hd size in
theorem poly_times_multiple {E G B : S} (poly : ValueAlgebra.Polynomial B)
    (line : Geometric.RationalMultiple E G) : Geometric.RationalMultiple (B*E) G := by
  obtain ⟨D,P,d,p,dd,pp,u,eq⟩:=line
  obtain ⟨k,bk⟩:=poly
  refine ⟨D,B*P,d,k+p,dd,bounded_mul bk pp,u,?_⟩
  calc
    _ = B*(D*E) := by ac_rfl
    _ = _ := by rw [eq,mul_assoc]

omit one hd size in
theorem sum_multiples {E F G : S} (left : Geometric.RationalMultiple E G)
    (right : Geometric.RationalMultiple F G) : Geometric.RationalMultiple (E+F) G := by
  obtain ⟨D,P,d,p,dd,pp,u,eq⟩:=left
  obtain ⟨V,U,v,m,vv,uu,w,fe⟩:=right
  refine ⟨D*V,V*P+D*U,d+v,max (v+p) (d+m),bounded_mul dd vv,bounded_add (fun i hi=>bounded_mul vv pp i (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hi)) (fun i hi=>bounded_mul dd uu i (Nat.lt_of_le_of_lt (Nat.le_max_right ..) hi)),
    by rw [mul_constant,u,w,mul_one],?_⟩
  rw [mul_add,add_mul]
  congr 1
  · rw [mul_comm D V,mul_assoc,eq,mul_assoc]
  · rw [mul_assoc,fe,mul_assoc]

theorem cancel_polynomial_multiple {B E G : S} (poly : ValueAlgebra.Polynomial B) (nb : B≠0) (g : G.coeff 0≠0)
    (line : Geometric.RationalMultiple (B*E) G) : Geometric.RationalMultiple E G := by
  obtain ⟨D,P,d,p,dd,pp,u,eq⟩:=line
  have dn:D≠0:=by intro z;exact one (u.symm.trans (congrArg (fun s:S=>s.coeff 0) z))
  have nz:=FieldFrobenius.series_domain hd _ _ dn nb
  let r:=frac hd P (D*B) nz
  have rat : IsRational hd r:=⟨_,_,nz,⟨p,pp⟩,by obtain ⟨k,bk⟩:=poly;exact ⟨_,bounded_mul dd bk⟩,rfl⟩
  apply rational_multiple_from_ambient A one hd (by omega) E G g r rat
  apply Quotient.sound
  change E*((D*B)*1)=(P*G)*1
  rw [mul_one,mul_one,mul_comm E (D*B),mul_assoc,eq]

/-- A nonsquare coefficient in an affine binary weak prefix allows the
singleton mixed period to be recovered by projecting onto even and odd
powers of the uniformizer. -/
theorem projected_affine_multiple {E Z G : S} {v : Nat} (pv : 0<v)
    (sg : supported 2 0 G) (g : G.coeff 0≠0)
    (expr : xx (v-1)*part 2 0 ((1+xx v)*Z)+part 2 1 ((1+xx v)*Z)=xx (v-1)*((1+xx v)*E))
    (line : Geometric.RationalMultiple Z G) : Geometric.RationalMultiple E G := by
  let A₀:S:=1+xx v
  let H:=xx (v-1)
  have p0 : ValueAlgebra.Polynomial A₀:=⟨v,bounded_add (fun i hi=>if_neg (by omega : i≠0)) (bounded_X v)⟩
  have pH : ValueAlgebra.Polynomial H:=⟨_,bounded_X (v-1)⟩
  have az:=poly_times_multiple p0 line
  have evenline:=part_rational_multiple A one hd size sg az 0
  have oddline:=part_rational_multiple A one hd size sg az 1
  have mixed:=sum_multiples (poly_times_multiple pH evenline) oddline
  change Geometric.RationalMultiple (xx (v-1)*part 2 0 ((1+xx v)*Z)+part 2 1 ((1+xx v)*Z)) G at mixed
  rw [expr,←mul_assoc] at mixed
  have nH : H≠0:=fun z=>(ThakurGauss.mono_initial one (v-1)).ord.2 (congrArg (fun s:S=>s.coeff (v-1)) z)
  have nA : A₀≠0:=by
    intro z;have c:=congrArg (fun s:S=>s.coeff 0) z
    change 1+(if 0=v then (1:K) else 0)=0 at c
    rw [if_neg (by omega),add_zero] at c;exact one c
  obtain ⟨a,ba⟩:=p0
  exact cancel_polynomial_multiple A one hd size ⟨_,bounded_mul (bounded_X (v-1)) ba⟩
    (FieldFrobenius.series_domain hd H A₀ nH nA) g mixed

theorem affine_period_projection {E Y Z G : S} {v : Nat} (even : 2∣v) (pv : 0<v)
    (se : supported 2 0 E) (sy : supported 2 0 Y) (sg : supported 2 0 G) (g : G.coeff 0≠0)
    (ch : ∀F:S,F+F=0)
    (eq : (1+xx v)*Z=(1+xx (2*v-1))*E+(xx v+xx (2*v-1))*Y)
    (line : Geometric.RationalMultiple Z G) : Geometric.RationalMultiple E G := by
  exact projected_affine_multiple A one hd size pv sg g (parity_project_affine even pv se sy ch eq) line

end MZV.ThakurVisibility.BinaryShape
