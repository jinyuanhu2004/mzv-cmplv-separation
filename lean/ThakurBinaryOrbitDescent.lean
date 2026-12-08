import ThakurBinarySaturatedPlace

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint CarlitzCanonical
open Carlitz.Analytic (Bounded)
open BinaryPrime
variable {R : Type u} [CutoffRing R]
private local instance : Std.Associative (fun x y:Series R=>x*y):=⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y:Series R=>x*y):=⟨mul_comm⟩

/-- The consecutive factors α−y^(2^i) for j≤i<j+r. -/
def orbitBand (a : R) (j : Nat) : Nat→Series R
  | 0=>1
  | r+1=>nodeFactor (2^(j+r)) a*orbitBand a j r

theorem orbitBand_split (a : R) (j s t : Nat) :
    orbitBand a j (s+t)=orbitBand a j s*orbitBand a (j+s) t := by
  induction t with
  | zero=>exact (mul_one _).symm
  | succ t ih=>change nodeFactor (2^(j+(s+t))) a*orbitBand a j (s+t)=
      orbitBand a j s*(nodeFactor (2^(j+s+t)) a*orbitBand a (j+s) t)
               rw [←Nat.add_assoc,ih];ac_rfl

theorem band_poly (a : R) (j r : Nat) : isPoly (orbitBand a j r):=by
  induction r with
  | zero=>exact ⟨0,Carlitz.Analytic.bounded_X 0⟩
  | succ r ih=>exact isPoly_mul (isPoly_node _ _) ih

theorem band_spread (a : R) (j r : Nat) (F : Series R) :
    spread 2 (orbitBand a j r*F)=orbitBand a (j+1) r*spread 2 F:=by
  induction r with
  | zero=>simp [orbitBand,one_mul]
  | succ r ih=>
    change spread 2 ((nodeFactor (2^(j+r)) a*orbitBand a j r)*F)=
      (nodeFactor (2^(j+1+r)) a*orbitBand a (j+1) r)*spread 2 F
    rw [mul_assoc,mul_assoc,spread_node (by decide : 0<2),ih,show j+1+r=(j+r)+1 by omega,Nat.pow_succ']

private theorem band_decimate (a : R) (j r : Nat) (F : Series R) :
    decimate 2 (orbitBand a (j+1) r*F)=orbitBand a j r*decimate 2 F:=by
  induction r with
  | zero=>simp [orbitBand,one_mul]
  | succ r ih=>
    change decimate 2 ((nodeFactor (2^(j+1+r)) a*orbitBand a (j+1) r)*F)=
      (nodeFactor (2^(j+r)) a*orbitBand a j r)*decimate 2 F
    rw [mul_assoc,mul_assoc,show j+1+r=(j+r)+1 by omega,Nat.pow_succ',decimate_node (by decide : 0<2),ih]

private theorem band_cancel (a : R) (unit : HasUnitInverse a) (j r : Nat) {F G : Series R}
    (eq : orbitBand a j r*F=orbitBand a j r*G) : F=G:=by
  induction r with
  | zero=>simpa only [orbitBand,one_mul] using eq
  | succ r ih=>
    change (nodeFactor (2^(j+r)) a*orbitBand a j r)*F=(nodeFactor (2^(j+r)) a*orbitBand a j r)*G at eq
    rw [mul_assoc,mul_assoc] at eq
    exact ih (cancel_node_unit (Nat.pow_pos (by decide)) ⟨unit.choose,(mul_comm ..).trans unit.choose_spec⟩ eq)

private theorem band_drop (a : R) (r m : Nat) (U : Series R) (poly : isPoly U)
    (bd : Bounded (orbitBand a 0 r*U) (m+(2^r-1))) : Bounded U m := by
  induction r with
  | zero=>simpa only [orbitBand,Nat.pow_zero,Nat.sub_self,Nat.add_zero,one_mul] using bd
  | succ r ih=>
    have q:0<2^r:=Nat.pow_pos (by decide)
    have qq:m+(2^(r+1)-1)=(m+(2^r-1))+2^r:=by rw [Nat.pow_succ];omega
    rw [qq] at bd
    change Bounded ((nodeFactor (2^(0+r)) a*orbitBand a 0 r)*U) _ at bd
    rw [Nat.zero_add,mul_assoc] at bd
    exact ih (drop_degree q a (isPoly_mul (band_poly ..) poly) bd)

private theorem twice_zero (ch : (1:R)+1=0) (x : Series R) : x+x=0:=by
  have h:(1:Series R)+1=0:=by change constants.cast 1+constants.cast 1=(0:Series R);rw [←constants.add,ch,constants.zero]
  have e:=congrArg (fun t:Series R=>t*x) h;simpa only [add_mul,one_mul,zero_mul] using e

/-- Divides a binary finite-place equation by the whole orbit, without
a factorization over a field. Each descent applies coefficient decimation
to one additional factor of the known forcing. -/
theorem orbit_descent (a : R) (ch : (1:R)+1=0) (unit : HasUnitInverse a)
    (n m : Nat) (H M F : Series R) (pm : isPoly M) (pf : isPoly F)
    (bd : Bounded H (m+(2^n-1)))
    (eq : spread 2 H+(nodeFactor (2^n) a*M)*H=orbitBand a 1 n*F) :
    ∃S : Series R,Bounded S m ∧ H=orbitBand a 0 n*S ∧
      spread 2 S+(nodeFactor 1 a*M)*S=F := by
  have build (r j : Nat) (total:j+r=n) : ∃S,isPoly S ∧ H=orbitBand a j r*S:=by
    induction r generalizing j with
    | zero=>exact ⟨H,⟨_,bd⟩,(one_mul _).symm⟩
    | succ r ih=>
      obtain ⟨U,pu,rep⟩:=ih (j+1) (by omega)
      let V:=orbitBand a (j+1) (r+1)
      have v:V=nodeFactor (2^n) a*orbitBand a (j+1) r:=by
        change nodeFactor (2^(j+1+r)) a*_=_;rw [show j+1+r=n by omega]
      have fac:orbitBand a 1 n=orbitBand a 1 j*V:=by
        rw [show n=j+(r+1) by omega,orbitBand_split a 1 j (r+1),show 1+j=j+1 by omega]
      have back:(nodeFactor (2^n) a*M)*H=V*(M*U):=by rw [rep,v];ac_rfl
      have forward:spread 2 H=V*(orbitBand a 1 j*F+M*U):=by
        rw [mul_add,show V*(orbitBand a 1 j*F)=(orbitBand a 1 j*V)*F by ac_rfl,←fac,←eq,←back,add_assoc,twice_zero ch,add_zero]
      let S:=decimate 2 (orbitBand a 1 j*F+M*U)
      refine ⟨S,isPoly_decimate (by decide : 0<2) (isPoly_add (isPoly_mul (band_poly ..) pf) (isPoly_mul pm pu)),?_⟩
      exact (decimate_spread (by decide : 0<2) H).symm.trans ((congrArg (decimate 2) forward).trans (band_decimate a j (r+1) _))
  obtain ⟨S,ps,rep⟩:=build n 0 (Nat.zero_add n)
  have last : nodeFactor (2^n) a*orbitBand a 0 n=nodeFactor 1 a*orbitBand a 1 n:=by
    have eq:=orbitBand_split a 0 1 n
    rw [show 1+n=n+1 by omega,orbitBand,show 0+n=n by omega] at eq
    simpa only [orbitBand,Nat.zero_add,Nat.pow_zero,mul_one] using eq
  have weight:(nodeFactor (2^n) a*M)*(orbitBand a 0 n*S)=orbitBand a 1 n*((nodeFactor 1 a*M)*S):=by
    calc _=(nodeFactor (2^n) a*orbitBand a 0 n)*(M*S):=by ac_rfl
         _=_:=by rw [last];ac_rfl
  have bound:=rep ▸ bd;refine ⟨S,band_drop a n m S ps bound,rep,?_⟩
  apply band_cancel a unit 1 n
  rw [mul_add]
  rw [rep,band_spread,weight] at eq
  exact eq

end MZV.ThakurVisibility.BinaryPole
