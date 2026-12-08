import ThakurBinaryFinitePlace
import TerminalSpecialization

namespace MZV.ThakurVisibility.BinaryPrime
open CutoffRing FiniteFieldAverage FieldMoments Joint
variable {B S T : Type u} [CutoffRing B] [CutoffRing S] [CutoffRing T]
private local instance {U : Type v} [CutoffRing U] : Std.Associative (fun x y : U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type v} [CutoffRing U] : Std.Commutative (fun x y : U=>x*y) := ⟨mul_comm⟩

theorem unit_one : HasUnitInverse (1:T) := ⟨1,mul_one _⟩

theorem unit_mul {x y : T} (ux : HasUnitInverse x) (uy : HasUnitInverse y) : HasUnitInverse (x*y) := by
  obtain ⟨a,ax⟩:=ux;obtain ⟨b,byy⟩:=uy
  refine ⟨a*b,?_⟩
  rw [show x*y*(a*b)=x*a*(y*b) by ac_rfl,ax,byy,mul_one]

theorem unit_pow {x : T} (ux : HasUnitInverse x) (m : Nat) : HasUnitInverse (powK x m) := by
  induction m with
  | zero=>exact unit_one
  | succ m ih=>exact unit_mul ux ih

theorem unit_nz (one : (1:T)≠0) {t : T} (unit : HasUnitInverse t) : t≠0 := by
  rintro rfl;obtain ⟨y,eq⟩:=unit;rw [zero_mul] at eq;exact one eq.symm

/-- Rational functions regular at the chosen point. The regular denominator
may be any polynomial whose specialization is a unit. -/
def Regular (source : ScalarMap B S) (atPoint : ScalarMap B T) (x : S) (y : T) :=
  ∃ n d : B,HasUnitInverse (atPoint.cast d) ∧ source.cast n=x*source.cast d ∧ atPoint.cast n=y*atPoint.cast d

theorem regular_value (S₀ : ScalarMap B S) (T₀ : ScalarMap B T) (n : B) : Regular S₀ T₀ (S₀.cast n) (T₀.cast n) := by
  refine ⟨n,1,T₀.one ▸ unit_one,?_,?_⟩
  · rw [S₀.one,mul_one]
  · rw [T₀.one,mul_one]

theorem regular_functional (S₀ : ScalarMap B S) (T₀ : ScalarMap B T)
    (inj : ∀{a b},S₀.cast a=S₀.cast b→a=b) {x : S} {y z : T}
    (ey : Regular S₀ T₀ x y) (ez : Regular S₀ T₀ x z) : y=z := by
  obtain ⟨n,d,ud,sx,tx⟩:=ey;obtain ⟨m,b,ub,sy,ty⟩:=ez
  have cross : n*b=m*d:=inj (by rw [S₀.mul,S₀.mul,sx,sy];ac_rfl)
  have rhs:=congrArg T₀.cast cross
  rw [T₀.mul,T₀.mul,tx,ty] at rhs
  have eq : y*(T₀.cast d*T₀.cast b)=z*(T₀.cast d*T₀.cast b):=by
    rw [←mul_assoc,rhs];ac_rfl
  obtain ⟨t,ut⟩:=unit_mul ud ub
  have result:=congrArg (·*t) eq
  simpa only [mul_assoc,ut,mul_one] using result

theorem regular_rel (S₀ : ScalarMap B S) (T₀ : ScalarMap B T) : TerminalLucas.RingRelation (Regular S₀ T₀) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [S₀.zero,T₀.zero] using regular_value S₀ T₀ 0
  · simpa only [S₀.one,T₀.one] using regular_value S₀ T₀ 1
  · rintro a b c d ⟨n,m,um,sx,tx⟩ ⟨u,v,uv,sy,ty⟩
    refine ⟨n*v+u*m,m*v,by rw [T₀.mul];exact unit_mul um uv,?_,?_⟩
    · rw [S₀.add,S₀.mul,S₀.mul,S₀.mul,sx,sy,add_mul];congr 1 <;> ac_rfl
    · rw [T₀.add,T₀.mul,T₀.mul,T₀.mul,tx,ty,add_mul];congr 1 <;> ac_rfl
  · rintro x y ⟨n,m,um,sx,tx⟩
    exact ⟨-n,m,um,by rw [S₀.neg,sx,neg_mul],by rw [T₀.neg,tx,neg_mul]⟩
  · rintro a b c d ⟨n,m,um,sx,tx⟩ ⟨u,v,uv,sy,ty⟩
    refine ⟨n*u,m*v,by rw [T₀.mul];exact unit_mul um uv,?_,?_⟩
    · rw [S₀.mul,S₀.mul,sx,sy];ac_rfl
    · rw [T₀.mul,T₀.mul,tx,ty];ac_rfl

theorem regular_inverse (S₀ : ScalarMap B S) (T₀ : ScalarMap B T) {a x : S} {b y : T}
    (rel : Regular S₀ T₀ a b) (ax : a*x=1) (by₀ : b*y=1) : Regular S₀ T₀ x y := by
  obtain ⟨n,d,u,sx,tx⟩:=rel
  refine ⟨d,n,tx ▸ unit_mul ⟨y,by₀⟩ u,?_,?_⟩
  · rw [sx,←mul_assoc,mul_comm x a,ax,one_mul]
  · rw [tx,←mul_assoc,mul_comm y b,by₀,one_mul]

end MZV.ThakurVisibility.BinaryPrime
