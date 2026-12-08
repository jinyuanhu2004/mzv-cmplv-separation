import ThakurOriginCoordinates
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

/-- The first nonzero Taylor coefficient after reduction modulo x=1/θ. -/
structure TaylorOrder (F : Series R) (n : Nat) : Prop where
  integral : ChartBound one hd F 0
  before : ∀i,i<n→Lower one hd (F.coeff i) 1
  leading : FractionOrder hd (F.coeff n) 0

namespace TaylorOrder
variable {F G U : Series (Coefficient one hd)} {n : Nat}
theorem unit (fb : ChartBound one hd U 0) (v : U.coeff 0=1) : TaylorOrder one hd U 0 :=
  ⟨fb,by omega,v ▸ fracOrder_one one hd⟩

theorem of_scalar {f : Series K} (v : HasXOrder f n) :
    TaylorOrder one hd ((BaseChange.seriesMap (base one hd)).cast f) n := by
  have ord {a : K} (nz : a≠0) : FractionOrder hd ((base one hd).cast a) 0 :=
    ⟨constants.cast a,1,seriesOne one,0,0,(mono_initial nz 0).ord,one_order one,rfl,rfl⟩
  refine ⟨fun i=>?_,fun i hi=>?_,ord v.2⟩
  · change Lower one hd ((base one hd).cast (f.coeff i)) 0
    by_cases z : f.coeff i=0
    · rw [z,(base one hd).zero];exact Or.inl rfl
    · exact Or.inr ⟨0,ord z,Int.le_refl _⟩
  · change Lower one hd ((base one hd).cast (f.coeff i)) 1
    rw [v.1 i hi,(base one hd).zero];exact Or.inl rfl

theorem negate (v : TaylorOrder one hd F n) : TaylorOrder one hd (-F) n :=
  ⟨chart_neg one hd v.integral,fun i hi=>(v.before i hi).neg one hd,fracOrder_neg one hd v.leading⟩

theorem transfer (eq : AgreeAt one hd F G 0) (b : TaylorOrder one hd G n) : TaylorOrder one hd F n := by
  refine ⟨agree_bound one hd eq b.integral,fun i hi=>?_,?_⟩
  · rw [←sub_plus (F.coeff i) (G.coeff i)]
    exact (eq i).add one hd (b.before i hi)
  · have lo:=(agree_symm one hd eq) n
    have a:=lower_sub one hd b.leading lo (by decide : (0:Int)<0+1)
    have inv : G.coeff n-(G.coeff n-F.coeff n)=F.coeff n := by
      let c:=G.coeff n
      let d:=F.coeff n
      change c-(c-d)=d
      calc
        _ = ((c-d)+d)-(c-d) := congrArg (·-(c-d)) (sub_plus c d).symm
        _ = d := by rw [sub_eq_add_neg,add_comm (c-d) d,add_assoc,add_neg,add_zero]
    exact inv ▸ a

private theorem finiteLower (m : Nat) (g : Fin m→R) (a : ∀i,Lower one hd (g i) 1) :
    Lower one hd (sumBelow m g) 1 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih => exact (a 0).add one hd (ih _ (fun i=>a i.succ))

theorem multiply_unit (u : TaylorOrder one hd U 0) (v : TaylorOrder one hd F n) :
    TaylorOrder one hd (U*F) n := by
  refine ⟨chart_mul one hd u.integral v.integral,?_,?_⟩
  · intro i le
    apply finiteLower one hd (i+1) (fun j=>U.coeff j.val*F.coeff (i-j.val))
    intro j;exact (u.integral j.val).mul one hd (v.before _ (by omega))
  · let tail:=sumBelow n (fun j=>U.coeff (j.val+1)*F.coeff (n-(j.val+1)))
    have small : Lower one hd tail 1:=finiteLower one hd n _ (fun j=>
      (u.integral (j.val+1)).mul one hd (v.before _ (by have :=j.isLt;omega)))
    have h:=lower_sub one hd (fracOrder_mul one hd u.leading v.leading) (small.neg one hd) (by decide : (0:Int)+0<1)
    change FractionOrder hd (U.coeff 0*F.coeff n+tail) 0
    simpa only [sub_eq_add_neg,negneg] using h

end TaylorOrder
end MZV.ThakurGauss

