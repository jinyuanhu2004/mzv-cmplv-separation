import ThakurBinaryAffineWeak
import ThakurBinaryMixedFinite

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra BinaryShape
open WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "xp" => BinaryFactors.xpower one hd
local notation "I" => incl one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x+y) := ⟨add_comm⟩
include one hd size

private theorem binary_unit_power (j : Nat) : powK (1+xp 1) (2^j)=1+xp (2^j) := by
  have fr:=prime_frobenius one hd A prime_two (f:=1) (by simpa using size)
  have e:=(CarlitzPellarin.frobMap fr j).add 1 (xp 1)
  simpa only [CarlitzPellarin.frobMap,iterate_power,pow_one_base,←BinaryFactors.x_pow,Nat.one_mul] using e

omit size in
private theorem balanced_order {a b x : R} {va vb : Int} (eq : a*b=x) (ob : FractionOrder hd b vb)
    (ox : FractionOrder hd x (va+vb)) : FractionOrder hd a va := by
  have na : a≠0:=by intro z;rw [z,zero_mul] at eq;exact fracOrder_nonzero one hd ox eq.symm
  obtain ⟨u,ou⟩:=fracOrder_exists one hd na
  have both:=fracOrder_mul one hd ou ob
  rw [eq] at both
  have same:=order_unique both ox
  have uu:u=va:=by omega
  rwa [←uu]

/-- At the finite prime, both coefficients of a genuine diagonal
decomposition have order D-v, including the shortest diagonal pair. -/
theorem affine_coefficients {D v : Nat} (dD : ∃b,D=2^b) (dV : ∃j,v=2^j) (lt : D<v)
    {l m : R} (comp : l+m=1) (mval : (1+m*powK θ v)*powK (1+θ) (v-D)=1) :
    ∃l' m' : R,Star one hd l l' ∧ Star one hd m m' ∧ l'+m'=1 ∧
      FractionOrder hd l' ((D:Int)-v) ∧ FractionOrder hd m' ((D:Int)-v) := by
  obtain ⟨b,hb⟩:=dD
  obtain ⟨j,hj⟩:=dV
  have pD : 0<D:=hb ▸ Nat.pow_pos (by decide)
  have pv : 0<v:=hj ▸ Nat.pow_pos (by decide)
  let U:=powK (1+xp 1) (v-D)
  let η:=1+m*powK θ v
  have uo : FractionOrder hd U 0:=by simpa only [Int.zero_mul] using fracOrder_pow one hd (one_plus_xp one hd (s:=1) (by decide)) (v-D)
  obtain ⟨s,us⟩:=inverse_exists one hd U (fracOrder_nonzero one hd uo)
  have s0:=Star.oneV one hd
  have st:=Star.thetaV one hd
  have su:=(s0.add one hd st).pow one hd (v-D)
  have ss : Star one hd η s:=su.inv one hd (by rw [mul_comm];exact mval) us
  have xp1 (n : Nat) : powK (xp 1) n=xp n:=by rw [←BinaryFactors.x_pow,Nat.one_mul]
  have stx:=Star.x one hd
  have im : (1+η)*(xp v)=m:=by
    have e : 1+η=m*powK θ v:=by dsimp only [η];rw [←add_assoc,char_two one hd A size,zero_add]
    rw [e,mul_assoc,show powK θ v*xp v=1 from theta_exponents one hd v,mul_one]
  have mref:= (s0.add one hd ss).mul one hd (stx.pow one hd v)
  change Star one hd ((1+η)*powK (xp 1) v) ((1+s)*powK θ v) at mref
  rw [xp1,im] at mref
  let m':=(1+s)*powK θ v
  have me : 1+m=l:=by rw [←comp,add_assoc,char_two one hd A size,add_zero]
  have lref:=s0.add one hd mref
  rw [me] at lref
  have Utop : U*(1+xp D)=1+xp v:=by
    have d : powK (1+xp 1) D=1+xp D:=hb ▸ binary_unit_power one hd A size b
    have w : powK (1+xp 1) v=1+xp v:=hj ▸ binary_unit_power one hd A size j
    rw [←d,←w]
    dsimp only [U];rw [←FieldMoments.pow_add,show v-D+D=v by omega]
  have eff : (1+s)*(1+xp v)=xp D+xp v:=by
    have sr : s*(1+xp v)=1+xp D:=by rw [←Utop,←mul_assoc,mul_comm s U,us,one_mul]
    rw [add_mul,one_mul,sr]
    calc
      _ = ((1:R)+1)+(xp D+xp v) := by ac_rfl
      _ = _ := by rw [char_two one hd A size,zero_add]
  have sumo : FractionOrder hd (xp D+xp v) (D:Int):=exact_add one hd (xp_order one hd D)
    (Or.inr ⟨_,xp_order one hd v,by omega⟩)
  have os : FractionOrder hd (1+s) (D:Int):=balanced_order one hd eff (one_plus_xp one hd pv)
    (by simpa only [Int.add_zero] using sumo)
  have om : FractionOrder hd m' ((D:Int)-v):=by simpa only [Int.sub_eq_add_neg] using fracOrder_mul one hd os (theta_power_order one hd v)
  have ol : FractionOrder hd (1+m') ((D:Int)-v):=by rw [add_comm];exact exact_add one hd om (Or.inr ⟨_,fracOrder_one one hd,by omega⟩)
  exact ⟨_,m',lref,mref,by rw [add_assoc,char_two one hd A size,add_zero],ol,om⟩


/-- The reversed weak cutoff has a unit limit. Its difference from the limit
has order D plus the degree-n singleton order, for every n including zero. -/
theorem affine_prefix_error {P : Word} {D v : Nat} (pp : Positive P) (wt : P.sum=v)
    (dy : ∃i,D=2^i) (dv : ∃j,v=2^j) (lt : D<v) (aff : AffineWeak one hd A size P D v) :
    ∃L : R,FractionOrder hd L 0 ∧ ∀n,FractionOrder hd (prefixFactor one hd A P n-L)
        ((D+degreeOrder A one hd v n:Nat):Int) := by
  have pD : 0<D:=by obtain ⟨b,e⟩:=dy;rw [e];exact Nat.pow_pos (by decide)
  have pv : 0<v:=by omega
  obtain ⟨l,m,sum,rep,inv⟩:=aff.singleton_decomposition one hd A size (Nat.le_of_lt lt) dv
  obtain ⟨u,s,lu,ms,us,uo,so⟩:=affine_coefficients one hd A size dy dv lt sum inv
  let Z:=infinite one hd A v
  let G:=baseTerm one hd A v
  let L:=u*Z+s*G
  have lim : L=(1+s*xp v)*Z:=by
    change u*Z+s*((1+xp v)*Z)=(1+s*xp v)*Z
    rw [←mul_assoc,←add_mul,mul_add,mul_one,←add_assoc,us]
  have l0 : FractionOrder hd L 0:=by
    rw [lim]
    have k:=fracOrder_mul one hd so (xp_order one hd v)
    have l:=exact_add one hd (fracOrder_one one hd) (Or.inr ⟨_,k,by omega⟩)
    exact fracOrder_mul one hd l (unit_infinite one hd A v)
  refine ⟨L,l0,fun n=>?_⟩
  let T:=powK θ (n*v)
  let F:=finite one hd A v (n+1)
  let Rn:=remainder one hd A v n
  have nw :=prefix_pair one hd A size P pp n
  rw [wt,rep] at nw
  have sing:=prefix_pair one hd A size [v] (fun i hi=>(List.mem_singleton.mp hi) ▸ pv) n
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero,singleton_prefix one hd A size pv] at sing
  have deg:=degree_reversal one hd A size v n pv
  have rhs:=(lu.mul one hd sing).add one hd (ms.mul one hd deg)
  have e:=nw.functional one hd rhs
  change T*prefixFactor one hd A P n=u*(T*F)+s*(T*(G+Rn)) at e
  have clear : T*prefixFactor one hd A P n=T*(u*F+s*(G+Rn)):=by rw [e,mul_add T (u*F) (s*(G+Rn))];ac_rfl
  have eq:=congrArg (xp (n*v)*·) clear
  change xp (n*v)*(T*prefixFactor one hd A P n)=xp (n*v)*(T*(u*F+s*(G+Rn))) at eq
  simp only [←mul_assoc,mul_comm (xp (n*v)) T,show T*xp (n*v)=1 from theta_exponents one hd _,one_mul] at eq
  have err : prefixFactor one hd A P n-L=s*Rn+u*(Z-F):=by
    rw [eq]
    change _-(u*Z+s*G)=_
    simp only [sub_eq_add_neg,neg_same one hd A size,mul_add]
    calc
      _ = (s*Rn+(u*Z+u*F))+(s*G+s*G) := by ac_rfl
      _ = _ := by rw [char_two one hd A size,add_zero]
  rw [err]
  have main:=fracOrder_mul one hd so (remainder_order one hd A size v n pv)
  have other:=fracOrder_mul one hd uo (actual_tail one hd A size v (n+1) pv)
  have gap:=order_gap one hd A size v n pv
  apply exact_add one hd
  · exact (show ((D:Int)-v)+((v+degreeOrder A one hd v n:Nat):Int)=((D+degreeOrder A one hd v n:Nat):Int) by omega) ▸ main
  · exact Or.inr ⟨_,other,by omega⟩

end MZV.ThakurVisibility.BinaryPlace
