import ThakurBinaryParityProjection

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage
open CarlitzPellarin CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace ValueAlgebra Joint WordCuts
open Thakur.FrobeniusDescent ThakurGauss
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local notation "R" => Coefficient one hd
local notation "t" => theta one hd
local notation "ι" => incl one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x+y) := ⟨add_comm⟩

local notation "xx" => CarlitzSubspace.X (K:=K)
local notation "xp" => BinaryFactors.xpower one hd
include one hd size

/-- Clearing the diagonal cutoff's rational coefficients gives three
explicit binary monomials valid at every finite degree. -/
theorem AffineWeak.cleared_cutoff {P : Word} {v : Nat} (dy : ∃j,v=2^j)
    (aff : AffineWeak one hd A size P 1 v) (n : Nat) :
    (1+xx v)*Thakur.Weak.inclusive A n P=
      (1+xx (2*v-1))*Thakur.Weak.inclusive A n [v]+(xx v+xx (2*v-1))*powerSum A n v := by
  obtain ⟨j,hj⟩:=dy
  have pv : 0<v:=hj ▸ Nat.pow_pos (by decide)
  obtain ⟨l,m,comp,rep,unit⟩:=aff.singleton_decomposition one hd A size pv ⟨j,hj⟩
  let T:=powK t v
  let U:=xp v
  let H:=xp (2*v-1)
  have tu : T*U=1:=theta_exponents one hd v
  have ht : t*(U*U)=H:=by
    change t*(xp v*xp v)=xp (2*v-1)
    rw [←BinaryFactors.x_add,show v+v=1+(2*v-1) by omega,BinaryFactors.x_add,←mul_assoc]
    change (t*(ι).cast (xx 1))*_=_
    rw [theta_x,one_mul]
  have uv : powK (1+t) v=1+T:=by
    have fr:=prime_frobenius one hd A prime_two (f:=1) (by simpa using size)
    have pp:=(CarlitzPellarin.frobMap fr j).add 1 t
    simpa only [T,hj,CarlitzPellarin.frobMap,iterate_power,pow_one_base] using pp
  have eq : (1+m*T)*(1+T)=1+t:=by
    have splitv : powK (1+t) v=powK (1+t) (v-1)*(1+t):=calc
      _ = powK (1+t) ((v-1)+1) := by congr 1;omega
      _ = _ := mul_comm _ _
    rw [←uv,splitv,←mul_assoc,unit,one_mul]
  have e1 : (1+m*T)*U=U+m:=by rw [add_mul,one_mul,mul_assoc,tu,mul_one]
  have e2 : (1+T)*U=U+1:=by rw [add_mul,one_mul,tu]
  have mul2 : (U+m)*(U+1)=U*U+H:=by
    rw [←e1,←e2,show (1+m*T)*U*((1+T)*U)=((1+m*T)*(1+T))*(U*U) by ac_rfl,eq,add_mul,one_mul,ht]
  have mm : (1+U)*m=U+H:=by
    calc
      _ = ((U+m)*(U+1))+(U*U+U) := by
        simp only [add_mul,mul_add,mul_one,one_mul]
        symm
        calc
          _ = (m+U*m)+((U*U+U*U)+(U+U)) := by ac_rfl
          _ = _ := by simp only [BinaryPlace.char_two one hd A size,add_zero]
      _ = _ := by rw [mul2];calc
                    _ = (U+H)+(U*U+U*U) := by ac_rfl
                    _ = _ := by rw [BinaryPlace.char_two one hd A size,add_zero]
  have ll : (1+U)*l=1+H:=by
    have el : l=1+m:=by rw [←comp,add_assoc,BinaryPlace.char_two one hd A size,add_zero]
    rw [el,mul_add,mul_one,mm]
    calc
      _ = (1+H)+(U+U) := by ac_rfl
      _ = _ := by rw [BinaryPlace.char_two one hd A size,add_zero]
  apply embed_injective one hd
  change (ι).cast _=(ι).cast _
  simp only [ScalarMap.mul,ScalarMap.add,ScalarMap.one]
  change (1+U)*(ι).cast _=(1+H)*(ι).cast _+(U+H)*(ι).cast _
  rw [rep,mul_add,←mul_assoc,←mul_assoc,ll,mm]

end MZV.ThakurVisibility.BinaryShape
