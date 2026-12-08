import ThakurBinaryWeakPrimeFactor
import ThakurBinaryThreeFiveIncrements

namespace MZV.ThakurGauss.BinaryFive
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical CarlitzCutoffInterpolation ValueAlgebra
open ThakurVisibility.BinaryPrime
variable {S : Type u} [CutoffRing S]
private local instance : Std.Associative (fun a b:S=>a+b):=⟨add_assoc⟩
private local instance : Std.Commutative (fun a b:S=>a+b):=⟨add_comm⟩
private local instance : Std.Associative (fun a b:S=>a*b):=⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b:S=>a*b):=⟨mul_comm⟩

private theorem cutoff_five (ch:(1:S)+1=0) (N:Nodes S 2) (y:S):
    let u:=g N y 1;let v:=g N y 2
    cutoffCoeff N y 5=powK u 5+v*powK u 2:=by
  let u:=g N y 1;let v:=g N y 2
  have neg (x:S):-x=x:=(neg_unique (twice ch x)).symm
  have g0:cutoffCoeff N y 0=1:=by rw [cutoffCoeff];rfl
  have g1:cutoffCoeff N y 1=u:=by rw [cutoffCoeff];simp [degreeSum,g0,neg,zero_add,add_zero,mul_one,u]
  have g2:cutoffCoeff N y 2=powK u 2:=by rw [cutoffCoeff];simp [degreeSum,g1,neg,zero_add,add_zero,powK,mul_one,u]
  have g3:cutoffCoeff N y 3=powK u 3+v:=by rw [cutoffCoeff];simp [degreeSum,g2,g0,neg,zero_add,add_zero,powK,mul_one,u,v]
  have g4:cutoffCoeff N y 4=powK u 4:=by
    rw [cutoffCoeff];simp [degreeSum,g3,g1,neg,zero_add,add_zero,mul_add]
    change u*powK u 3+u*v+v*u=_
    rw [mul_comm v u,add_assoc,twice ch,add_zero];rfl
  rw [cutoffCoeff];simp [degreeSum,g4,g2,neg,zero_add,add_zero,powK,u,v]

private theorem head_three (N:Nodes S 2) (y:S):interpolator N y 2=1+g N y 1:=by
  have h0:interpolator N y 0=1:=by rw [interpolator];rfl
  have h1:interpolator N y 1=1:=by rw [interpolator];simp [degreeSum,g_zero,h0,zero_add,add_zero,one_mul]
  rw [interpolator];simp [degreeSum,g_zero,h0,h1,zero_add,add_zero,mul_one]

/-- The forcing of the strict double (3,5) in its translated coordinate
z=(t+y)^2. Here both denominators are the chosen inverse brackets. -/
theorem forcing (ch:(1:S)+1=0) (N:Nodes S 2) (y:S):
    let t:=N.t;let d:=powK t 2+t;let z:=powK (t+y) 2
    let k:=powK (N.inv 0) 4*N.inv 1
    interpolator N y 2*cutoffCoeff N y 5=k*(powK z 4*powK (z+d) 2):=by
  let t:=N.t;let d:=powK t 2+t;let z:=powK (t+y) 2;let i:=N.inv 0;let j:=N.inv 1
  have fr:=binary_frobenius ch
  have ns (x:S):-x=x:=(neg_unique (twice ch x)).symm
  have t2:iterate 2 t 1=powK t 2:=rfl
  have t4:iterate 2 t 2=powK (powK t 2) 2:=rfl
  have di:d*i=1:=by simpa only [d,i,t,bracket,iterate,sub_eq_add_neg,ns] using N.unit 0
  have dd:d*d+d=powK (powK t 2) 2+t:=by
    change d*d+d=_;rw [show d*d=powK d 2 by simp [powK,mul_one],show d=powK t 2+t from rfl,fr.add]
    rw [show powK (powK t 2) 2+powK t 2+(powK t 2+t)=powK (powK t 2) 2+(powK t 2+powK t 2)+t by ac_rfl,twice ch,add_zero]
  have dj:(d*d+d)*j=1:=by rw [dd];simpa only [j,t,bracket,iterate,sub_eq_add_neg,ns] using N.unit 1
  have ij:i=j*(d+1):=by
    calc i=i*((d*d+d)*j):=by rw [dj,mul_one]
         _=(d*i)*(j*(d+1)):=by rw [show d*d+d=d*(d+1) by rw [mul_add d d 1,mul_one]];ac_rfl
         _=_:=by rw [di,one_mul]
  have zz:z=powK t 2+powK y 2:=fr.add t y
  have val2:powK (powK t 2) 2+powK y 2=z+powK d 2:=by
    rw [zz,show d=powK t 2+t from rfl,fr.add]
    rw [show powK t 2+powK y 2+(powK (powK t 2) 2+powK t 2)=(powK (powK t 2) 2+powK y 2)+(powK t 2+powK t 2) by ac_rfl,twice ch,add_zero]
  have u:g N y 1=i*z:=by simp only [g,invD,numerator,iterate,sub_eq_add_neg,ns,pow_one_base,mul_one,i,zz,t]
  have v:g N y 2=(j*powK i 2)*((z+powK d 2)*powK z 2):=by
    rw [←val2,zz]
    simp only [g,invD,numerator,iterate,sub_eq_add_neg,ns,pow_one_base,mul_one,i,j,t]
  have cut:=cutoff_five ch N y
  dsimp only at cut
  rw [u,v] at cut
  have combine:i*z+j*(z+powK d 2)=j*d*(z+d):=by
    calc _=j*((d+1)*z+(z+powK d 2)):=by rw [ij, mul_add j ((d+1)*z) (z+powK d 2),mul_assoc]
         _=_:=by
           rw [add_mul,one_mul,show d*z+z+(z+powK d 2)=(d*z+powK d 2)+(z+z) by ac_rfl,twice ch,add_zero,
             show powK d 2=d*d by simp [powK,mul_one],←mul_add,mul_assoc]
  have h:cutoffCoeff N y 5=(powK i 4*powK z 4)*(j*d*(z+d)):=by
    rw [cut,←combine,pow_mul,pow_mul,mul_add];simp only [powK,mul_one];ac_rfl
  rw [head_three,u,h]
  have hd:1+i*z=i*(z+d):=by rw [mul_add,mul_comm i d,di,add_comm]
  rw [hd]
  change _=(powK i 4*j)*(powK z 4*powK (z+d) 2)
  calc _=(d*i)*((powK i 4*j)*(powK z 4*powK (z+d) 2)):=by simp only [powK,mul_one];ac_rfl
       _=_:=by rw [di,one_mul]

end MZV.ThakurGauss.BinaryFive
