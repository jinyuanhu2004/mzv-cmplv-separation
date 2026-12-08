import ThakurBinaryFiveForcing

namespace MZV.ThakurGauss.BinaryFive
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical CarlitzCutoffInterpolation ValueAlgebra
open ThakurVisibility.BinaryPrime
variable {S : Type u} [CutoffRing S]
private local instance : Std.Associative (fun a b:S=>a+b):=⟨add_assoc⟩
private local instance : Std.Commutative (fun a b:S=>a+b):=⟨add_comm⟩
private local instance : Std.Associative (fun a b:S=>a*b):=⟨mul_assoc⟩
private local instance : Std.Commutative (fun a b:S=>a*b):=⟨mul_comm⟩

def cofactor {q:Nat} (N:Nodes S q) (y:S):S:=
  let d:=powK N.t 2+N.t;let z:=powK (N.t+y) 2
  let A:=1+powK d 2;let C:=(A+powK d 4)*powK (N.inv 0) 8
  (powK (N.inv 0) 4*N.inv 1)*(A+powK z 2+C*powK z 4)

theorem map_cofactor {T:Type v} [CutoffRing T] (f:ScalarMap S T) {q:Nat} (N:Nodes S q) (y:S) :
    f.cast (cofactor N y)=cofactor (mapNodes f N) (f.cast y):=by
  simp only [cofactor,f.add,f.mul,f.pow,f.one,mapNodes]

private theorem gauge_identity (ch:(1:S)+1=0) (d z C:S) (ic:C*powK d 8=1+powK d 2+powK d 4):
    let f:=fun x:S=>1+powK d 2+powK x 2+C*powK x 4
    f (powK z 2+powK d 2)+powK z 4*f z=powK z 4*powK (z+d) 2:=by
  let A:=1+powK d 2;let z2:=powK z 2;let z4:=powK z 4;let z8:=powK z 8
  let d2:=powK d 2;let d4:=powK d 4;let d8:=powK d 8
  have fr:=binary_frobenius ch
  have q:powK (z2+d2) 2=z4+d4:=by rw [fr.add];change powK (powK z 2) 2+powK (powK d 2) 2=_;rw [pow_iters,pow_iters]
  have qq:powK (z2+d2) 4=z8+d8:=by rw [show (4:Nat)=2*2 from rfl,←pow_iters,q,fr.add];change powK (powK z 4) 2+powK (powK d 4) 2=_;rw [pow_iters,pow_iters]
  have zz:z4*z4=z8:=by change powK z 4*powK z 4=powK z 8;rw [←FieldMoments.pow_add]
  have e:z4*A=z4+z4*d2:=by dsimp only [A,d2];rw [mul_add,mul_one]
  have hi:C*d8=A+d4:=ic
  dsimp only
  change A+powK (z2+d2) 2+C*powK (z2+d2) 4+z4*(A+z2+C*z4)=z4*powK (z+d) 2
  rw [q,qq,fr.add,mul_add C z8 d8,hi,mul_add z4 (A+z2) (C*z4),mul_add z4 A z2,e,
    show z4*(C*z4)=C*z8 by rw [←zz];ac_rfl]
  change _=z4*(z2+d2)
  calc _=z4*(z2+d2)+((A+A)+(d4+d4)+(z4+z4)+(C*z8+(C*z8))):=by rw [mul_add z4 z2 d2];ac_rfl
       _=_:=by simp only [twice ch,add_zero]

/-- Explicit gauge, of ordinary degree eight, for the binary strict double (3,5). -/
theorem cofactor_step (ch:(1:S)+1=0) (N:Nodes S 2) (y:S):
    cofactor N (powK y 2)=powK (N.t-y) 8*cofactor N y+interpolator N y 2*cutoffCoeff N y 5:=by
  let t:=N.t;let d:=powK t 2+t;let z:=powK (t+y) 2
  let A:=1+powK d 2;let C:=(A+powK d 4)*powK (N.inv 0) 8;let k:=powK (N.inv 0) 4*N.inv 1
  let core:=fun x:S=>A+powK x 2+C*powK x 4
  have fr:=binary_frobenius ch
  have ns (x:S):-x=x:=(neg_unique (twice ch x)).symm
  have di:d*N.inv 0=1:=by simpa only [d,t,bracket,iterate,sub_eq_add_neg,ns] using N.unit 0
  have cu:C*powK d 8=A+powK d 4:=by
    dsimp only [C];rw [mul_assoc,←pow_mul,mul_comm (N.inv 0) d,di,pow_one_base,mul_one]
  have shift:powK (t+powK y 2) 2=powK z 2+powK d 2:=by
    change _=powK (powK (t+y) 2) 2+powK (powK t 2+t) 2
    simp only [fr.add]
    calc _=(powK t 2+powK (powK y 2) 2)+(powK (powK t 2) 2+powK (powK t 2) 2):=by rw [twice ch,add_zero]
         _=_:=by ac_rfl
  have eq:=gauge_identity ch d z C cu
  change core (powK z 2+powK d 2)+powK z 4*core z=powK z 4*powK (z+d) 2 at eq
  have flip:core (powK z 2+powK d 2)=powK z 4*core z+powK z 4*powK (z+d) 2:=by
    rw [←eq,add_comm (powK z 4*core z),add_assoc,twice ch,add_zero]
  have zp:powK (N.t-y) 8=powK z 4:=by change _=powK (powK (t+y) 2) 4;rw [pow_iters,sub_eq_add_neg,ns]
  rw [forcing ch,zp]
  change k*core (powK (t+powK y 2) 2)=powK z 4*(k*core z)+k*(powK z 4*powK (z+d) 2)
  rw [shift,flip,mul_add];congr 1;ac_rfl

theorem cofactor_at_node (ch:(1:S)+1=0) (N:Nodes S 2):
    cofactor N N.t=(powK (N.inv 0) 4*N.inv 1)*(1+powK (powK N.t 2+N.t) 2):=by
  simp only [cofactor,twice ch,pow_zero_base (by decide:0<2),pow_zero_base (by decide:0<4),mul_zero,add_zero]

end MZV.ThakurGauss.BinaryFive
