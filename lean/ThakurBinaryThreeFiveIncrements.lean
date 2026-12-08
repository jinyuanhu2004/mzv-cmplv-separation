import ThakurBinaryWeakCollapse
import ThakurBinaryThreeFiveAlgebra

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage
open CarlitzPellarin CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace ValueAlgebra Joint
variable {S : Type u} [CutoffRing S]
private local instance : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : S=>x+y) := ⟨add_assoc⟩
private local instance : Std.Commutative (fun x y : S=>x+y) := ⟨add_comm⟩

private theorem square_add (ch : ∀x:S,x+x=0) (a b : S) : (a+b)*(a+b)=a*a+b*b := by
  simp only [add_mul,mul_add]
  calc
    _ = (a*a+b*b)+(a*b+a*b) := by ac_rfl
    _ = _ := by rw [ch,add_zero]

private theorem entry_five {q : Nat} (size:q=2) (N : Nodes S q) (y:S) (ch:∀x:S,x+x=0) :
    interpolator N y 4=1+g N y 1+g N y 1*g N y 1+g N y 2 := by
  subst q
  have h0 : g N y 0=1:=by simp [g,invD,numerator,one_mul]
  have i0 : interpolator N y 0=1:=by rw [interpolator];rfl
  have i1 : interpolator N y 1=1:=by rw [interpolator];simp [degreeSum,h0,i0,one_mul,add_zero,zero_add]
  have i2 : interpolator N y 2=1+g N y 1:=by rw [interpolator];simp [degreeSum,h0,i0,i1,one_mul,mul_one,add_zero,zero_add]
  have i3 : interpolator N y 3=1:=by
    rw [interpolator]
    simp [degreeSum,h0,i0,i1,i2,one_mul,mul_one,add_zero,zero_add,add_assoc,ch]
  rw [interpolator]
  simp [degreeSum,h0,i0,i1,i2,i3,one_mul,mul_one,add_zero,zero_add,mul_add,add_assoc]

private theorem five_cleared {q : Nat} (size:q=2) (N : Nodes S q) (y:S) (ch:∀x:S,x+x=0) :
    let t:=N.t; let E:=t*t+t; let H:=E+1; let B:=t*t*(H*H)+t*(E*E); let Y:=powK y 2
    ((powK t 4+t)*(E*E))*interpolator N y 4=(t+Y)*(B+Y*Y) := by
  subst q
  let t:=N.t
  let E:=t*t+t
  let F:=powK t 4+t
  let Y:=powK y 2
  let U:=t*t+Y
  let V:=powK t 4+Y
  let i:=N.inv 0
  let j:=N.inv 1
  have ns (x:S) : -x=x:=(neg_unique (ch x)).symm
  have f2 (x:S) : powK x 2=x*x:=by simp [powK,mul_one]
  have f4 (x:S) : powK x 4=x*x*(x*x):=by simp only [powK,mul_one];ac_rfl
  have u0 : E*i=1:=by simpa only [bracket,iterate,powK,sub_eq_add_neg,mul_one,ns] using N.unit 0
  have u1 : F*j=1:=by simpa only [F,t,j,bracket,iterate,f4,f2,sub_eq_add_neg,ns] using N.unit 1
  have a : g N y 1=i*U:=by simp only [g,invD,pow_one_base,numerator,iterate,f2,ns,sub_eq_add_neg,mul_one,U,t,Y,i]
  have b : g N y 2=(j*(i*i))*(V*(U*U)):=by
    simp only [g,invD,numerator,pow_one_base,iterate,f2,f4,ns,sub_eq_add_neg,mul_one,U,V,t,Y,i,j]
  change (F*(E*E))*interpolator N y 4 = _
  rw [entry_five rfl N y ch,a,b]
  calc
    _ = F*(E*E)+(F*(E*i))*(E*U)+(F*((E*i)*(E*i)))*(U*U)+
        ((F*j)*((E*i)*(E*i)))*(V*(U*U)) := by simp only [mul_add,mul_one];ac_rfl
    _ = F*(E*E)+F*(E*U)+F*(U*U)+V*(U*U) := by rw [u0,u1];simp only [mul_one,one_mul]
    _ = _ := by
      let T:=t+Y
      have eu : E+U=T:=by
        change (t*t+t)+(t*t+Y)=t+Y
        rw [show (t*t+t)+(t*t+Y)=(t*t+t*t)+(t+Y) by ac_rfl,ch,zero_add]
      have fv : F+V=T:=by
        change (powK t 4+t)+(powK t 4+Y)=t+Y
        rw [show (powK t 4+t)+(powK t 4+Y)=(powK t 4+powK t 4)+(t+Y) by ac_rfl,ch,zero_add]
      have fe : F=E*E+E:=by
        change powK t 4+t=(t*t+t)*(t*t+t)+(t*t+t)
        rw [square_add ch,f4,show t*t*(t*t)+t*t+(t*t+t) = (t*t*(t*t)+t)+(t*t+t*t) by ac_rfl,ch,add_zero]
      have hh : (E+1)*(E+1)=E*E+1:=by rw [square_add ch,mul_one]
      have beta : F*E+powK t 4=t*t*((E+1)*(E+1))+t*(E*E):=by
        rw [hh,mul_add (t*t) (E*E) 1,mul_one,fe,add_mul (E*E) E E]
        have ee : E*E=powK t 4+t*t:=by dsimp only [E];rw [square_add ch,f4]
        calc
          _ = E*(E*E)+(E*E+powK t 4) := by ac_rfl
          _ = E*(E*E)+t*t := by apply congrArg (E*(E*E)+·);rw [ee,show powK t 4+t*t+powK t 4=t*t+(powK t 4+powK t 4) by ac_rfl,ch,add_zero]
          _ = _ := by change (t*t+t)*(E*E)+t*t=_;rw [add_mul];ac_rfl
      calc
        _ = (F*E)*(E+U)+(F+V)*(U*U) := by simp only [mul_add,add_mul];ac_rfl
        _ = T*(F*E+U*U) := by rw [eu,fv,mul_add T (F*E) (U*U)];ac_rfl
        _ = _ := by
          change T*(F*E+(t*t+Y)*(t*t+Y))=T*((t*t*((E+1)*(E+1))+t*(E*E))+Y*Y)
          rw [square_add ch,←f4,←add_assoc,beta]

private theorem small_heads {q : Nat} (size:q=2) (N : Nodes S q) (n : Nat) (ch:∀x:S,x+x=0) :
    let t:=N.t; let y:=iterate q t n; let E:=t*t+t; let F:=powK t 4+t
    E*standardHead N 2 n=t+powK y 2 ∧
      (F*E)*standardHead N 3 n=(t+powK y 2)*(t+powK y 4) := by
  subst q
  let t:=N.t
  let y:=iterate 2 t n
  have ns (x:S) : -x=x:=(neg_unique (ch x)).symm
  have f2 (x:S) : powK x 2=x*x:=by simp [powK,mul_one]
  have f4 (x:S) : powK x 4=x*x*(x*x):=by simp only [powK,mul_one];ac_rfl
  have h1 : ell N 1=t*t+t:=by simp only [ell,bracket,iterate,f2,ns,sub_eq_add_neg,mul_one,t]
  have h2 : ell N 2=(powK t 4+t)*(t*t+t):=by simp only [ell,bracket,iterate,f4,f2,ns,sub_eq_add_neg,mul_one,t]
  have step (k : Nat) : ell N (k+1)=(t+powK (iterate 2 t k) 2)*ell N k:=by
    simp only [ell,bracket,iterate,ns,sub_eq_add_neg,t];rw [add_comm]
  have shift (k : Nat) : ell N k*standardHead N (k+1) n=ell N (n+k)*invL N n:=by
    rw [standardHead,←mul_assoc,product_ell,Nat.add_comm k n]
  constructor
  · rw [←h1,shift 1,step n,mul_assoc,unit_ell,mul_one]
  · rw [←h2,shift 2,step (n+1),step n,iterate,f2 (powK y 2),f2 y,←f4 y]
    change ((t+powK y 4)*((t+y*y)*ell N n))*invL N n=_
    rw [show ((t+powK y 4)*((t+y*y)*ell N n))*invL N n=
      ((t+y*y)*(t+powK y 4))*(ell N n*invL N n) by ac_rfl,unit_ell,mul_one]

variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

/-- The cleared numerator of each weight-eight increment, before taking limits. -/
theorem three_five_increments (size:A.elems.length=2) (n : Nat) :
    let hq:1<A.elems.length:=by omega
    let t:=theta one hd; let L:=ell (nodes one hd hq) n; let I:=incl one hd
    let y:=iterate A.elems.length t n; let z:=powK y 4
    let E:=t*t+t; let H:=E+1; let B:=t*t*(H*H)+t*(E*E)
    let K0:=powK (powK t 4+t) 2*powK E 3
    K0*(powK L 8*I.cast (powerSum A n 5*Weak.inclusive A n [3]))=(t*t+z)*(B+z)*(t+z) ∧
    powK E 4*(powK L 8*I.cast (powerSum A n 4*Weak.inclusive A n [4]))=(t*t+z)*(t*t+z) := by
  let hq:1<A.elems.length:=by omega
  let sz:A.elems.length=2^1:=by simpa using size
  let N:=nodes one hd hq
  let L:=ell N n
  let I:=incl one hd
  let t:=theta one hd
  let y:=iterate A.elems.length t n
  let z:=powK y 4
  let Y:=powK y 2
  let E:=t*t+t
  let F:=powK t 4+t
  let B:=t*t*((E+1)*(E+1))+t*(E*E)
  let ch:=BinaryPlace.char_two one hd A size
  have hsum (k s:Nat) (hs:A.elems.length^(k+1)-1=s) :
      powK L s*I.cast (Weak.inclusive A n [s])=standardHead N (k+2) n:=by
    rw [weak_singleton_cutoff,←hs]
    exact inclusive_special_head one hd A prime_two sz hq k n
  have heads:=small_heads size N n ch
  have inc1 : E*(L*I.cast (Weak.inclusive A n [1]))=t+Y:=by
    have h:=hsum 0 1 (by rw [size])
    rw [show powK L 1=L by simp only [powK,mul_one]] at h
    exact (congrArg (E*·) h).trans heads.1
  have inc3 : (F*E)*(powK L 3*I.cast (Weak.inclusive A n [3]))=(t+Y)*(t+z):=
    (congrArg ((F*E)*·) (hsum 1 3 (by rw [size]))).trans heads.2
  have five : (F*(E*E))*(powK L 5*I.cast (powerSum A n 5))=(t+Y)*(B+Y*Y):=by
    have fo:=five_cleared size N y ch
    rw [←actual_interpolation one hd A prime_two sz hq n 4];exact fo
  have four : powK L 4*I.cast (powerSum A n 4)=1:=by
    have pu:=pure_head one hd A prime_two sz hq (B:=4) ⟨2,rfl⟩ n
    rw [show A.elems.length*4-4=4 by omega] at pu;exact pu
  have f2 (x:R) : powK x 2=x*x:=by simp only [powK,mul_one]
  have f4 (x:R) : powK x 4=(x*x)*(x*x):=by simp only [powK,mul_one];ac_rfl
  have yz : z=Y*Y:=by dsimp only [z,Y];rw [f4,f2]
  have sq : (t+Y)*(t+Y)=t*t+z:=by rw [square_add ch,yz]
  constructor
  · change (powK F 2*powK E 3)*(powK L 8*I.cast _)=_
    rw [I.mul]
    calc
      _ = ((F*(E*E))*(powK L 5*I.cast (powerSum A n 5)))*
          ((F*E)*(powK L 3*I.cast (Weak.inclusive A n [3]))) := by
        rw [show powK L 8=powK L 5*powK L 3 from FieldMoments.pow_add L 5 3]
        simp only [powK,mul_one];ac_rfl
      _ = _ := by
        rw [five,inc3,←yz]
        change ((t+Y)*(B+z))*((t+Y)*(t+z))=(t*t+z)*(B+z)*(t+z)
        rw [←sq];ac_rfl
  · have fr:=Thakur.FrobeniusDescent.inclusive_frobenius A one hd prime_two sz [1] n 2
    change Weak.inclusive A n [4]=powK (Weak.inclusive A n [1]) 4 at fr
    have inc4 : powK (E*(L*I.cast (Weak.inclusive A n [1]))) 4=powK (t+Y) 4:=congrArg (powK · 4) inc1
    change powK E 4*(powK L 8*I.cast _)=_
    rw [I.mul,fr,I.pow]
    calc
      _ = (powK L 4*I.cast (powerSum A n 4))*powK (E*(L*I.cast (Weak.inclusive A n [1]))) 4 := by
        rw [show powK L 8=powK L 4*powK L 4 from FieldMoments.pow_add L 4 4,pow_mul E (L*I.cast (Weak.inclusive A n [1])) 4,pow_mul L (I.cast (Weak.inclusive A n [1])) 4]
        let u:=powK L 4;let v:=I.cast (powerSum A n 4);let x:=powK E 4;let r:=powK (I.cast (Weak.inclusive A n [1])) 4
        change x*((u*u)*(v*r))=(u*v)*(x*(u*r));ac_rfl
      _ = _ := by rw [four,one_mul,inc4,f4,sq]

end MZV.ThakurVisibility.BinaryShape
