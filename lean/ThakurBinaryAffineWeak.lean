import ThakurBinaryWeakReplacements
import ThakurBinaryFiniteErrors

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage
open CarlitzPellarin CarlitzInterpolation CarlitzInterpolationAmbient CarlitzSubspace ValueAlgebra Joint WordCuts
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K) (A : Alphabet K) (size : A.elems.length=2)
local notation "R" => Coefficient one hd
local notation "t" => theta one hd
local notation "ι" => incl one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x*y) := ⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y : U=>x+y) := ⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y : U=>x+y) := ⟨add_comm⟩

noncomputable def weakHead (P : Word) (v n : Nat) : R :=
  powK (ell (nodes one hd (show 1<A.elems.length by omega)) n) v*(ι).cast (Thakur.Weak.inclusive A n P)

structure AffineWeak (P : Word) (D v : Nat) : Prop where
  model : ∃ α β : R,(∀n,weakHead one hd A size P v n=α*powK (iterate 2 t n) (2*v)+β) ∧
    β*powK (1+t) (2*v-D)=1

include one hd size
private theorem frob_add (j : Nat) (a b : R) :
    powK (a+b) (2^j)=powK a (2^j)+powK b (2^j) := by
  have F:=prime_frobenius one hd A prime_two (f:=1) (by simpa using size)
  simpa only [frobMap,iterate_power] using (frobMap F j).add a b

private theorem diff_eq (a b : R) : a-b=a+b := by
  rw [sub_eq_add_neg,BinaryPlace.neg_same one hd A size]

private theorem base_model : AffineWeak one hd A size [1] 1 1 := by
  let N:=nodes one hd (show 1<A.elems.length by omega)
  let u:=invL N 1
  have hpre (n : Nat) : weakHead one hd A size [1] 1 n=standardHead N 2 n:=by
    have h:=inclusive_special_head one hd A prime_two (f:=1) (by simpa using size) (by omega) 0 n
    have e : A.elems.length^(0+1)-1=1:=by simp [size]
    simpa only [weakHead,weak_singleton_cutoff,e] using h
  have un : (1+t)*(t*u)=1:=by
    have hu:=N.unit 0
    change (iterate A.elems.length t 1-t)*N.inv 0=1 at hu
    rw [show iterate A.elems.length t 1=powK t 2 by rw [size];rfl,diff_eq one hd A size] at hu
    change (1+t)*(t*((-(N.inv 0))*1))=1
    rw [BinaryPlace.neg_same one hd A size,mul_one,add_mul,one_mul,←mul_assoc,←add_mul,add_comm]
    simpa only [powK,mul_one] using hu
  refine ⟨u,t*u,?_,?_⟩
  · intro n
    rw [hpre]
    have node:=(specialPolynomial_node N 1 n).symm
    change standardHead N 2 n=product A.elems.length (powK (iterate A.elems.length t n) A.elems.length) t 1*u at node
    simp only [product,iterate,mul_one] at node
    rw [node,show powK (iterate A.elems.length t n) A.elems.length=powK (iterate 2 t n) 2 by rw [size],diff_eq one hd A size,add_mul,add_comm,mul_comm u]
  · change t*u*((1+t)*1)=1
    rw [mul_one,mul_comm];exact un

private theorem singleton_affine (b : Nat) : AffineWeak one hd A size [2^b] (2^b) (2^b) := by
  let D:=2^b
  let N:=nodes one hd (show 1<A.elems.length by omega)
  obtain ⟨α,β,rep,un⟩:=(base_model one hd A size).model
  have sz : A.elems.length=2^1:=by simpa using size
  refine ⟨powK α D,powK β D,?_,?_⟩
  · intro n
    have rr:=congrArg (fun x:R=>powK x D) (rep n)
    change powK (powK (ell N n) 1*(ι).cast (Thakur.Weak.inclusive A n [1])) D=
      powK (α*powK (iterate 2 t n) 2+β) D at rr
    rw [pow_mul,←(ι).pow,frob_add one hd A size,pow_mul,pow_iters] at rr
    have h:=inclusive_frobenius A one hd prime_two sz [1] n b
    simp only [List.map_cons,List.map_nil,Nat.mul_one] at h
    change powK (ell N n) D*(ι).cast (Thakur.Weak.inclusive A n [D])=_
    rw [h];simpa only [pow_iters,Nat.one_mul] using rr
  · change β*((1+t)*1)=1 at un
    rw [mul_one] at un
    change powK β D*powK (1+t) (2*D-D)=1
    rw [show 2*D-D=D by omega,←pow_mul,un,pow_one_base]


private theorem affine_identity (T Z a b : R) :
    (T+Z)*(a*Z+b)+((T*a+b)*Z+(1+T)*b)=a*(Z*Z)+b := by
  simp only [add_mul,mul_add,one_mul]
  calc
    _ = (a*(Z*Z)+b)+((T*(a*Z)+T*(a*Z))+((T*b+T*b)+(Z*b+Z*b))) := by ac_rfl
    _ = _ := by simp only [BinaryPlace.char_two one hd A size,add_zero]

private theorem head_initial (P : Word) (v : Nat) : weakHead one hd A size P v 0=1 := by
  simp only [weakHead,ell,pow_one_base,Thakur.Weak.inclusive_initial,ScalarMap.one,mul_one]

private theorem pure_snoc_step {P : Word} {v : Nat} (dy : ∃j,v=2^j) (n : Nat) :
    let y:=iterate 2 t (n+1)
    weakHead one hd A size (P++[v]) (2*v) (n+1)=
      powK (t+y) (2*v)*weakHead one hd A size (P++[v]) (2*v) n+weakHead one hd A size P v (n+1) := by
  let H:=(show 1<A.elems.length by omega)
  let N:=nodes one hd H
  let L:=ell N (n+1)
  let y:=iterate 2 t (n+1)
  have fac : L=(t+y)*ell N n:=by
    change (- (iterate A.elems.length t (n+1)-t))*ell N n=_
    rw [show iterate A.elems.length t (n+1)=y by dsimp[y];rw [size],BinaryPlace.neg_same one hd A size,diff_eq one hd A size,add_comm]
  have pure:=pure_head one hd A prime_two (f:=1) (by simpa using size) H dy (n+1)
  have ex : A.elems.length*v-v=v:=by rw [size];omega
  rw [ex] at pure
  change powK L v*(ι).cast (powerSum A (n+1) v)=1 at pure
  have cut : Thakur.Weak.inclusive A (n+1) (P++[v])=Thakur.Weak.inclusive A n (P++[v])+powerSum A (n+1) v*Thakur.Weak.inclusive A (n+1) P:=by
    simp only [Thakur.Weak.inclusive,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Thakur.Weak.descending]
    rfl
  change powK L (2*v)*(ι).cast _=_+_
  rw [cut,ScalarMap.add,mul_add,ScalarMap.mul]
  congr 1
  · rw [fac,pow_mul,mul_assoc];rfl
  · rw [show 2*v=v+v by omega,FieldMoments.pow_add]
    change _=powK L v*(ι).cast (Thakur.Weak.inclusive A (n+1) P)
    calc
      _ = (powK L v*(ι).cast (powerSum A (n+1) v))*(powK L v*(ι).cast (Thakur.Weak.inclusive A (n+1) P)) := by ac_rfl
      _ = _ := by rw [pure,one_mul]

/-- Appending the current dyadic weight preserves the two-term polynomial
in the Frobenius node and determines its constant coefficient. -/
theorem AffineWeak.double {D v : Nat} {P : Word} (dv : D≤v) (dy : ∃j,v=2^j)
    (model : AffineWeak one hd A size P D v) : AffineWeak one hd A size (P++[v]) D (2*v) := by
  obtain ⟨α,β,rep,ub⟩:=model.model
  obtain ⟨j,pv⟩:=dy
  let T:=powK t (2*v)
  have p2 : 2*v=2^(j+1):=by rw [pv,Nat.pow_succ']
  obtain ⟨_,u,_,un⟩:=(base_model one hd A size).model
  change u*((1+t)*1)=1 at un
  rw [mul_one] at un
  have cap (x : R) : powK (t+x) (2*v)=T+powK x (2*v):=by
    dsimp only [T];rw [p2,frob_add one hd A size]
  have ut : powK (1+t) (2*v)=1+T:=by dsimp only [T];rw [p2,frob_add one hd A size,pow_one_base]
  let U:=powK u (2*v)
  let B:=β*U
  let V:=powK ((ι).cast (CarlitzSubspace.X 1)) (2*v)
  let H:=(α+B)*V
  have tu : T*V=1:=by dsimp only [T,V];rw [←pow_mul,theta_x,pow_one_base]
  have inv : (1+T)*U=1:=by dsimp only [U];rw [←ut,←pow_mul,mul_comm,un,pow_one_base]
  have be : (1+T)*B=β:=by dsimp only [B];rw [show (1+T)*(β*U)=β*((1+T)*U) by ac_rfl,inv,mul_one]
  have ae : T*H+B=α:=by
    dsimp only [H]
    rw [show T*((α+B)*V)=(α+B)*(T*V) by ac_rfl,tu,mul_one,add_assoc,BinaryPlace.char_two one hd A size,add_zero]
  have id (Z : R) : (T+Z)*(H*Z+B)+(α*Z+β)=H*(Z*Z)+B:=by
    rw [←ae,←be];exact affine_identity one hd A size T Z H B
  refine ⟨H,B,?_,?_⟩
  · intro n
    induction n with
    | zero=>
      have eq:=id T
      rw [BinaryPlace.char_two one hd A size,zero_mul,zero_add] at eq
      have first:=rep 0
      change weakHead one hd A size P v 0=α*T+β at first
      rw [head_initial] at first ⊢
      rw [←first] at eq
      change 1=H*powK t (2*(2*v))+B
      rw [show 2*(2*v)=(2*v)+(2*v) by omega,FieldMoments.pow_add]
      exact eq
    | succ n ih=>
      let y:=iterate 2 t (n+1)
      let Z:=powK y (2*v)
      have yz : powK (iterate 2 t n) (2*(2*v))=Z:=(pow_iters (iterate 2 t n) 2 (2*v)).symm
      have zz : Z*Z=powK y (2*(2*v)):=by dsimp only [Z];rw [←FieldMoments.pow_add];congr 1;omega
      rw [pure_snoc_step one hd A size ⟨j,pv⟩ n,ih,rep,yz,cap]
      exact (id Z).trans (congrArg (fun z=>H*z+B) zz)
  · have exp : 2*(2*v)-D=2*v+(2*v-D):=by omega
    rw [exp,FieldMoments.pow_add,ut,←mul_assoc,mul_comm B,be,ub]

omit one hd size [CutoffRing K] in
private theorem geo_snoc (B d : Nat) : geometric 2 B (d+1)=geometric 2 B d++[2^(d+1)*B] := by
  induction d generalizing B with
  | zero=>simp [geometric]
  | succ d ih=>change B::geometric 2 (2*B) (d+1)=B::(geometric 2 (2*B) d++[2^(d+1+1)*B])
               rw [ih (2*B),Nat.pow_succ 2 (d+1),Nat.mul_assoc]

/-- All diagonal weak prefixes over a binary field have an affine normalized
cutoff. For the last weight v, its constant is exactly (1+theta)^(-(2v-D)). -/
theorem diagonal_affine (b d : Nat) :
    AffineWeak one hd A size ((2^b)::geometric 2 (2^b) d) (2^b) (2^(d+1)*2^b) := by
  let D:=2^b
  induction d with
  | zero=>
    have m:=(singleton_affine one hd A size b).double one hd A size (Nat.le_refl _) ⟨b,rfl⟩
    simpa only [geometric,Nat.pow_one] using m
  | succ d ih=>
    let v:=2^(d+1)*D
    have dv:D≤v:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have dy : v=2^(d+1+b):=(Nat.pow_add ..).symm
    have m:=ih.double one hd A size dv ⟨_,dy⟩
    rw [show geometric 2 (2^b) (d+1)=geometric 2 (2^b) d++[2^(d+1)*2^b] from geo_snoc (2^b) d]
    simpa only [List.cons_append,Nat.pow_succ' (m:=2) (n:=d+1),Nat.mul_assoc] using m

omit one hd size in
private theorem affine_cancel {U : Type w} [CutoffRing U] {l r a b : U} (inv : l*r=1) (eq : l*a=l*b) : a=b := by
  have h:=congrArg (r*·) eq
  simpa only [←mul_assoc,mul_comm r l,inv,one_mul] using h

/-- The diagonal cutoff and the singleton cutoff span the same affine line;
the second identity fixes the discrepancy coefficient at the finite prime. -/
theorem AffineWeak.singleton_decomposition {P : Word} {D v : Nat} (le : D≤v) (dy : ∃j,v=2^j)
    (aff : AffineWeak one hd A size P D v) :
    ∃ lam μ : R, lam+μ=1 ∧
      (∀n,(ι).cast (Thakur.Weak.inclusive A n P)=lam*(ι).cast (Thakur.Weak.inclusive A n [v])+μ*(ι).cast (powerSum A n v)) ∧
      (1+μ*powK t v)*powK (1+t) (v-D)=1 := by
  obtain ⟨j,rfl⟩:=dy
  let v:=2^j
  let V:=powK t v
  let U:=powK (1+t) v
  have uv : U=1+V:=by dsimp only [U,V,v];rw [frob_add one hd A size,pow_one_base]
  obtain ⟨α,β,rep,un⟩:=aff.model
  obtain ⟨a,b,S,su⟩:=(singleton_affine one hd A size j).model
  change b*powK (1+t) (2*v-v)=1 at su
  rw [show 2*v-v=v by omega] at su
  have su' : b*U=1:=su
  have sz : A.elems.length=2^1:=by simpa using size
  have VP : V*powK ((ι).cast (CarlitzSubspace.X 1)) v=1:=by dsimp only [V];rw [←pow_mul,theta_x,pow_one_base]
  have vu : V≠0:=by intro z;rw [z,zero_mul] at VP;exact (ThakurGauss.fracOrder_nonzero one hd (ThakurGauss.fracOrder_one one hd)) VP.symm
  have first:=rep 0
  have firstS:=S 0
  rw [head_initial] at first firstS
  let T:=powK t (2*v)
  change 1=α*T+β at first
  change 1=a*T+b at firstS
  have an : a≠0:=by
    intro z;rw [z,zero_mul,zero_add] at firstS
    rw [←firstS,one_mul,uv] at su'
    exact vu (by have e:=congrArg (fun x:R=> -(1:R)+x) su';simpa only [←add_assoc,left_neg,zero_add] using e)
  obtain ⟨ia,iaunit⟩:=inverse_exists one hd a an
  let l:=α*ia
  let μ:=1+l
  have la : l*a=α:=by dsimp only [l];rw [mul_assoc,mul_comm ia,iaunit,mul_one]
  have comp : l+μ=1:=by dsimp only [μ];rw [add_comm 1,←add_assoc,BinaryPlace.char_two one hd A size,zero_add]
  have rb : l*b+μ=β:=by
    have firstl:=congrArg (fun x:R=>l*x) firstS
    change l*1=l*(a*T+b) at firstl
    rw [mul_one,mul_add,←mul_assoc,la] at firstl
    have zb : l*b+μ=l*b+(1+(α*T+l*b)):=by change l*b+(1+l)=_;exact congrArg (fun z:R=>l*b+(1+z)) firstl
    rw [zb,first]
    calc
      _ = β+((α*T+α*T)+(l*b+l*b)) := by ac_rfl
      _ = _ := by simp only [BinaryPlace.char_two one hd A size,add_zero]
  have mval : 1+μ*V=β*U:=by
    calc
      _ = l*1+μ*(1+V) := by rw [mul_one,mul_add,mul_one,←add_assoc,comp]
      _ = (l*b+μ)*U := by rw [add_mul (l*b) μ U,mul_assoc l b U,su',uv]
      _ = _ := by rw [rb]
  refine ⟨l,μ,comp,?_,?_⟩
  · intro n
    let N:=nodes one hd (show 1<A.elems.length by omega)
    let L:=powK (ell N n) v
    have pure:=pure_head one hd A prime_two sz (by omega) (B:=v) ⟨j,rfl⟩ n
    rw [show A.elems.length*v-v=v by rw [size];omega] at pure
    change L*(ι).cast (powerSum A n v)=1 at pure
    have mult := unit_ell N n
    have inv : L*powK (invL N n) v=1:=by dsimp only [L];rw [←pow_mul,mult,pow_one_base]
    apply affine_cancel inv
    have e:=rep n
    have se:=S n
    change L*(ι).cast (Thakur.Weak.inclusive A n P)=_ at e
    change L*(ι).cast (Thakur.Weak.inclusive A n [v])=_ at se
    rw [e,mul_add,show L*(l*(ι).cast (Thakur.Weak.inclusive A n [v]))=l*(L*(ι).cast (Thakur.Weak.inclusive A n [v])) by ac_rfl,
      show L*(μ*(ι).cast (powerSum A n v))=μ*(L*(ι).cast (powerSum A n v)) by ac_rfl,se,pure,mul_one,mul_add,←mul_assoc,la,add_assoc,rb]
  · rw [mval,mul_assoc,←FieldMoments.pow_add]
    change β*powK (1+t) (v+(v-D))=1
    rw [show v+(v-D)=2*v-D by omega];exact un

end MZV.ThakurVisibility.BinaryShape
