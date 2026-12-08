import ThakurExceptionalComparison
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "I" => incl one hd
local notation "S" => Series K
local instance : CutoffRing R := ambientRing one hd

def doubleCoefficient (noncanonical:Bool) (B D v g:Nat) : S :=
  if noncanonical then exceptionalCoefficient B D v g else reciprocalGap (v-g)

structure DoubleJet (A:Alphabet K) (hq:1<A.elems.length) (B D g:Nat) (W:Word) (noncanonical:Bool) : Prop where
  nonempty : W≠[]
  scale : B=A.elems.length*D
  positive : 0<D ∧ 0<g ∧ g≤D
  firstWindow : noncanonical=true → g<D
  wordFormula : W=if noncanonical then [(A.elems.length-1)*D,A.elems.length*B-g-(A.elems.length-1)*D]
    else [B-g,(A.elems.length-1)*B]
  numerator : ∃P:Poly R,Represents one hd hq (A.elems.length*B-g) (fun n=>cutoff (powerSum A) n W) P ∧
    ChartBound one hd ((dilate (powK θ A.elems.length)).cast P.val) ((B:Int)-(A.elems.length*(A.elems.length*B-g):Nat)) ∧
    ∀a,((firstChart one hd).cast (headPoly one hd hq a*P)).coeff (A.elems.length*B)=(I).cast (doubleCoefficient noncanonical B D (A.elems.length*B) g)

theorem numerator_power (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (W:Word) (w i:Nat) (G:Poly R)
    (rep:Represents one hd hq w (fun n=>cutoff (powerSum A) n W) G) :
    Represents one hd hq (w*p^i) (fun n=>cutoff (powerSum A) n (W.map (p^i*·))) (powK G (p^i)):=by
  let q:=A.elems.length;let s:=p^i;let m:=q*w/(q-1)
  have le:s*m≤q*(w*s)/(q-1):=by
    apply (Nat.le_div_iff_mul_le (show 0<q-1 by omega)).2
    calc s*m*(q-1)=s*(m*(q-1)):=Nat.mul_assoc ..
         _≤s*(q*w):=Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
         _=q*(w*s):=by ac_rfl
  have val:(powK G s).val=powK G.val s:=Polynomial.incl.pow ..
  refine ⟨?_,?_,?_⟩
  · rw [val,←series_pow];intro n hn;exact Analytic.bounded_pow rep.1 s n (Nat.lt_of_le_of_lt le hn)
  · rw [val];exact (coefficients_closed one hd).pow rep.2.1 s
  · intro n;rw [ScalarMap.pow,rep.2.2 n];dsimp only;rw [FrobeniusDescent.cutoff_frobenius A one hd hp size,ScalarMap.pow,pow_mul,pow_iters]

theorem canonical_double_jet (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) {B g:Nat} (hg:∃i,g=p^i) (k:Nat) (bg:B=A.elems.length^(k+1)*g) :
    DoubleJet one hd A hq B (A.elems.length^k*g) g (word A.elems.length B g 1) false := by
  let q:=A.elems.length;let D:=q^k*g;let v:=q*B
  have pg:0<g:=by obtain ⟨i,hi⟩:=hg;rw [hi];exact Nat.pow_pos (by have:=hp.1;omega)
  have pd:0<D:=Nat.mul_pos (Nat.pow_pos (by omega)) pg
  have gd:g≤D:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have sc:B=q*D:=by rw [bg,Nat.pow_succ',Nat.mul_assoc]
  have db:D<B:=by rw [sc];simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hq pd
  have gb:g<B:=by omega
  have odd:q*B-B=(q-1)*B:=by rw [Nat.sub_mul,Nat.one_mul]
  obtain ⟨P,rep⟩:=canonical_numerator one hd A hp size hq hg k bg 1
  have ri:=canonical_first_bound one hd A hp size hq hg k bg gb 1 P rep
  have jet (a:Nat):=canonical_head_coefficient one hd A hp size hq hg k bg gb 1 a P rep
  have vq:B*q^1=v:=by rw [Nat.pow_one,Nat.mul_comm]
  have h:B≤v-B:=by
    have z:=Nat.mul_le_mul_right B (show 2≤q by omega);dsimp only [v];omega
  refine ⟨by simp [word],sc,⟨pd,pg,gd⟩,(fun h=>Bool.noConfusion h),?_,P,?_,?_,?_⟩
  · change [B-g,q*B-B]=[B-g,(q-1)*B];rw [odd]
  · rwa [vq] at rep
  · dsimp only at ri;rw [vq] at ri;apply chart_mono one hd ri;change (B:Int)-(q*(v-g):Nat)≤(v-B:Nat)-(q*(v-g):Nat);omega
  · intro a;have e:=jet a;dsimp only at e;rw [vq] at e
    change _=(I).cast (reciprocalGap (v-g))
    rw [e,show -powK (-1:K) 1=(1:K) from by rw [show powK (-1:K) 1= -1 from mul_one _,negneg],
      show Lift (1:K)=1 from constants.one,one_mul]

theorem exceptional_double_jet (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (i j:Nat) :
    let q:=A.elems.length;let g:=p^i;let D:=q^(j+1)*g;let B:=q^(j+2)*g
    DoubleJet one hd A hq B D g [(q-1)*D,q*B-g-(q-1)*D] true := by
  let q:=A.elems.length;let g:=p^i;let d:=q^(j+1);let Q:=q^(j+2);let a:=(q-1)*d;let v:=q*Q
  let w:=v-1;let D:=d*g;let B:=Q*g
  have pg:0<g:=Nat.pow_pos (by have:=hp.1;omega)
  have pd:0<d:=Nat.pow_pos (by omega)
  have big:1<d:=Nat.lt_of_lt_of_le hq (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q by omega) (show 1≤j+1 by omega))
  have gd:g<D:=by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right big pg
  have pb:0<D:=Nat.mul_pos pd pg
  have bQ:Q=q*d:=Nat.pow_succ' .. 
  have sc:B=q*D:=by dsimp only [B,D];rw [bQ,Nat.mul_assoc]
  have db:D<B:=by rw [sc];simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hq pb
  have es:(q-1)*D=a*g:=by dsimp only [D,a];rw [Nat.mul_assoc]
  have ws:w*g=q*B-g:=by dsimp only [w,v,B];rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
  have cs:(w-a)*g=q*B-g-(q-1)*D:=by rw [Nat.sub_mul,ws,es]
  let W:Word:=[(q-1)*D,q*B-g-(q-1)*D]
  have we:[a,w-a].map (g*·)=W:=by simp only [List.map_cons,List.map_nil];change [g*a,g*(w-a)]=[(q-1)*D,q*B-g-(q-1)*D];rw [Nat.mul_comm g a,Nat.mul_comm g (w-a),cs,es]
  obtain ⟨x,z,u,_,_,_,r0⟩:=exceptional_representation one hd A hp size hq (j+1)
  have rep':=numerator_power one hd A hp size hq [a,w-a] w i _ r0
  let P:=powK (powK (lin θ) w*(Polynomial.consts.cast (powK x (q-1)*z*u)*nodeCandidate q Q (j+2) 1 θ)) g
  have rep:Represents one hd hq (q*B-g) (fun n=>cutoff (powerSum A) n W) P:=by
    rw [←ws,←we];exact rep'
  have data:=scaled_exceptional_models one hd A hp size hq (j+1) i P rep'
  have cb:=data.1.2
  have tv:v*g=q*B:=by dsimp only [v,B];rw [Nat.mul_assoc]
  have gv:g<q*B:=by have h:=Nat.le_mul_of_pos_left B (show 0<q by omega);omega
  refine ⟨by simp,sc,⟨pb,pg,Nat.le_of_lt gd⟩,fun _=>gd,rfl,_,rep,?_,?_⟩
  · apply chart_mono one hd cb
    change (B:Int)-(q*(q*B-g):Nat)≤ -((q*((w-a)*g):Nat):Int)
    have ar:=exceptional_arithmetic hq (j+1);change _ ∧ _ ∧ a+(w-a)=w ∧ _ at ar
    have wit:a*g+(w-a)*g=w*g:=by rw [←Nat.add_mul,ar.2.2.1]
    have ne:B≤q*(a*g):=by rw [←es,sc];exact Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left _ (by omega))
    rw [←ws,←wit,Nat.mul_add];omega
  · intro k;apply exceptional_head_coefficient one hd A hp size hq k B D (q*B) g (by omega) gv (by omega) P
    have f:=data.2
    change ∃H:Poly R,P=powK (lin θ) (v*g)*H ∧
      ((powK θ g-powK θ (Q*g))*(powK θ g-powK θ (v*g)))*(Polynomial.evaluate θ).cast H=powK θ (Q*g)-powK θ (d*g) at f
    rwa [tv] at f

end MZV.ThakurGauss
