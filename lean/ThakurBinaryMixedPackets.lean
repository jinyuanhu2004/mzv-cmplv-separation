import ThakurBinaryPrefixDifferences

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "xp" => BinaryFactors.xpower one dom
local notation "I" => incl one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

theorem triple_difference (A : Alphabet K) (size : A.elems.length=2) (a a' b b' c c' : R) :
    a'*b'*c'+a*b*c=(a'+a)*b*c+a'*(b'+b)*c+a'*b'*(c'+c) := by
  let x:=a'*b*c;let y:=a'*b'*c
  have z:(x+x)+(y+y)=0:=by rw [char_two one dom A size,char_two one dom A size,add_zero]
  calc _=_+((x+x)+(y+y)) := (show _+((x+x)+(y+y))=_ by rw [z,add_zero]).symm
       _=_ := by dsimp only [x,y];simp only [mul_add,add_mul];ac_rfl

private theorem shift_sum (g : Nat→R) (n : Nat) : degreeSum g (n+1)=g 0+degreeSum (fun i=>g (i+1)) n := by
  induction n with
  | zero=>simp [degreeSum,add_zero,zero_add]
  | succ n ih=>change degreeSum g (n+1)+_=g 0+(_+_);rw [ih,add_assoc]

/-- Extract the two surviving pairs from a genuine mixed binary cutoff. Its
weak prefix may have any depth, provided its leading variation is known. -/
theorem mixed_packet (A : Alphabet K) (size : A.elems.length=2) (P : Word) (s b c r u w L δ : Nat) (σ : Int)
    (pp : Positive P) (sp : 0<s) (bp : 0<b) (cp : 0<c) (up : 0<u) (wt:w=P.sum+b+c)
    (precB:L≤b) (precC:L≤c)
    (pu : ∀i,FractionOrder dom (prefixFactor one dom A P i) 0)
    (pj : ∀i,Lower one dom (prefixFactor one dom A P i-1) L)
    (pd : ∀i,0<i→Lower one dom
      (powK θ (i*w)*(prefixFactor one dom A P i+prefixFactor one dom A P (i-1))+
        signedPower one dom (adjusted s w i+σ)*(incl one dom).cast (normalizedSum one dom A s i))
      (adjusted s w u+σ+L))
    (cs : adjusted c w (r+1)=adjusted c w r+δ)
    (ca : ∀j,j≠r→j≠r+1→adjusted c w r+L≤adjusted c w j)
    (ss : adjusted s w (u+1)=adjusted s w u+δ)
    (sa : ∀j,j≠u→j≠u+1→adjusted s w u+L≤adjusted s w j)
    (head : ∀j,0<j→adjusted c w r+L≤(b:Int)+adjusted b w j)
    (pre : Weak.PrefixPeriods A P) (mix : Weak.MixedPeriod A P b [c]) :
    let T:=fun a n=>(incl one dom).cast (normalizedSum one dom A a n)
    let Mc:=fun j=>signedPower one dom (adjusted c w j-w)*T c j
    let Ms:=fun j=>signedPower one dom (adjusted s w j+σ)*T s j
    Lower one dom ((Mc r+Mc (r+1))+(Ms u+Ms (u+1))) (min (adjusted c w r-w) (adjusted s w u+σ)+L) := by
  let H:=prefixFactor one dom A P;let T:=normalizedDegree one dom A b;let V:=finite one dom A c
  let f:=fun j=>powK θ ((j+1)*w)
  let X:=fun j=>f j*((T (j+1)+T j)*V j*H j)
  let Y:=fun j=>f j*(T (j+1)*degree one dom A c j*H j)
  let Z:=fun j=>f j*(T (j+1)*V (j+1)*(H (j+1)+H j))
  let B:=fun j=>T (j+1)*H j;let C:=fun j=>T (j+1)*V (j+1)
  let norm:=fun a j=>(incl one dom).cast (normalizedSum one dom A a j)
  let Mc:=fun j=>signedPower one dom (adjusted c w j-w)*norm c j
  let Ms:=fun j=>signedPower one dom (adjusted s w j+σ)*norm s j
  let E:=adjusted c w r-w;let F:=adjusted s w u+σ;let G:=min E F
  have gle:G≤E:=Int.min_le_left ..;have glf:G≤F:=Int.min_le_right ..
  let g:=fun i=>powK θ (i*w)*firstDiff one dom (window one dom A P b c) i
  have z0:g 0=0:=by change powK θ (0*w)*(T 0*V 0*H 0)=0;rw [show V 0=0 from (incl one dom).zero,mul_zero,zero_mul,mul_zero]
  have split (j : Nat) : g (j+1)=(X j+Y j)+Z j:=by
    change f j*((T (j+1)*V (j+1)*H (j+1))+(T j*V j*H j))=_
    have inc:V (j+1)+V j=degree one dom A c j:=by
      change finite one dom A c (j+1)+finite one dom A c j=_
      rw [finite_succ,add_comm (finite one dom A c j),add_assoc,char_two one dom A size,add_zero]
    rw [triple_difference one dom A size,inc,mul_add,mul_add]
  obtain ⟨v,dec⟩:=mixed_finite_part one dom A size P b c pp bp cp pre mix
  obtain ⟨n,large,hi⟩:=late_rank w (r+u+2) v (G+L)
  have h:=dec n
  rw [←wt] at h
  change Lower one dom (degreeSum g (n+1)) _ at h
  rw [shift_sum,z0,zero_add] at h;simp only [split,ds_add] at h
  have zt (a j : Nat) (ap:0<a) : ((degreeOrder A one dom a j:Int)-((j+1)*w:Nat))=adjusted a w j-w:=by
    rw [binary_cost A one dom size ap,adjusted,Nat.succ_mul j w];omega
  have xlow : Lower one dom (degreeSum X n) (G+L):=by
    apply lower_sum one dom;intro j _
    cases j with
    | zero=>left;dsimp only [X];rw [show V 0=0 from (incl one dom).zero,mul_zero,zero_mul,mul_zero]
    | succ j=>
      have v1:=fracOrder_mul one dom (fracOrder_mul one dom (normalized_increment_order one dom A size b (j+1) bp)
        (unit_finite one dom A c (j+1) cp (by omega))) (pu (j+1))
      have val:=fracOrder_mul one dom (theta_power_order one dom ((j+1+1)*w)) v1
      apply Or.inr;refine ⟨_,val,?_⟩
      have q:=zt b (j+1) bp;have p:=head (j+1) (by omega);change G≤adjusted c w r-w at gle;omega
  have co (j : Nat) : FractionOrder dom (C j) 0:=fracOrder_mul one dom (normalized_unit one dom A b (j+1) bp) (unit_finite one dom A c (j+1) cp (by omega))
  have cClose (j : Nat) : Lower one dom (C j-1) L:=unit_product one dom A size
    (norm_near_one one dom A size b _ L bp precB)
    (finite_near_one one dom A size c j L cp (by have h:=after_step c 0;change c<after c 1 at h;omega))
    (normalized_unit one dom A b (j+1) bp)
  have yy (j : Nat) : Y j=Mc j*B j:=by
    change f j*(T (j+1)*degree one dom A c j*H j)=_
    rw [show f j*(T (j+1)*degree one dom A c j*H j)=(powK θ ((j+1)*w)*degree one dom A c j)*B j by dsimp[B,f];ac_rfl,
      weighted_degree one dom A cp,zt c j cp]
  have tw:=two_terms one dom A size (fun j=>adjusted c w j-w) (norm c) B r n L δ (by omega)
    (by dsimp only;rw [cs];omega) (fun j jr jn=>by dsimp only;have h:=ca j jr jn;omega)
    (norm_order one dom A cp) (fun j=>fracOrder_mul one dom (normalized_unit one dom A b (j+1) bp) (pu j))
    (fun j=>unit_product one dom A size (norm_near_one one dom A size b _ L bp precB) (pj j) (normalized_unit one dom A b (j+1) bp))
  have ysum:degreeSum Y n=degreeSum (fun j=>Mc j*B j) n:=congrArg (fun a:Nat→R=>degreeSum a n) (funext yy)
  change Lower one dom (degreeSum (fun j=>Mc j*B j) n+(Mc r+Mc (r+1))) (E+L) at tw;rw [←ysum] at tw
  have ue:u-1+1=u:=by omega
  have sw:=two_terms one dom A size (fun j=>adjusted s w (j+1)+σ) (fun j=>norm s (j+1)) C (u-1) n L δ (by omega)
    (by dsimp only;rw [ue,ss];omega) (fun j a b=>by dsimp only;rw [ue];have:=sa (j+1) (by omega) (by omega);omega)
    (fun j=>norm_order one dom A sp (j+1)) co cClose
  simp only [ue] at sw
  change Lower one dom (degreeSum (fun j=>Ms (j+1)*C j) n+(Ms u+Ms (u+1))) (F+L) at sw
  have diff:Lower one dom (degreeSum Z n+degreeSum (fun j=>Ms (j+1)*C j) n) (F+L):=by
    rw [←ds_add];apply lower_sum one dom;intro j _
    have raw:=pd (j+1) (by omega)
    have both:=raw.mul one dom (exact_lower one dom (co j))
    rw [Int.add_zero] at both
    change Lower one dom ((f j*(H (j+1)+H j)+Ms (j+1))*C j) (F+L) at both
    rw [add_mul] at both
    have order:f j*(H (j+1)+H j)*C j=Z j:=by dsimp [C,Z];ac_rfl
    rwa [order] at both
  have dropped:=diff.add one dom sw
  have reduce (x y z:R) : (x+y)+(y+z)=x+z:=by rw [add_assoc,←add_assoc y y,char_two one dom A size,zero_add]
  rw [reduce] at dropped
  have observed:=h.mono one dom (Int.le_of_lt hi)
  rw [add_assoc] at observed
  have finish:=remove_sum one dom size observed xlow
  have pairs:=nearby_sum one dom size (tw.mono one dom (by omega : G+L≤E+L)) (dropped.mono one dom (by omega : G+L≤F+L))
  exact remove_sum one dom size pairs finish

end MZV.ThakurVisibility.BinaryPlace
