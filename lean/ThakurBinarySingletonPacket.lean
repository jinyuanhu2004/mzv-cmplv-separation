import ThakurBinaryJetComparison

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

private theorem sum_impulse (h : R) (k n : Nat) :
    degreeSum (fun j=>if j=k then h else 0) n=(if k<n then h else 0) := by
  induction n with
  | zero=>simp [degreeSum]
  | succ n ih=>rw [degreeSum,ih];by_cases eq:n=k
               · subst n;simp [zero_add]
               · by_cases lt:k<n <;> simp [eq,lt,show k<n+1 ↔ k<n by omega,add_zero]

private theorem ds_succ (g : Nat→R) (n : Nat) : degreeSum g (n+1)=g 0+degreeSum (fun i=>g (i+1)) n := by
  induction n with
  | zero=>simp [degreeSum,add_zero,zero_add]
  | succ n ih=>change degreeSum g (n+1)+_=g 0+(_+_);rw [ih,add_assoc]

/-- In a finite sum with two successive low ranks, replace both factors that
are units through precision L by one. All other ranks disappear at that precision. -/
theorem two_terms (A : Alphabet K) (size : A.elems.length=2) (z : Nat→Int) (V U : Nat→R)
    (r n L δ : Nat) (large : r+1<n) (step : z (r+1)=z r+δ)
    (away : ∀j,j≠r→j≠r+1→z r+L≤z j)
    (vord : ∀j,FractionOrder dom (V j) 0) (uord : ∀j,FractionOrder dom (U j) 0)
    (flat : ∀j,Lower one dom (U j-1) L) :
    let T:=fun j=>signedPower one dom (z j)*V j
    Lower one dom (degreeSum (fun j=>T j*U j) n+(T r+T (r+1))) (z r+L) := by
  let T:=fun j=>signedPower one dom (z j)*V j
  let a:=fun j=>if j=r then T r else 0
  let b:=fun j=>if j=r+1 then T (r+1) else 0
  have ord (j : Nat) : FractionOrder dom (T j) (z j):=by simpa only [Int.add_zero] using fracOrder_mul one dom (signed_order one dom _) (vord j)
  have localLow (j : Nat) : Lower one dom ((T j*U j)+(a j+b j)) (z r+L):=by
    by_cases x:j=r
    · subst j;simp only [a,b,if_pos rfl,if_neg (by omega : r≠r+1),add_zero]
      exact replace_jet one dom A size (ord r) (flat r)
    by_cases y:j=r+1
    · subst j;simp only [a,b,if_neg x,if_pos rfl,zero_add]
      exact (replace_jet one dom A size (ord _) (flat _)).mono one dom (by rw [step];omega)
    simp only [a,b,if_neg x,if_neg y,add_zero]
    exact Or.inr ⟨_,fracOrder_mul one dom (ord j) (uord j),by have:=away j x y;omega⟩
  have low:=lower_sum one dom (fun j=>(T j*U j)+(a j+b j)) n (fun j _=>localLow j)
  rw [ds_add,ds_add,show degreeSum a n= _ from sum_impulse one dom (T r) r n,show degreeSum b n= _ from sum_impulse one dom (T (r+1)) (r+1) n,if_pos (by omega : r<n),if_pos large] at low
  exact low

theorem singleton_window_bound (A : Alphabet K) (size : A.elems.length=2) (s b c : Nat)
    (sp : 0<s) (bp : 0<b) (cp : 0<c)
    (pre : Weak.PrefixPeriods A [s]) (mix : Weak.MixedPeriod A [s] b [c]) :
    let w:=s+b+c;let power:=fun j=>powK θ ((j+1)*w)
    ∃v:Int,∀n,Lower one dom
      ((degreeSum (fun j=>power j*headPart one dom A s b c j) n+
        degreeSum (fun j=>power j*tailPart one dom A s b c j) n)+
        degreeSum (fun j=>power j*prefixPart one dom A s b c j) n)
      (v+(2^n:Nat)-((n+1)*w:Nat)) := by
  let w:=s+b+c
  let g:=fun i=>powK θ (i*w)*firstDiff one dom (window one dom A [s] b c) i
  obtain ⟨v,low⟩:=mixed_finite_part one dom A size [s] b c (by simpa [Positive] using sp) bp cp pre mix
  refine ⟨v,fun n=>?_⟩
  have z:g 0=0:=by
    change powK θ (0*w)*(normalizedDegree one dom A b 0*finite one dom A c 0*prefixFactor one dom A [s] 0)=0
    rw [show finite one dom A c 0=0 from (incl one dom).zero,mul_zero,zero_mul,mul_zero]
  have eq (j : Nat) : g (j+1)=(powK θ ((j+1)*w)*headPart one dom A s b c j+
      powK θ ((j+1)*w)*tailPart one dom A s b c j)+powK θ ((j+1)*w)*prefixPart one dom A s b c j:=by
    unfold g;rw [singleton_split one dom A size s b c j sp,mul_add,mul_add]
  have h:=low n
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at h
  change Lower one dom (degreeSum g (n+1)) (v+(2^n:Nat)-((n+1)*w:Nat)) at h
  rw [ds_succ, z,zero_add] at h
  simp only [eq,ds_add] at h
  exact h

theorem singleton_packet (A : Alphabet K) (size : A.elems.length=2) (s b c r u w L δ : Nat)
    (sp : 0<s) (bp : 0<b) (cp : 0<c) (up : 0<u) (wt:w=s+b+c)
    (precB:L≤b) (precC:L≤c) (precS:L≤after s 1)
    (cs : adjusted c w (r+1)=adjusted c w r+δ)
    (ca : ∀j,j≠r→j≠r+1→adjusted c w r+L≤adjusted c w j)
    (ss : adjusted s w (u+1)=adjusted s w u+δ)
    (sa : ∀j,j≠u→j≠u+1→adjusted s w u+L≤adjusted s w j)
    (head : ∀j,0<j→adjusted c w r+L≤(b:Int)+adjusted b w j)
    (pre : Weak.PrefixPeriods A [s]) (mix : Weak.MixedPeriod A [s] b [c]) :
    let T:=fun a n=> (incl one dom).cast (normalizedSum one dom A a n)
    let M:=fun a n k=>signedPower one dom (adjusted a w n-k)*T a n
    Lower one dom ((M c r w+M c (r+1) w)+(M s u 0+M s (u+1) 0))
      (min (adjusted c w r-w) (adjusted s w u)+L) := by
  let E:=adjusted c w r-w;let F:=adjusted s w u;let Kmin:=min E F
  let t:=fun j=>powK θ ((j+1)*w)
  let norm:=fun (a j : Nat)=>(incl one dom).cast (normalizedSum one dom A a j)
  let T:=normalizedDegree one dom A b
  let B:=fun j=>T (j+1)*finite one dom A s (j+1)
  let C:=fun j=>T (j+1)*finite one dom A c (j+1)
  let zc:=fun j=>adjusted c w j-w;let zs:=fun j=>adjusted s w (j+1)
  have zt (a j : Nat) (ap:0<a) : ((degreeOrder A one dom a j:Int)-((j+1)*w:Nat))=adjusted a w j-w:=by
    rw [binary_cost A one dom size ap,adjusted,Nat.succ_mul];omega
  have tailTerm (j : Nat) : t j*tailPart one dom A s b c j=
      (signedPower one dom (zc j)*norm c j)*B j := by
    unfold tailPart;change t j*(T (j+1)*degree one dom A c j*finite one dom A s (j+1))=_
    rw [show t j*(T (j+1)*degree one dom A c j*finite one dom A s (j+1))=
      (t j*degree one dom A c j)*B j by dsimp[B];ac_rfl,weighted_degree one dom A cp,zt c j cp]
  have preTerm (j : Nat) : t j*prefixPart one dom A s b c j=
      (signedPower one dom (zs j)*norm s (j+1))*C j := by
    unfold prefixPart;change t j*(T (j+1)*finite one dom A c (j+1)*degree one dom A s (j+1))=_
    rw [show t j*(T (j+1)*finite one dom A c (j+1)*degree one dom A s (j+1))=
      (powK θ ((j+1)*w)*degree one dom A s (j+1))*C j by dsimp[C,t];ac_rfl,weighted_degree one dom A sp,
      binary_cost A one dom size sp]
    rfl
  have tord (j : Nat) : FractionOrder dom (T (j+1)) 0:=normalized_unit one dom A b (j+1) bp
  have low (a j : Nat) (ap:0<a) (l:L≤after a 1) : Lower one dom
      (T (j+1)*finite one dom A a (j+1)-1) L:=unit_product one dom A size
      (norm_near_one one dom A size b _ L bp precB) (finite_near_one one dom A size a j L ap l) (tord j)
  have unit (a j : Nat) (ap:0<a) : FractionOrder dom (T (j+1)*finite one dom A a (j+1)) 0:=
    fracOrder_mul one dom (tord j) (unit_finite one dom A a (j+1) ap (by omega))
  obtain ⟨v,vanish⟩:=singleton_window_bound one dom A size s b c sp bp cp pre mix
  obtain ⟨n,cut,hi⟩:=late_rank w (r+u+2) v (Kmin+L)
  have tw:=two_terms one dom A size zc (norm c) B r n L δ (by omega)
    (by dsimp [zc];rw [cs];omega) (fun j jr jn=>by have h:=ca j jr jn;dsimp [zc];omega)
    (norm_order one dom A cp) (unit s · sp) (fun j=>low s j sp precS)
  have ue:u-1+1=u:=by omega
  have sw:=two_terms one dom A size zs (fun j=>norm s (j+1)) C (u-1) n L δ (by omega)
    (by dsimp[zs];rw [ue];exact ss)
    (fun j n0 n1=>by dsimp[zs];rw [ue];exact sa (j+1) (by omega) (by omega))
    (fun j=>norm_order one dom A sp (j+1)) (unit c · cp) (fun j=>low c j cp (by have h:=after_step c 0;change c<after c 1 at h;omega))
  let H:=fun j=>t j*headPart one dom A s b c j
  have hl:Lower one dom (degreeSum H n) (Kmin+L) :=by
    apply lower_sum one dom;intro j _
    cases j with
    | zero=>left;dsimp[H,headPart];rw [show finite one dom A c 0=0 from (incl one dom).zero,mul_zero,zero_mul,mul_zero]
    | succ j=>
      have h:=fracOrder_mul one dom (theta_power_order one dom ((j+1+1)*w)) (headPart_order one dom A size s b c (j+1) sp bp cp (by omega))
      apply Or.inr;refine ⟨_,h,?_⟩
      have ec:=Int.min_le_left E F;have g:=head (j+1) (by omega)
      have z:=zt b (j+1) bp;change Kmin≤adjusted c w r-w at ec
      omega
  have h:=vanish n;rw [←wt] at h
  let TSum:=degreeSum (fun j=>t j*tailPart one dom A s b c j) n
  let SSum:=degreeSum (fun j=>t j*prefixPart one dom A s b c j) n
  change Lower one dom ((degreeSum H n+TSum)+SSum) _ at h
  rw [add_assoc] at h
  have rest:=remove_sum one dom size (h.mono one dom (Int.le_of_lt hi)) hl
  let CT:=fun j=>signedPower one dom (zc j)*norm c j
  let ST:=fun j=>signedPower one dom (zs j)*norm s (j+1)
  change Lower one dom (degreeSum (fun j=>CT j*B j) n+(CT r+CT (r+1))) (E+L) at tw
  change Lower one dom (degreeSum (fun j=>ST j*C j) n+(ST (u-1)+ST (u-1+1))) _ at sw
  have tc:TSum=degreeSum (fun j=>CT j*B j) n:=congrArg (fun a:Nat→R=>degreeSum a n) (funext tailTerm)
  have sc:SSum=degreeSum (fun j=>ST j*C j) n:=congrArg (fun a:Nat→R=>degreeSum a n) (funext preTerm)
  rw [←tc] at tw;rw [←sc] at sw
  have min1:=Int.min_le_left E F;have min2:=Int.min_le_right E F
  have s0:zs (u-1)=F:=by dsimp[zs,F];rw [ue]
  have pair:=nearby_sum one dom size (tw.mono one dom (by dsimp[Kmin];omega : Kmin+L≤E+L))
    (sw.mono one dom (by rw [s0];dsimp[Kmin];omega : Kmin+L≤zs (u-1)+L))
  have erase:=remove_sum one dom size pair rest
  simp only [CT,ST,zs,zc,norm,ue,Int.sub_zero] at erase ⊢
  exact erase

end MZV.ThakurVisibility.BinaryPlace
