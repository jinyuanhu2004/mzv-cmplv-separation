import ThakurBinaryFiniteDecay

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues BinaryShape
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a+b) := ⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a+b) := ⟨add_comm⟩

theorem unique_sum (f : Nat→R) {v : Int} {i : Nat} (atI : FractionOrder dom (f i) v)
    (other : ∀j,j≠i→Lower one dom (f j) (v+1)) (n : Nat) (le:i<n) : FractionOrder dom (@degreeSum R _ _ f n) v := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases eq:n=i
    · subst n;rw [degreeSum,add_comm];apply exact_add one dom atI
      exact lower_sum one dom f i (fun j ji=>other j (by omega))
    · exact exact_add one dom (ih (by omega)) (other n eq)

/-- Arbitrarily late rank at which each exponential cutoff error is above
any prescribed finite valuation. -/
theorem late_rank (w bound : Nat) (v r : Int) : ∃n,bound<n ∧ r<v+(2^n:Nat)-((n+1)*w:Nat) := by
  let t:=(r-v).toNat
  let m:=bound+2*w+t+2
  refine ⟨m+m,by dsimp [m];omega,?_⟩
  have p:m+1≤2^m:=Nat.lt_pow_self (n:=m) (by decide)
  have big:=Nat.mul_le_mul p p
  have gain:=Nat.mul_le_mul_left (m+1) (show 2*w+1≤m+1 by dsimp [m];omega)
  have e:(m+1)*(2*w+1)=(m*w+m*w+2*w)+(m+1):=by
    rw [Nat.mul_succ,Nat.succ_mul];rw [show m*(2*w)=m*w+m*w by rw [Nat.mul_comm 2 w,←Nat.mul_assoc,Nat.mul_two]]
  rw [e] at gain
  have eq:(m+m+1)*w=m*w+m*w+w:=by rw [Nat.succ_mul,Nat.add_mul]
  rw [eq,Nat.pow_add]
  have tm : t≤m:=by dsimp [m];omega
  dsimp only [t] at tm;omega

private theorem geometric (A : Alphabet K) (size : A.elems.length=2) (w : Nat) (L : R) (n : Nat) :
    let g:=fun i=>powK θ (i*w)*L
    degreeSum g (n+1)+powK θ w*degreeSum g n=L := by
  dsimp only
  induction n with
  | zero=>simp only [degreeSum,Nat.zero_mul,powK,one_mul,zero_add,mul_zero,add_zero]
  | succ n ih=>
    let G:=degreeSum (fun i=>powK θ (i*w)*L) n
    let y:=powK θ w;let e:=powK θ (n*w)*L
    change (G+e+powK θ ((n+1)*w)*L)+y*(G+e)=L
    have step:powK θ ((n+1)*w)*L=y*e:=by rw [Nat.succ_mul,FieldMoments.pow_add];dsimp [e,y];ac_rfl
    rw [step,mul_add]
    calc _=(G+e+y*G)+(y*e+y*e) := by ac_rfl
         _=_ := by rw [char_two one dom A size,add_zero];exact ih

theorem difference_split (A : Alphabet K) (size : A.elems.length=2) (b c n : Nat) :
    let w:=b+c;let D:=fun i=>degreeSum (correction one dom A b c) i
    let E:=fun i=>errHead one dom A b c i+errTail one dom A b c i
    D (n+1)+powK θ w*D n=main one dom A b c+E n+(1+powK θ w)*degreeSum E n := by
  dsimp only
  let L:=main one dom A b c;let w:=b+c;let y:=powK θ w
  let g:=fun i=>powK θ (i*w)*L
  let E:=fun i=>errHead one dom A b c i+errTail one dom A b c i
  have split (k : Nat) : degreeSum (correction one dom A b c) k=degreeSum g k+degreeSum E k := by
    rw [←ds_add];apply PacketCoefficients.degree_eq;intro j _;exact add_assoc ..
  rw [split,split,mul_add]
  change (degreeSum g (n+1)+(degreeSum E n+E n))+(y*degreeSum g n+y*degreeSum E n)=_
  calc _=(degreeSum g (n+1)+y*degreeSum g n)+E n+(1+y)*degreeSum E n := by rw [add_mul,one_mul];ac_rfl
       _=_ := by rw [show degreeSum g (n+1)+y*degreeSum g n=L from geometric one dom A size w L n]

/-- The minimum of ν_i(s)−iW is unique at odd W, and every other index
exceeds it by at least 1. This form applies to both analytic error sequences. -/
private theorem minimum_profile (A : Alphabet K) (size : A.elems.length=2) (s W : Nat) (sp : 0<s) (wo : ¬2∣W) :
    ∃i,(degreeOrder A one dom s i:Int)-(i*W:Nat)= -((area s W W:Nat):Int) ∧
      ∀j, -((area s W W:Nat):Int)≤(degreeOrder A one dom s j:Int)-(j*W:Nat) ∧
        (j≠i→ -((area s W W:Nat):Int)<(degreeOrder A one dom s j:Int)-(j*W:Nat)) := by
  obtain ⟨i,eq,le,strict⟩:=binary_minimum A one dom size sp W
  refine ⟨i,by omega,fun j=>⟨by have:=le j;omega,fun ne=>?_⟩⟩
  have a:=le j;have h:degreeOrder A one dom s j+area s W W≠j*W:=fun v=>ne (strict wo _ v)
  omega

include one dom in
/-- The binary finite-part identity for every positive Eulerian double
of odd weight. This is a necessary condition on the actual Thakur values. -/
theorem odd_finite_part (A : Alphabet K) (size : A.elems.length=2) {b c : Nat}
    (bp : 0<b) (cp : 0<c) (eu : Weak.Eulerian A [b,c]) (wo : ¬2∣b+c) :
    area b (b+c) (b+c)=b+area c (b+c) (b+c) := by
  let w:=b+c;let H:=errHead one dom A b c;let T:=errTail one dom A b c
  let E:=fun i=>H i+T i
  let h:Int:=(c:Int)+b-(area b w w:Nat)
  let t:Int:=(c:Int)-(area c w w:Nat)
  obtain ⟨i,hi,ph⟩:=minimum_profile one dom A size b w bp wo
  obtain ⟨j,hj,pt⟩:=minimum_profile one dom A size c w cp wo
  have he (n : Nat) (np:0<n) : FractionOrder dom (H n) ((c:Int)+b+degreeOrder A one dom b n-(n*w:Nat)) := by
    simpa only [Int.natCast_add] using head_order one dom A size b c n bp cp np
  have te (n : Nat) : FractionOrder dom (T n) ((c:Int)+degreeOrder A one dom c n-(n*w:Nat)) := by
    simpa only [Int.natCast_add] using tail_order one dom A size b c n bp cp
  have hb (n : Nat) : Lower one dom (H n) h:=by
    cases n with
    | zero=>exact Or.inl (head_zero one dom A b c)
    | succ n=>exact Or.inr ⟨_,he _ (by omega),by have e:=(ph (n+1)).1;dsimp only [h];omega⟩
  have tb (n : Nat) : Lower one dom (T n) t:=Or.inr ⟨_,te _,by have e:=(pt n).1;dsimp only [t];omega⟩
  by_cases same:h=t
  · dsimp [h,t,w] at same;omega
  let m:=min h t
  have tc:t≤c:=by dsimp [t];omega
  have unique : ∃ k,FractionOrder dom (E k) m ∧ ∀n,n≠k→Lower one dom (E n) (m+1) := by
    by_cases less:h<t
    · have low:m=h:=Int.min_eq_left (by omega)
      have ip:0<i:=by
        apply Nat.pos_of_ne_zero
        intro z;rw [z,Nat.zero_mul, binary_cost A one dom size bp 0] at hi
        change (0:Int)-0= -((area b w w:Nat):Int) at hi
        dsimp only [h,t] at less;omega
      have oi:=he i ip
      have id:(c:Int)+b+degreeOrder A one dom b i-(i*w:Nat)=h:=by dsimp [h];omega
      rw [id] at oi
      rw [low]
      refine ⟨i,exact_add one dom oi ((tb i).mono one dom (by omega)),fun n ne=>?_⟩
      apply Lower.add one dom _ ((tb n).mono one dom (by omega : h+1≤t))
      cases n with
      | zero=>exact Or.inl (head_zero one dom A b c)
      | succ n=>exact Or.inr ⟨_,he _ (by omega),by have e:=(ph (n+1)).2 ne;dsimp only [h];omega⟩
    · have less':t<h:=by omega
      have low:m=t:=Int.min_eq_right (by omega)
      rw [low];have o:=te j
      have id:(c:Int)+degreeOrder A one dom c j-(j*w:Nat)=t:=by dsimp [t];omega
      rw [id] at o
      refine ⟨j,?_,fun n ne=>?_⟩
      · change FractionOrder dom (H j+T j) t;rw [add_comm];exact exact_add one dom o ((hb j).mono one dom (by omega))
      · exact ((hb n).mono one dom (by omega : t+1≤h)).add one dom (Or.inr ⟨_,te n,by have e:=(pt n).2 ne;dsimp only [t];omega⟩)
  obtain ⟨k,ok,off⟩:=unique
  obtain ⟨v,decay⟩:=double_decay one dom A size b c bp cp eu
  obtain ⟨n,kn,hiN⟩:=late_rank w k v (m-(w:Nat))
  have low:=decay n
  rw [difference_split one dom A size b c n] at low
  change Lower one dom (main one dom A b c+E n+(1+powK θ w)*degreeSum E n) _ at low
  have s:=unique_sum one dom E ok off n kn
  have wp:0<w:=by dsimp [w];omega
  have z:FractionOrder dom (1+powK θ w) (-(w:Int)):=by
    rw [add_comm];apply exact_add one dom (theta_power_order one dom w)
    exact Or.inr ⟨_,fracOrder_one one dom,by omega⟩
  have val:=fracOrder_mul one dom z s
  have first : Lower one dom (main one dom A b c+E n) (-(w:Int)+m+1):=by
    have mt:m≤t:=Int.min_le_right ..
    exact ((exact_lower one dom (main_order one dom A b c bp)).mono one dom (by omega)).add one dom
      ((off n (by omega)).mono one dom (by omega))
  have r:=exact_add one dom val first
  rw [add_comm ((1+powK θ w)*degreeSum E n)] at r
  have impossible:=exact_le_lower one dom r low
  change v+(2^n:Nat)-((n+1)*w:Nat)≤ -(w:Int)+m at impossible
  omega

end MZV.ThakurVisibility.BinaryPlace
