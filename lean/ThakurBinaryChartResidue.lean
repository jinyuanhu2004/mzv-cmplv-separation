import ThakurBinaryChartSupport

namespace MZV.ThakurVisibility.BinaryChart
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical PacketCoefficients ValueAlgebra
variable {T : Type u} [CutoffRing T]
private local instance {T : Type u} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type u} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩

def exponent (l : Nat) : List Nat→Nat
  | []=>0
  | t::ts=>ellDegree 2 (t-l)*2^l+exponent (l+1) ts

private theorem low_amplitude (fr : Frobenius (Series T) 2) (ch : (1:Series T)+1=0)
    (d l : Nat) {pre : List Nat} (act : Active d l pre) (w : List Row) :
    amplitude (BinaryFactors.leadG 2 d) l (pre.map some++w)=
      X (exponent l pre)*amplitude (T:=Series T) (BinaryFactors.leadG 2 d) (l+pre.length) w := by
  induction pre generalizing l with
  | nil=>change _=(1:Series T)*_;rw [one_mul];rfl
  | cons t ts ih=>
    have le:=act.1;have top:=act.2.1
    simp only [List.map_cons,List.cons_append,amplitude,exponent,List.length_cons]
    rw [(BinaryFactors.binary_lead fr ch d).1 _ (by omega),Xpow,ih _ act.2.2,
      ←mul_assoc,Xadd,show l+1+ts.length=l+(ts.length+1) by omega]

private theorem high_amplitude (fr : Frobenius (Series T) 2) (ch : (1:Series T)+1=0)
    (d m l : Nat) {w : List Row} (leg : admissible l w) :
    amplitude (BinaryFactors.leadG 2 d) (m+l) (shift (d+m) w)=
      X (2^m*ellDegree 2 d*mass w)*powK (amplitude (T:=Series T) (residueG 2) l w) (2^m) := by
  induction w generalizing l with
  | nil=>simp [shift,mass,amplitude,pow_one_base,mul_one];rfl
  | cons r w ih=>
    cases r with
    | none=>exact ih (l+1) leg
    | some t=>
      have le:=leg.1
      change powK (BinaryFactors.leadG 2 d (d+m+t-(m+l))) (2^(m+l))*amplitude _ (m+l+1) (shift (d+m) w)=_
      rw [show d+m+t-(m+l)=d+(t-l) by omega,(BinaryFactors.binary_lead fr ch d).2,
        pow_mul,Xpow,show m+l+1=m+(l+1) by omega,ih _ leg.2,amplitude,pow_mul,pow_iters,mass,Nat.mul_add]
      have ex : 2^(t-l)*ellDegree 2 d*2^(m+l)=2^m*ellDegree 2 d*2^t := by
        rw [Nat.pow_add,show 2^t=2^(t-l)*2^l by rw [←Nat.pow_add,show t-l+l=t by omega]];ac_rfl
      rw [ex,Nat.pow_add,Nat.mul_comm (2^m) (2^l),←Xadd]
      ac_rfl

theorem residue_words {T : Type v} [CutoffRing T] {q : Nat} (hq : 1<q) (H t k : Nat)
    (tk : k≤t) (kh : k<H) :
    residueHead (T:=T) q k=trace (wordTable q H t k) (wordValue (residueG q)) := by
  induction t generalizing k with
  | zero =>
    have eq : k=0 := by omega
    rw [eq,residueHead,if_pos rfl,wordTable,if_pos rfl];exact (add_zero _).symm
  | succ t ih =>
    rw [wordTable,BinaryChart.trace_append,blocks_sum,residueHead]
    by_cases eq : k=0
    · subst k;rw [if_pos rfl,if_pos rfl]
      have z (i : Nat) : ¬q^i≤0 := by have := Nat.pow_pos (n:=i) (show 0<q by omega);omega
      simp only [if_neg (z _),ds_zero,add_zero];exact (add_zero _).symm
    · rw [if_neg eq,if_neg eq,show trace ([] : List (List Nat)) _=(0:Series T) from rfl,zero_add]
      let v : Nat→Series T := fun i=>if q^i≤k then residueG q i*trace (wordTable q H t (k-q^i)) (wordValue (residueG q)) else 0
      have pad (j : Nat) (ge : k+1≤j) : degreeSum v j=degreeSum v (k+1) := by
        induction j with
        | zero => omega
        | succ j hj =>
          by_cases e : j+1=k+1
          · rw [e]
          · have grow : j<q^j := Nat.lt_pow_self hq
            rw [degreeSum,show v j=0 from if_neg (by omega),add_zero,hj (by omega)]
      change _=degreeSum v H;rw [pad H (by omega)]
      apply degree_eq;intro i _
      have pos := Nat.pow_pos (n:=i) (show 0<q by omega)
      by_cases h : q^i≤k
      · rw [dif_pos ⟨pos,h⟩];dsimp only [v];rw [if_pos h,ih _ (by omega) (by omega)]
      · rw [dif_neg (by omega)];exact (if_neg h).symm


theorem residue_plans {T : Type v} [CutoffRing T] (fr : Frobenius (Series (Series T)) 2)
    (H L k : Nat) (kh : k<H) (kl : k<2^L) :
    residueHead (T:=T) 2 k=trace (plans H 0 L) (fun w=>if mass w=k then amplitude (residueG 2) 0 w else 0) := by
  rw [residue_words (by decide) H (2^L-1) k (by omega) kh,←geometric_words,geometric_factors,
    factors_plans fr,trace_coefficient]
  apply trace_congr;intro w _
  change (if k=mass w then _ else 0)=(if mass w=k then _ else 0)
  by_cases e:k=mass w <;> simp [e,Eq.comm]

theorem trace_gate {α : Type u} {S : Type v} [CutoffRing S] (w : List α)
    (p : α→Prop) [DecidablePred p] (f : α→S) :
    trace w (fun i=>if p i then f i else 0)=trace (w.filter (fun i=>decide (p i))) f := by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    change (if p a then f a else 0)+trace w _=_
    by_cases h:p a
    · simp only [if_pos h,List.filter_cons,decide_true,h,if_true];change _=f a+_;rw [ih];rfl
    · simp only [if_neg h,List.filter_cons,decide_false,h,Bool.false_eq_true,if_false,zero_add];exact ih

private theorem pow_trace {α : Type v} (fr : Frobenius T 2) (m : Nat) (w : List α) (V : α→T) :
    trace w (fun t=>powK (V t) (2^m))=powK (trace w V) (2^m) := by
  have add (a b : T) (r : Nat) : powK (a+b) (2^r)=powK a (2^r)+powK b (2^r) := by
    induction r with
    | zero=>simp [powK,mul_one]
    | succ r ih=>rw [Nat.pow_succ,←pow_iters,ih,fr.2,pow_iters,pow_iters]
  induction w with
  | nil=>
    change 0=powK (0:T) (2^m)
    obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (Nat.pow_pos (by decide):0<2^m)
    rw [e,Nat.add_comm 1 n,powK,zero_mul]
  | cons a w ih=>change powK (V a) (2^m)+trace w _=powK (V a+trace w V) (2^m);rw [ih,add]

theorem summed_residue (fr : Frobenius (Series T) 2) (fr' : Frobenius (Series (Series T)) 2)
    (ch : (1:Series T)+1=0) {d H L k : Nat} (dp : 0<d) (room : k<H) (large : k<2^L)
    {v : List Row} (lv : v.length=L) (mv : mass v=k) (opt : Minimal d 0 v)
    {pre : List Nat} {tail : List Row} {B : Nat} (s : v=pre.map some++tail) (inc : pre.Pairwise (·<·))
    (act : Active d 0 pre) (free : Free d pre.length tail) (rt : mass tail=2^(d+pre.length)*B) :
    trace (plans H 0 L) (fun w=>if mass w=k ∧ expense d 0 w=expense d 0 v then
      amplitude (BinaryFactors.leadG (T:=T) 2 d) 0 w else 0)=
      X (exponent 0 pre+2^pre.length*ellDegree 2 d*B)*powK (residueHead 2 B) (2^pre.length) := by
  have sz : pre.length+tail.length=L:=by simpa [s] using lv
  have bs :=mass_split pre tail
  rw [←s,mv,rt] at bs
  have bp:=Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide):0<2^(d+pre.length))
  have Bsmall : B<2^(L-pre.length) := by
    have eq : 2^L=2^pre.length*2^(L-pre.length) := by rw [←Nat.pow_add];congr 1;omega
    have b : 2^pre.length*B≤2^(d+pre.length)*B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [eq] at large;apply Nat.lt_of_mul_lt_mul_left (a:=2^pre.length);omega
  rw [trace_gate,trace_perm (support_permutation dp room lv mv opt s inc act free rt),trace_map]
  let U:=(plans H 0 (L-pre.length)).filter (fun u=>decide (mass u=B))
  let M:=exponent 0 pre+2^pre.length*ellDegree 2 d*B
  have cov : ∀u∈U,amplitude (BinaryFactors.leadG (T:=T) 2 d) 0 (attach d pre u)=
      X M*powK (amplitude (residueG 2) 0 u) (2^pre.length) := by
    intro u h;obtain ⟨inplan,mb⟩:=List.mem_filter.mp h
    have mu : mass u=B:=of_decide_eq_true mb
    have hi:=high_amplitude fr ch d pre.length 0 (plan_legal inplan).2
    simp only [Nat.add_zero,mu] at hi
    rw [attach,low_amplitude fr ch d 0 act,Nat.zero_add,hi,←mul_assoc,Xadd]
  change trace U _=X M*powK (residueHead 2 B) (2^pre.length)
  rw [trace_congr U _ _ cov,trace_mul,pow_trace fr,←trace_gate,residue_plans fr' H (L-pre.length) B (by omega) Bsmall]

private theorem ell_binary (i : Nat) : ellDegree 2 i+2=2*2^i := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [ellDegree,Nat.pow_succ];omega

private theorem exp_value (l : Nat) {pre : List Nat} {d : Nat} (act : Active d l pre) :
    exponent l pre+2*2^l*(2^pre.length-1)=2*Packets.raw 2 pre := by
  induction pre generalizing l with
  | nil=>simp [exponent,Packets.raw,Packets.total]
  | cons t pre ih=>
    have e:=ih (l+1) act.2.2
    have le:=act.1
    have a:=congrArg (·*2^l) (ell_binary (t-l))
    dsimp only at a;rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,show t-l+l=t by omega] at a
    have sz:=Nat.pow_pos (by decide : 0<2) (n:=pre.length)
    have tri : 2^(pre.length+1)-1=2*(2^pre.length-1)+1 := by rw [Nat.pow_succ];omega
    rw [Nat.pow_succ,show 2*(2^l*2)*(2^pre.length-1)=(2*2^l)*(2*(2^pre.length-1)) by ac_rfl] at e
    rw [exponent,List.length_cons,tri,Nat.mul_succ]
    change _=2*(2^t+Packets.raw 2 pre)
    rw [Nat.mul_add];omega

/-- A direct version of the binary higher-chart initial-polynomial formula,
including its exact residual index relative to the genuine minimizing packets. -/
theorem actual_residue {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
    (A : Alphabet K) (size : A.elems.length=2) (d k : Nat) (dp : 0<d) :
    letI : CutoffRing (Coefficient one hd):=ambientRing one hd
    ∃ m B e z : Nat, BinaryShape.after (k+1) d=2^(d+m)*(B+1) ∧
      z+2*2^m*(B+1)=2*(k+1) ∧
      Reduction one hd (Lift (BinaryFactors.xpower one hd e)*chart one hd (by decide : 1<2) d k)
        (X z*powK (residueHead 2 B) (2^m)) := by
  letI : CutoffRing (Coefficient one hd):=ambientRing one hd
  let L:=k+1
  have lg:k<2^L := by have:=Nat.lt_pow_self (n:=L) (by decide : 1<2);dsimp [L] at *;omega
  obtain ⟨v,lv,mv,opt⟩:=minimum d k L lg
  obtain ⟨pre,tail,B,s,inc,act,free,rt,ci⟩:=normal_index v opt
  let e:=gamma 2 d*k-expense d 0 v
  let z:=exponent 0 pre+2^pre.length*ellDegree 2 d*B
  have ch:=characteristic_of_prime_power A one hd BinaryShape.prime_two (f:=1) (by simpa using size)
  have vch:=FieldFrobenius.series_characteristic (scalar_characteristic one hd ch)
  have char : (1:Series (Coefficient one hd))+1=0 := by
    have h:=vch.vanishes
    change ((0:Series (Coefficient one hd))+1)+1=0 at h;simpa [zero_add] using h
  have f0:=ambient_frobenius one hd A BinaryShape.prime_two (f:=1) (by simpa using size) (by omega)
  have fr : Frobenius (Series (Coefficient one hd)) 2:=size ▸ f0.2
  have fr':=BinaryFactors.double_frobenius one hd A size
  have all:=BinaryFactors.actual_minimum one hd A size d (k+1) L k (by omega) lg lv mv opt
  rw [summed_residue fr fr' char dp (by omega : k<k+1) lg lv mv opt s inc act free rt] at all
  refine ⟨pre.length,B,e,z,mv ▸ ci,?_,all⟩
  have low:=exp_value 0 act
  simp only [Nat.pow_zero,Nat.mul_one] at low
  have r:=mass_split pre tail;rw [←s,mv,rt] at r
  have b:=congrArg (·*(2^pre.length*B)) (ell_binary d)
  dsimp only at b
  rw [Nat.add_mul] at b
  have e1 : ellDegree 2 d*(2^pre.length*B)=2^pre.length*ellDegree 2 d*B := by ac_rfl
  have e2 : (2*2^d)*(2^pre.length*B)=2*(2^(d+pre.length)*B) := by rw [Nat.pow_add];ac_rfl
  rw [e1,e2] at b
  have p:=Nat.pow_pos (by decide : 0<2) (n:=pre.length)
  dsimp only [z]
  rw [Nat.mul_succ,show 2*2^pre.length*B=2*(2^pre.length*B) by ac_rfl];omega

end MZV.ThakurVisibility.BinaryChart
