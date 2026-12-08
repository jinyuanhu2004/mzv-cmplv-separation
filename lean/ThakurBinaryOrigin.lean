import ThakurBinaryChartResidue

namespace MZV.ThakurVisibility.BinaryChart
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation PacketCoefficients CarlitzCanonical
variable {T : Type u} [CutoffRing T]
private local instance {K : Type u} [CutoffRing K] : Std.Associative (fun a b:K=>a*b) := ⟨mul_assoc⟩
private local instance {K : Type u} [CutoffRing K] : Std.Commutative (fun a b:K=>a*b) := ⟨mul_comm⟩
private local instance {K : Type u} [CutoffRing K] : Std.Associative (fun a b:K=>a+b) := ⟨add_assoc⟩
private local instance {K : Type u} [CutoffRing K] : Std.Commutative (fun a b:K=>a+b) := ⟨add_comm⟩

abbrev Tail (T : Type u) [CutoffRing T] := Series (Series T)
private abbrev E (H : Nat) : Tail T:=monomialSum (residueG 2) 0 H
private def Y : Tail T:=⟨residueHead 2⟩
private theorem double_zero {R : Type u} [CutoffRing R] (ch : (1:R)+1=0) (a : R) : a+a=0 := by
  have h:=congrArg (·*a) ch
  simpa [add_mul,one_mul,zero_mul] using h

private theorem E_succ (H : Nat) : E (T:=T) (H+1)=E H+monomial (2^H) (residueG 2 H) := by
  change _+monomial (2^(H+0)) (powK (residueG 2 H) (2^0))=_
  simp [Nat.add_zero,powK,mul_one]

private theorem squares (H : Nat) (hp : 0<H) :
    residueG (T:=T) 2 H*residueG 2 H=residueG 2 (H+1) := by
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le hp
  rw [eq,show 1+k=k+1 by omega,residueG,residueG,Nat.pow_succ 2 (k+1),←pow_iters]
  simp only [powK,mul_one]

/-- E^2+E = z+X^2 z^2, up to the single monomial at the truncation boundary. -/
private theorem E_artin (fr : Frobenius (Series T) 2) (fr' : Frobenius (Tail T) 2)
    (ch : (1:Series T)+1=0) (H : Nat) (hp : 0<H) :
    E (T:=T) H*E H+E H=monomial 1 1+monomial 2 (X 2)+monomial (2^H) (residueG 2 H) := by
  have twice (F : Tail T) : F+F=0 := by apply Series.ext;funext n;exact double_zero ch (F.coeff n)
  have sq (F G : Tail T) : (F+G)*(F+G)=F*F+G*G := by simpa [powK,mul_one] using fr'.2 F G
  have Y2 : (residueG (T:=T) 2 1)=1+X 2 := by
    change powK (1-X 1:Series T) (2^1)=_
    rw [Nat.pow_one,pow_sub fr,pow_one_base,Xpow,Nat.one_mul,sub_eq_add_neg,(neg_unique (double_zero ch (X 2))).symm]
  have at1 : E (T:=T) 1=monomial 1 1 := by rw [E_succ];change 0+_= _;rw [zero_add];rfl
  induction H with
  | zero=>omega
  | succ H ih=>
    by_cases eq:H=0
    · subst H;rw [at1,Carlitz.Analytic.mono_mul,mul_one,Nat.pow_one,Y2]
      apply Series.ext;funext n
      change (if n=2 then 1 else 0)+(if n=1 then 1 else 0)=
        (if n=1 then 1 else 0)+(if n=2 then X 2 else 0)+(if n=2 then 1+X 2 else 0)
      by_cases h:n=2
      · simp only [if_pos h,if_neg (by omega : n≠1),add_zero,zero_add]
        rw [add_comm (1:Series T) _,←add_assoc,double_zero ch,zero_add]
      · simp only [if_neg h,zero_add,add_zero]
    · have pos:0<H:=by omega
      let M:=monomial (2^H) (residueG (T:=T) 2 H)
      have es:E (T:=T) (H+1)=E H+M:=E_succ H
      have ms : M*M=monomial (2^(H+1)) (residueG 2 (H+1)) := by
        dsimp [M];rw [Carlitz.Analytic.mono_mul,Nat.pow_succ,show 2^H+2^H=2^H*2 by omega,squares H pos]
      calc
        _=(E H*E H+E H)+M+M*M := by rw [es,sq];ac_rfl
        _=_ := by rw [ih pos,ms];change (_+_+M)+M+_=_;rw [add_assoc (_+_) M M,twice M,add_zero]

private theorem prefix_conv (H n : Nat) (hi : n<H) :
    (E H*Y (T:=T)).coeff n=if n=0 then 0 else residueHead 2 n := by
  have lin : E (T:=T) H=linear 2 (fun i=>constants.cast (residueG 2 i)) (X 1) H := by
    clear hi
    induction H with
    | zero=>rfl
    | succ H ih=>rw [E_succ,linear,degreeSum,←show linear 2 (fun i=>constants.cast (residueG (T:=T) 2 i)) (X 1) H=
      degreeSum (fun i=>constants.cast (residueG 2 i)*iterate 2 (X 1) i) H from rfl,←ih,iterate_power,Xpow,Nat.one_mul]
                 change E H+_=E H+(monomial 0 _*monomial (2^H) 1);rw [Carlitz.Analytic.mono_mul,Nat.zero_add,mul_one]
  rw [lin,linear_convolution]
  let val:=fun i=> if 2^i≤n then residueG (T:=T) 2 i*residueHead 2 (n-2^i) else 0
  change degreeSum val H=_
  by_cases z:n=0
  · subst n;rw [if_pos rfl]
    exact (degree_eq H (g:=fun _=>0) (fun i _=>if_neg (Nat.not_le_of_lt (Nat.pow_pos (by decide))))).trans (ds_zero H)
  · rw [if_neg z,residueHead.eq_1 _ n,if_neg z]
    have pad (M : Nat) (sz:n<M) : degreeSum val M=degreeSum val (n+1) := by
      induction M with
      | zero=>omega
      | succ M ih=>
        by_cases e:M=n
        · rw [e]
        · have gt:=Nat.lt_pow_self (n:=M) (by decide : 1<2)
          rw [degreeSum,show val M=0 from if_neg (by omega),add_zero,ih (by omega)]
    rw [pad H hi];apply degree_eq;intro i _
    have ip:=Nat.pow_pos (by decide : 0<2) (n:=i)
    dsimp only [val];by_cases e:2^i≤n <;> simp [e,ip]

private theorem E_coeff (H n : Nat) :
    (E (T:=T) H).coeff n=degreeSum (fun i=>if n=2^i then residueG 2 i else 0) H := by
  induction H with
  | zero=>rfl
  | succ H ih=>
    rw [E_succ];change (E H).coeff n+(if n=2^H then _ else 0)=_;rw [ih];rfl

private theorem E_pow {H j : Nat} (le : j<H) : (E (T:=T) H).coeff (2^j)=residueG 2 j := by
  rw [E_coeff]
  have low (i : Nat) (ne:i≠j) : 2^j≠2^i := by
    by_cases e:i<j
    · exact Nat.ne_of_gt (Nat.pow_lt_pow_of_lt (by decide) e)
    · exact Nat.ne_of_lt (Nat.pow_lt_pow_of_lt (by decide) (by omega))
  induction H with
  | zero=>omega
  | succ H ih=>
    rw [degreeSum]
    by_cases he:H=j
    · subst H;rw [if_pos rfl,degree_eq j (g:=fun _=>0) (fun i hi=>if_neg (low i (by omega))),ds_zero,zero_add]
    · rw [if_neg (low H he),add_zero,ih (by omega)]

private theorem E_gap {H n : Nat} (h : ∀i, n≠2^i) : (E (T:=T) H).coeff n=0 := by
  rw [E_coeff,degree_eq H (g:=fun _=>0) (fun i _=>if_neg (h i)),ds_zero]

private theorem origin_step (fr : Frobenius (Series T) 2) (fr' : Frobenius (Tail T) 2)
    (ch : (1:Series T)+1=0) (b : Nat) (bp : 0<b) :
    residueHead 2 b+X 2*residueHead 2 (b-1)=(E (T:=T) (b+3)).coeff (b+1) := by
  let H:=b+3
  let F:=E (T:=T) H
  have localInv : Analytic.Weak.agrees (b+1) (Y+F*Y) (1:Tail T) := by
    intro i hi
    have conv:=prefix_conv (T:=T) H i (by dsimp [H];omega)
    change (F*Y).coeff i=_ at conv
    change residueHead 2 i+(F*Y).coeff i=if i=0 then 1 else 0
    rw [conv];by_cases z:i=0
    · subst i;rw [if_pos rfl,add_zero,residueHead,if_pos rfl,if_pos rfl]
    · rw [if_neg z,double_zero ch,if_neg z]
  have eq:=(Analytic.Weak.agrees_ring (K:=Series T) (b+1)).mul (a:=F) (b:=F) (fun _ _=>rfl) localInv _ (Nat.le_refl _)
  have ex : F*(Y+F*Y)=(F*F+F)*Y := by rw [mul_add,add_mul,mul_assoc,add_comm]
  rw [ex,mul_one] at eq
  have art:=E_artin fr fr' ch H (by dsimp [H];omega)
  change F*F+F=_ at art
  rw [art,add_mul,add_mul] at eq
  change (monomial 1 (1:Series T)*Y).coeff (b+1)+(monomial 2 (X 2)*Y (T:=T)).coeff (b+1)+
    (monomial (2^H) (residueG 2 H)*Y (T:=T)).coeff (b+1)=_ at eq
  have big : b+1<2^H := by have:=Nat.lt_pow_self (n:=H) (by decide : 1<2);dsimp [H] at *;omega
  rw [monomial_mul_coeff,if_pos (by omega : 1≤b+1),one_mul,monomial_mul_coeff,if_pos (by omega : 2≤b+1),
    monomial_mul_coeff,if_neg (by omega : ¬2^H≤b+1),add_zero,show b+1-1=b by omega,show b+1-2=b-1 by omega] at eq
  exact eq

private theorem origin_at_power (fr : Frobenius (Series T) 2) (ch : (1:Series T)+1=0) (n : Nat) :
    residueG (T:=T) 2 (n+1)=1+X (2^(n+1)) := by
  change powK (1-X 1:Series T) (2^(n+1))=_
  have d (j : Nat) : powK (1-X 1:Series T) (2^j)=1-X (2^j) := by
    induction j with
    | zero=>simp [powK,mul_one]
    | succ j ih=>rw [Nat.pow_succ,←pow_iters,ih,pow_sub fr,pow_one_base,Xpow]
  rw [d,sub_eq_add_neg,(neg_unique (double_zero ch _)).symm]

private theorem plus_cancel {R : Type u} [CutoffRing R] {a b c : R} (e : a+c=b+c) : a=b := by
  have v:=congrArg (·+ -c) e
  simpa only [add_assoc,add_neg,add_zero] using v

/-- Across the complete binary block b=2^n,…,2^(n+1)−1 the origin head
P_b is the single monomial X^(2(b−2^n)). -/
theorem origin_block (fr : Frobenius (Series T) 2) (fr' : Frobenius (Tail T) 2)
    (ch : (1:Series T)+1=0) (n i : Nat) (small : i<2^n) :
    residueHead (T:=T) 2 (2^n-1+i)=X (2*i) := by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using small
    subst i;change residueHead 2 0=1;rw [residueHead,if_pos rfl]
  | succ n prev=>
    let N:=2^(n+1)
    have pos : 0<2^n:=Nat.pow_pos (by decide)
    have np : 1<N:=by dsimp [N];rw [Nat.pow_succ];omega
    have nrel:N=2*2^n:=Nat.pow_succ' ..
    change i<N at small
    change residueHead 2 (N-1+i)=X (2*i)
    induction i with
    | zero=>
      simp only [Nat.add_zero,Nat.mul_zero]
      have s:=origin_step fr fr' ch (N-1) (by omega)
      rw [show N-1+1=N by omega,E_pow (show n+1<N-1+3 by have :=Nat.lt_pow_self (n:=n+1) (by decide : 1<2);change n+1<N at this;omega),
        origin_at_power fr ch n,show N-1-1=2^n-1+(2^n-1) by omega,prev (2^n-1) (by omega),Xadd,
        show 2+2*(2^n-1)=N by omega] at s
      exact plus_cancel s
    | succ i ih=>
      have step:=origin_step fr fr' ch (N-1+(i+1)) (by omega)
      have nonpow (j : Nat) : N-1+(i+1)+1≠2^j := by
        by_cases le:j≤n+1
        · have k:=Nat.pow_le_pow_right (by decide : 0<2) le;change 2^j≤N at k;omega
        · have k:=Nat.pow_le_pow_right (by decide : 0<2) (show n+1+1≤j by omega)
          change 2^(n+1+1)≤2^j at k;rw [Nat.pow_succ 2 (n+1)] at k;change N*2≤2^j at k;omega
      rw [E_gap nonpow,show N-1+(i+1)-1=N-1+i by omega,ih (by omega),Xadd] at step
      have e:residueHead 2 (N-1+(i+1))= -(X (2+2*i):Series T):=neg_unique step
      rw [(neg_unique (double_zero ch (X (2+2*i)))).symm] at e
      simpa only [show 2+2*i=2*(i+1) by omega] using e

open CarlitzInterpolationAmbient ValueAlgebra Terminal

/-- The exact initial monomial of the strict binary head on every higher chart.
Its exponent gap is the dyadic terminal order of the remaining packet. -/
theorem higher_monomial {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
    (A : Alphabet K) (size : A.elems.length=2) (d k : Nat) (dp : 0<d) :
    letI : CutoffRing (Coefficient one hd):=ambientRing one hd
    ∃ e n j : Nat, n+2^j=2*(k+1) ∧
      2^d*2^j=terminalOrder 2 2 (BinaryShape.after (k+1) d) ∧
      Reduction one hd (Lift (BinaryFactors.xpower one hd e)*chart one hd (by decide : 1<2) d k)
          (X n) := by
  letI : CutoffRing (Coefficient one hd):=ambientRing one hd
  obtain ⟨m,B,e,z,ci,ex,red⟩:=actual_residue one hd A size d k dp
  obtain ⟨b,low,high⟩:=highest_unit (p:=2) (by decide) (Nat.succ_pos B)
  let i:=B+1-2^b
  have bp:0<2^b:=Nat.pow_pos (by decide)
  have rel:B+1=2^b+i:=by dsimp [i];omega
  have sm:i<2^b:=by rw [Nat.pow_succ] at high;omega
  have id:B=2^b-1+i:=by omega
  have ch:=characteristic_of_prime_power A one hd BinaryShape.prime_two (f:=1) (by simpa using size)
  have vch:=FieldFrobenius.series_characteristic (scalar_characteristic one hd ch)
  have char : (1:Series (Coefficient one hd))+1=0 := by
    have h:=vch.vanishes
    change ((0:Series (Coefficient one hd))+1)+1=0 at h;simpa [zero_add] using h
  have f0:=ambient_frobenius one hd A BinaryShape.prime_two (f:=1) (by simpa using size) (by omega)
  have fr : Frobenius (Series (Coefficient one hd)) 2:=size ▸ f0.2
  have init := origin_block fr (BinaryFactors.double_frobenius one hd A size) char b i sm
  rw [←id] at init
  rw [init,Xpow,Xadd] at red
  refine ⟨e,z+2*i*2^m,m+b+1,?_,?_,red⟩
  · rw [rel,Nat.mul_add] at ex
    rw [Nat.pow_succ,Nat.pow_add]
    calc z+2*i*2^m+2^m*2^b*2 = z+((2*2^m)*2^b+(2*2^m)*i) := by
           rw [Nat.add_assoc];congr 1;ac_rfl
         _=_ := ex
  · have lo:=Nat.mul_le_mul_left (2^(d+m)) low
    have hi:=Nat.mul_lt_mul_of_pos_left high (Nat.pow_pos (by decide : 0<2) (n:=d+m))
    rw [←Nat.pow_add] at lo hi
    rw [ci,BinaryShape.terminal_binary lo (by simpa [Nat.add_assoc] using hi),←Nat.pow_add,←Nat.pow_succ']
    congr 1;omega

end MZV.ThakurVisibility.BinaryChart
