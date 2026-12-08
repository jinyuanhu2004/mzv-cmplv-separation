import ThakurBinaryOrigin
import ThakurBinaryResidue

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues PacketCoefficients TerminalLucas
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]
variable {E : S→T→Prop} (rel : RingRelation E)
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun a b:U=>a*b) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun a b:U=>a*b) := ⟨mul_comm⟩

include rel
theorem related_sum (f : Nat→S) (g : Nat→T) (n : Nat) (h : ∀i,i<n→E (f i) (g i)) :
    E (degreeSum f n) (degreeSum g n) := by
  induction n with
  | zero=>exact rel.zero
  | succ n ih=>exact rel.add (ih (fun i hi=>h i (by omega))) (h n (by omega))

theorem admissible_sum (f : Nat→S) (n : Nat) (h : ∀i,i<n→∃x,E (f i) x) : ∃x,E (degreeSum f n) x := by
  induction n with
  | zero=>exact ⟨0,rel.zero⟩
  | succ n ih=>obtain ⟨u,hu⟩:=ih (fun i hi=>h i (by omega));obtain ⟨v,hv⟩:=h n (by omega);exact ⟨u+v,rel.add hu hv⟩

theorem regular_cutoff (N : Nodes S 2) (y : S) (k : Nat)
    (low : ∀i,0<i→i<k→∃x,E (g N y i) x) (m : Nat) (small : m<2^k-1) :
    ∃t,E (cutoffCoeff N y m) t := by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    rw [cutoffCoeff];split
    · exact ⟨1,rel.one⟩
    · rename_i nz
      obtain ⟨v,hv⟩:=admissible_sum rel (fun i=>if _c : 0<2^(i+1)-1 ∧ 2^(i+1)-1≤m then g N y (i+1)*cutoffCoeff N y (m-(2^(i+1)-1)) else 0) (m+1) (fun i hi=>by
        dsimp only
        by_cases cond:0<2^(i+1)-1 ∧ 2^(i+1)-1≤m
        · rw [dif_pos cond]
          have h:=cond
          have lt:i+1<k:=by
            apply Nat.lt_of_not_ge;intro ge
            have z:=Nat.pow_le_pow_right (by decide : 0<2) ge;omega
          obtain ⟨a,ha⟩:=low (i+1) (by omega) lt
          obtain ⟨b,hb⟩:=ih (m-(2^(i+1)-1)) (by omega) (by omega)
          exact ⟨a*b,rel.mul ha hb⟩
        · rw [dif_neg cond];exact ⟨0,rel.zero⟩)
      exact ⟨-v,rel.neg hv⟩

omit rel
private theorem dirac (z : T) (i n : Nat) :
    degreeSum (fun j=>if j=i then z else 0) n=if i<n then z else 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [degreeSum,ih];by_cases eq:n=i
    · subst n;rw [if_pos rfl,if_neg (by omega),if_pos (by omega),zero_add]
    · rw [if_neg eq,add_zero];by_cases le:i<n <;> simp [le,show (i<n+1)↔i<n by omega]

private theorem ds_add (f g : Nat→T) (n : Nat) : degreeSum (fun i=>f i+g i) n=degreeSum f n+degreeSum g n := by
  induction n with
  | zero=>exact (add_zero _).symm
  | succ n ih=>
    change degreeSum (fun i=>f i+g i) n+(f n+g n)=(degreeSum f n+f n)+(degreeSum g n+g n)
    rw [ih]
    letI : Std.Associative (fun a b:T=>a+b):=⟨add_assoc⟩
    letI : Std.Commutative (fun a b:T=>a+b):=⟨add_comm⟩
    ac_rfl

private theorem neg_same (ch : (1:T)+1=0) (v : T) : -v=v := by
  have h:=congrArg (fun a:T=>a*v) ch
  exact (neg_unique (by simpa only [add_mul,one_mul,zero_mul] using h : v+v=0)).symm

include rel in
private theorem single_layer (N : Nodes S 2) (y B : S) (j r : Nat) (large : 2≤j) (rs : r≤2)
    (ch : (1:T)+1=0) (zb : E B 0) (low : ∀i,0<i→i<j+1→∃x,E (g N y i) x)
    (h₁ t prior v : T) (g₁ : E (g N y 1) h₁) (res : E (B*g N y (j+1)) t)
    (prev : 0<r→E (B*cutoffCoeff N y (2^(j+1)-1+r-1)) prior) (small : E (cutoffCoeff N y r) v) :
    E (B*cutoffCoeff N y (2^(j+1)-1+r)) ((if r=0 then 0 else h₁*prior)+t*v) := by
  let C:=2^(j+1)
  let m:=C-1+r
  let z:=if r=0 then 0 else h₁*prior
  have cb:8≤C:=Nat.pow_le_pow_right (by decide : 0<2) (show 3≤j+1 by omega)
  have jb:j<m+1:=by have hh:=Nat.lt_pow_self (n:=j+1) (by decide : 1<2);change j+1<C at hh;dsimp [m];omega
  let term:=fun i=>if _h:0<2^(i+1)-1 ∧ 2^(i+1)-1≤m then g N y (i+1)*cutoffCoeff N y (m-(2^(i+1)-1)) else 0
  let a:=fun i=>if i=0 then z else 0
  let b:=fun i=>if i=j then t*v else 0
  have pair (i : Nat) (_hi:i<m+1) : E (B*term i) (a i+b i) := by
    by_cases ix:i=j
    · subst i;dsimp only [term,a,b];rw [if_neg (by omega : j≠0),if_pos rfl,zero_add,dif_pos (by change 0<C-1 ∧ C-1≤m;dsimp [m];omega),
        show m-(2^(j+1)-1)=r by change m-(C-1)=r;dsimp [m];omega,←mul_assoc]
      exact rel.mul res small
    · dsimp only [term,a,b];rw [if_neg ix,add_zero]
      by_cases zero:i=0
      · subst i;rw [if_pos rfl]
        simp only [Nat.zero_add,Nat.reducePow,Nat.reduceSub]
        rw [dif_pos (by dsimp [m];omega)]
        by_cases rz:r=0
        · rw [show z=0 from if_pos rz]
          obtain ⟨v,reg⟩:=regular_cutoff rel N y (j+1) low (m-1) (by change m-1<C-1;dsimp [m];omega)
          have e:=rel.mul zb (rel.mul g₁ reg);rwa [zero_mul] at e
        · rw [show z=h₁*prior from if_neg rz]
          have e:=rel.mul g₁ (prev (by omega))
          exact (show B*(g N y 1*cutoffCoeff N y (m-1))=g N y 1*(B*cutoffCoeff N y (m-1)) by ac_rfl) ▸ e
      · rw [if_neg zero]
        split
        · rename_i cond
          have cap:i<j:=by
            by_cases sm:i<j
            · exact sm
            · have mx:=Nat.pow_le_pow_right (by decide : 0<2) (show j+1+1≤i+1 by omega)
              rw [Nat.pow_succ 2 (j+1)] at mx;change C*2≤2^(i+1) at mx;dsimp [m] at cond;omega
          have step:4≤2^(i+1):=Nat.pow_le_pow_right (by decide : 0<2) (show 2≤i+1 by omega)
          obtain ⟨t₀,lt⟩:=low (i+1) (by omega) (by omega)
          obtain ⟨v,reg⟩:=regular_cutoff rel N y (j+1) low (m-(2^(i+1)-1)) (by change _<C-1;dsimp [m];omega)
          have e:=rel.mul zb (rel.mul lt reg);rwa [zero_mul] at e
        · rw [mul_zero];exact rel.zero
  have vrep:=related_sum rel (fun i=>B*term i) (fun i=>a i+b i) (m+1) pair
  rw [ds_add,show degreeSum a (m+1)=z by dsimp only [a];rw [dirac,if_pos (by omega)],
      show degreeSum b (m+1)=t*v by dsimp only [b];rw [dirac,if_pos jb]] at vrep
  change E (B*cutoffCoeff N y m) _
  rw [cutoffCoeff,if_neg (by dsimp [m];omega),mul_neg]
  change E (-(B*degreeSum term (m+1))) _
  rw [←degree_scale]
  have e:=rel.neg vrep;rwa [neg_same ch] at e

include rel in
/-- Multiplication by the one singular bracket extracts precisely g₁² times
the residue of gₖ, at coefficient 2^k+1 of the strict singleton. -/
theorem cutoff_simple_pole (N : Nodes S 2) (y B : S) (j : Nat) (large : 2≤j)
    (ch : (1:T)+1=0) (zb : E B 0) (low : ∀i,0<i→i<j+1→∃x,E (g N y i) x)
    (h t : T) (g₁ : E (g N y 1) h) (res : E (B*g N y (j+1)) t) :
    E (B*cutoffCoeff N y (2^(j+1)+1)) (t*(h*h)) := by
  let C:=2^(j+1)
  have cb:8≤C:=Nat.pow_le_pow_right (by decide : 0<2) (show 3≤j+1 by omega)
  have a0:cutoffCoeff N y 0=1:=by rw [cutoffCoeff,if_pos rfl]
  have a1:cutoffCoeff N y 1= -(g N y 1):=by
    simp [cutoffCoeff,degreeSum,add_zero,zero_add,mul_one]
  have a2:cutoffCoeff N y 2=g N y 1*g N y 1:=by
    rw [cutoffCoeff,if_neg (by decide)]
    change -(0+g N y 1*cutoffCoeff N y 1+0+0)=_
    rw [zero_add,add_zero,add_zero,a1,mul_neg,negneg]
  have rr0:=single_layer rel N y B j 0 large (by decide) ch zb low h t 0 1 g₁ res (by omega) (a0 ▸ rel.one)
  change E (B*cutoffCoeff N y (C-1)) (0+t*1) at rr0
  rw [zero_add,mul_one] at rr0
  have rh1:E (cutoffCoeff N y 1) h:=by rw [a1];have v:=rel.neg g₁;rwa [neg_same ch] at v
  have rr1:=single_layer rel N y B j 1 large (by decide) ch zb low h t t h g₁ res
    (fun _=>by change E (B*cutoffCoeff N y (C-1+1-1)) t;simpa only [Nat.add_sub_cancel] using rr0) rh1
  change E (B*cutoffCoeff N y (C-1+1)) (h*t+t*h) at rr1
  have zero : h*t+t*h=0:=by rw [mul_comm t h];have e:=congrArg (fun x:T=>x*(h*t)) ch;simpa only [add_mul,one_mul,zero_mul] using e
  rw [zero] at rr1
  have rr2:=single_layer rel N y B j 2 large (by decide) ch zb low h t 0 (h*h) g₁ res
    (fun _=>by change E (B*cutoffCoeff N y (C-1+2-1)) 0;rw [show C-1+2-1=C-1+1 by omega];exact rr1)
    (a2 ▸ rel.mul g₁ g₁)
  change E (B*cutoffCoeff N y (C-1+2)) (h*0+t*(h*h)) at rr2
  rw [mul_zero,zero_add,show C-1+2=C+1 by omega] at rr2
  exact rr2

end MZV.ThakurVisibility.BinaryPole
