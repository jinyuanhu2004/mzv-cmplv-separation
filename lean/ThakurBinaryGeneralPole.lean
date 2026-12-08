import ThakurBinaryPoleSpecialization

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues PacketCoefficients TerminalLucas
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T] {E : S→T→Prop} (rel : RingRelation E)
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun a b:U=>a*b):=⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun a b:U=>a*b):=⟨mul_comm⟩
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun a b:U=>a+b):=⟨add_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun a b:U=>a+b):=⟨add_comm⟩

private theorem same_twice (ch : (1:S)+1=0) (x : S) : x+x=0 := by
  have e:=congrArg (fun u:S=>u*x) ch;simpa only [add_mul,one_mul,zero_mul] using e

private def weight (i : Nat) := 2^(i+1)-1
private theorem weight_odd (i : Nat) : (weight i)%2=1 := by
  unfold weight;rw [Nat.pow_succ];have:=Nat.pow_pos (by decide : 0<2) (n:=i);omega
private theorem weight_pos (i : Nat) : 0<weight i:=by have:=weight_odd i;omega
private theorem weight_index (i : Nat) : i≤weight i:=by
  have q:=Nat.lt_two_pow_self (n:=i+1);dsimp[weight];omega

private def term (N : Nodes S 2) (y : S) (r i : Nat) :=
  if weight i≤r then g N y (i+1)*cutoffCoeff N y (r-weight i) else 0

private theorem sum_pad_zero (f : Nat→S) {r n : Nat} (le:r≤n) (off : ∀i,r≤i→f i=0) : degreeSum f n=degreeSum f r:=by
  induction n with
  | zero=>have e:r=0:=by omega
          rw [e]
  | succ n ih=>by_cases e:r=n+1
               · rw [e]
               · rw [degreeSum,off n (by omega),add_zero,ih (by omega)]

private theorem cutoff_sum (ch : (1:S)+1=0) (N : Nodes S 2) (y : S) {r : Nat} (pos : 0<r) (n : Nat) (le:r<n) :
    degreeSum (term N y r) n=cutoffCoeff N y r := by
  rw [sum_pad_zero _ (show r+1≤n from le) (fun i hi=>by unfold term;exact if_neg (by have:=weight_index i;omega))]
  conv => rhs;rw [cutoffCoeff,if_neg (by omega)]
  have same:(fun i=>if _h : 0<2^(i+1)-1 ∧ 2^(i+1)-1≤r then
    g N y (i+1)*cutoffCoeff N y (r-(2^(i+1)-1)) else 0)=term N y r:=by
    funext i;have p:=weight_pos i
    change (if _h:0<weight i ∧ weight i≤r then _ else 0)=(if weight i≤r then _ else 0)
    by_cases c:weight i≤r
    · rw [dif_pos ⟨p,c⟩,if_pos c];rfl
    · rw [dif_neg (fun h=>c h.2),if_neg c]
  rw [same];exact neg_unique (same_twice ch _)

private theorem delta_sum (i n : Nat) (v : S) : degreeSum (fun j=>if j=i then v else 0) n=if i<n then v else 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [degreeSum,ih];by_cases e:n=i
    · subst n;rw [if_pos rfl,if_neg (by omega),if_pos (by omega),zero_add]
    · rw [if_neg e,add_zero];by_cases l:i<n <;> simp [l,show (i<n+1)↔i<n by omega]

include rel in
/-- Below twice the first singular degree, removing the single polar
summand makes the actual cutoff coefficient regular. Odd relative indices
already have regular coefficient. -/
theorem desingularized_cutoff (ch : (1:S)+1=0) (N : Nodes S 2) (y : S) (k : Nat)
    (reg : ∀i,0<i→i<k+1→∃x,E (g N y i) x) (r : Nat) (small : r<2^(k+1)-1) :
    ∃v,E (cutoffCoeff N y (2^(k+1)-1+r)+(if 2∣r then g N y (k+1)*cutoffCoeff N y r else 0)) v := by
  let D:=weight k;let z:=g N y (k+1);let G:=cutoffCoeff N y
  have Dp:0<D:=weight_pos k
  change r<D at small
  change ∃v,E (G (D+r)+(if 2∣r then z*G r else 0)) v
  induction r using Nat.strongRecOn with
  | ind r ih=>
    let m:=D+r
    let U:=fun i=>if i=k then z*G r else 0
    let V:=fun i=>if 2∣r then (0:S) else z*term N y r i
    let F:=fun i=>term N y m i+(U i+V i)
    have each (i : Nat) : ∃v,E (F i) v:=by
      by_cases same:i=k
      · subst i
        have rr:term N y r k=0:=if_neg (by change ¬D≤r;omega)
        have mm:term N y m k=z*G r:=by
          unfold term;rw [if_pos (by change D≤D+r;omega),show m-weight k=r by change D+r-D=r;omega]
        have vv:V k=0:=by dsimp only [V];rw [rr,mul_zero,ite_self]
        rw [show F k=z*G r+(z*G r+0) by dsimp only [F];rw [mm,vv];change _+( (if k=k then _ else _) +_)=_;rw [if_pos rfl],add_zero,same_twice ch]
        exact ⟨0,rel.zero⟩
      by_cases low:i<k
      · obtain ⟨a,ha⟩:=reg (i+1) (by omega) (by omega)
        have iu:U i=0:=if_neg same
        by_cases l:weight i≤r
        · have p:=weight_pos i;have parity:=weight_odd i
          have next:=ih (r-weight i) (by omega) (by omega)
          obtain ⟨v,nv⟩:=next
          have mi:term N y m i=g N y (i+1)*G (D+(r-weight i)):=by
            unfold term;rw [if_pos (by dsimp[m];omega),show m-weight i=D+(r-weight i) by dsimp[m];omega]
          have ri:term N y r i=g N y (i+1)*G (r-weight i):=if_pos l
          refine ⟨a*v,?_⟩
          have e:=rel.mul ha nv
          dsimp only [F,V];rw [iu,zero_add,mi,ri]
          by_cases even:2∣r
          · rw [if_pos even,add_zero];rw [if_neg (by omega : ¬2∣r-weight i),add_zero] at e;exact e
          · rw [if_neg even];rw [if_pos (by omega : 2∣r-weight i),mul_add] at e
            have commute:z*(g N y (i+1)*G (r-weight i))=g N y (i+1)*(z*G (r-weight i)):=by ac_rfl
            rwa [commute]
        · have lt:weight i<D:=by
            have z:=Nat.pow_lt_pow_of_lt (by decide : 1<2) (show i+1<k+1 by omega)
            have p:=weight_pos i;dsimp [weight,D] at *;omega
          have ri:term N y r i=0:=if_neg l
          have regG:=regular_cutoff rel N y (k+1) reg (m-weight i) (by change m-weight i<D;dsimp[m];omega)
          obtain ⟨b,hb⟩:=regG
          refine ⟨a*b,?_⟩
          dsimp only [F,V];rw [iu,ri,mul_zero,ite_self,zero_add,add_zero]
          unfold term;rw [if_pos (by dsimp[m];omega)];exact rel.mul ha hb
      · have after: D+D<weight i:=by
          have z:=Nat.pow_le_pow_right (by decide : 0<2) (show (k+1)+1≤i+1 by omega)
          rw [Nat.pow_succ] at z;have pp:=weight_pos k;dsimp[D,weight] at *;omega
        have np:term N y m i=0:=if_neg (by dsimp[m];omega)
        have nr:term N y r i=0:=if_neg (by omega)
        have iu:U i=0:=if_neg same
        dsimp only [F,V];rw [np,nr,iu,mul_zero,ite_self,zero_add,zero_add];exact ⟨0,rel.zero⟩
    obtain ⟨v,sv⟩:=admissible_sum rel F (m+1) (fun i _=>each i)
    have sumadd (a b : Nat→S) (n : Nat) : degreeSum (fun i=>a i+b i) n=degreeSum a n+degreeSum b n:=by
      induction n with
      | zero=>exact (add_zero _).symm
      | succ n ih=>change degreeSum (fun i=>a i+b i) n+(a n+b n)=(degreeSum a n+a n)+(degreeSum b n+b n);rw [ih];ac_rfl
    have su:degreeSum U (m+1)=z*G r:=by
      unfold U;rw [delta_sum,if_pos (by have q:=weight_index k;change k≤D at q;dsimp[m];omega)]
    have sm:degreeSum (term N y m) (m+1)=G m:=cutoff_sum ch N y (by dsimp[m];omega) _ (by omega)
    unfold F at sv
    rw [sumadd,sumadd,su,sm] at sv
    refine ⟨v,?_⟩
    by_cases ev:2∣r
    · have zz:degreeSum V (m+1)=0:=by
        dsimp only [V];simp only [if_pos ev];have z (l : Nat) : degreeSum (fun _=>(0:S)) l=0:=by induction l with | zero=>rfl | succ l ih=>exact (add_zero _).trans ih
        exact z _
      rw [zz,add_zero] at sv;rw [if_pos ev];exact sv
    · have back:degreeSum V (m+1)=z*G r:=by
        dsimp only [V];simp only [if_neg ev];rw [degree_scale,cutoff_sum ch N y (by omega) _ (by dsimp[m];omega)]
      rw [back,same_twice ch,add_zero] at sv;rw [if_neg ev,add_zero];exact sv

include rel in
/-- At the degree-k prime, the residue of G_(2^k−1+r) equals the
residue of g_k times the regular G_r for even r, and vanishes for odd r. -/
theorem general_cutoff_residue (ch : (1:S)+1=0) (N : Nodes S 2) (y B : S) (k r : Nat)
    (small : r<2^(k+1)-1) (zb : E B 0) (reg : ∀i,0<i→i<k+1→∃x,E (g N y i) x)
    {t v : T} (pole : E (B*g N y (k+1)) t) (regular : E (cutoffCoeff N y r) v) :
    E (B*cutoffCoeff N y (2^(k+1)-1+r)) (if 2∣r then t*v else 0) := by
  obtain ⟨v₀,h⟩:=desingularized_cutoff rel ch N y k reg r small
  have z:=rel.mul zb h
  rw [zero_mul] at z
  by_cases ev:2∣r
  · rw [if_pos ev,mul_add,←mul_assoc B (g N y (k+1))] at z
    have a:=rel.add z (rel.mul pole regular)
    rw [add_assoc,same_twice ch,add_zero,zero_add] at a
    rw [if_pos ev];exact a
  · rw [if_neg ev,add_zero] at z;rw [if_neg ev];exact z

include rel in
/-- The actual degree-k pole of the strict singleton generating function,
at every weight 2^k+e in its first singular interval. -/
theorem singleton_residue (ch : (1:S)+1=0) (N : Nodes S 2) (y : S) (a Y : T)
    (at₀ : E N.t a) (var : E y Y) (charT : (1:T)+1=0) (fr : Frobenius T 2)
    (u : Nat→T) {k : Nat} (lo : ∀i,i<k→E (N.inv i) (u i)) (orbit : powK a (2^(k+1))=a)
    (e : Nat) (odd : ¬2∣e) (cap : e+1<2^(k+1)-1) :
    ∃v,E (cutoffCoeff N y (e+1)) v ∧
    E (bracket 2 N.t (k+1)*cutoffCoeff N y (2^(k+1)+e))
      ((powK (invPowers u k) 2*linearFactors a Y (k+1))*v) := by
  let B:=bracket 2 N.t (k+1)
  have zb:E B 0:=by
    have h:=map_diff rel (map_pow rel at₀ (2^(k+1))) at₀ charT
    rw [orbit,same_twice charT] at h
    change E (iterate 2 N.t (k+1)-N.t) 0;rw [iterate_power];exact h
  have low (i : Nat) (p:0<i) (s:i<k+1) : ∃z,E (g N y i) z:=
    ⟨_,rel.mul (invD_relation rel N u i (fun j hj=>lo j (by omega))) (numerator_relation rel N y a Y at₀ var charT fr i)⟩
  have high:E (B*g N y (k+1)) (powK (invPowers u k) 2*linearFactors a Y (k+1)):=by
    have h:=rel.mul (map_pow rel (invD_relation rel N u k lo) 2) (numerator_relation rel N y a Y at₀ var charT fr (k+1))
    rw [orbit] at h
    have unit:B*N.inv k=1:=N.unit k
    have id:B*g N y (k+1)=powK (invD N k) 2*numerator 2 N.t y (k+1):=by
      rw [g,invD];calc _=(B*N.inv k)*(powK (invD N k) 2*numerator 2 N.t y (k+1)) := by ac_rfl
                        _=_ := by rw [unit,one_mul]
    rw [id];exact h
  obtain ⟨v,hv⟩:=regular_cutoff rel N y (k+1) low (e+1) cap
  have z:=general_cutoff_residue rel ch N y B k (e+1) cap zb low high hv
  rw [if_pos (by omega : 2∣e+1),show 2^(k+1)-1+(e+1)=2^(k+1)+e by omega] at z
  exact ⟨v,hv,z⟩

include rel in
/-- Every head power-sum interpolant below the first singular node
has a regular specialization. -/
theorem regular_head (N : Nodes S 2) (y : S) (n : Nat)
    (reg : ∀i,0<i→i<n→∃x,E (g N y i) x) (b : Nat) (small : b<2^n) :
    ∃z,E (interpolator N y b) z := by
  induction b using Nat.strongRecOn with
  | ind b ih=>
    rw [interpolator];split
    · exact ⟨1,rel.one⟩
    · apply admissible_sum rel;intro i hi
      split
      · rename_i pos
        have lo:i<n:=by apply Nat.lt_of_not_ge;intro ge;have:=Nat.pow_le_pow_right (by decide : 0<2) ge;omega
        have regular : ∃x,E (g N y i) x:=by
          by_cases z:i=0
          · subst i;rw [g_zero];exact ⟨1,rel.one⟩
          · exact reg i (by omega) lo
        obtain ⟨x,e⟩:=regular;obtain ⟨v,d⟩:=ih (b-2^i) (by omega) (by omega)
        exact ⟨x*v,rel.mul e d⟩
      · exact ⟨0,rel.zero⟩

include rel in
/-- Specializes all four factors in the forcing P_b(G_p+P_p)G_c of a
binary singleton extension, after clearing the first singular bracket. -/
theorem mixed_singleton_residue (ch : (1:S)+1=0) (N : Nodes S 2) (y : S) (a Y : T)
    (at₀ : E N.t a) (var : E y Y) (charT : (1:T)+1=0) (fr : Frobenius T 2)
    (u : Nat→T) {k : Nat} (lo : ∀i,i<k→E (N.inv i) (u i)) (orbit : powK a (2^(k+1))=a)
    (p b e : Nat) (odd : ¬2∣e) (cap : e+1<2^(k+1)-1) (ps : p<2^(k+1)-1) (bs : b<2^(k+1)) :
    ∃Gp Pp Pb V,E (cutoffCoeff N y p) Gp ∧ E (interpolator N y (p-1)) Pp ∧
      E (interpolator N y (b-1)) Pb ∧ E (cutoffCoeff N y (e+1)) V ∧
      E (bracket 2 N.t (k+1)*(interpolator N y (b-1)*
        ((cutoffCoeff N y p+interpolator N y (p-1))*cutoffCoeff N y (2^(k+1)+e))))
        ((powK (invPowers u k) 2*linearFactors a Y (k+1))*(Pb*(V*(Gp+Pp)))) := by
  have low (i : Nat) (p:0<i) (s:i<k+1) : ∃z,E (g N y i) z:=
    ⟨_,rel.mul (invD_relation rel N u i (fun j hj=>lo j (by omega))) (numerator_relation rel N y a Y at₀ var charT fr i)⟩
  obtain ⟨Gp,hg⟩:=regular_cutoff rel N y (k+1) low p ps
  obtain ⟨Pp,hp⟩:=regular_head rel N y (k+1) low (p-1) (by omega)
  obtain ⟨Pb,hb⟩:=regular_head rel N y (k+1) low (b-1) (by omega)
  obtain ⟨V,hv,z⟩:=singleton_residue rel ch N y a Y at₀ var charT fr u lo orbit e odd cap
  refine ⟨Gp,Pp,Pb,V,hg,hp,hb,hv,?_⟩
  have result:=rel.mul hb (rel.mul (rel.add hg hp) z)
  refine Eq.mp ?_ result
  congr 1 <;> ac_rfl

end MZV.ThakurVisibility.BinaryPole
