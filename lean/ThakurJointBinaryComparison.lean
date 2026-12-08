import ThakurBinaryClassification
import ThakurLargerResidualPairs
import UnconditionalOrders

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz WordCuts

def lastOrder (T : Word) : Nat := Terminal.terminalOrder 2 2 (T.getLastD 0)

private theorem last_snoc (U : Word) (c : Nat) : (U++[c]).getLastD 0=c := by simp

theorem lastOrder_snoc (U : Word) (c : Nat) : lastOrder (U++[c])=Terminal.terminalOrder 2 2 c := by
  rw [lastOrder,last_snoc]

theorem saturated_mass {T : Word} (s : SaturatedTerminal T) : T.sum=lastOrder T := by
  obtain ⟨U,c,rfl,e⟩:=s;rw [lastOrder_snoc];exact e

def PositiveFamily (T : Word) : Prop :=
  (∃b k d,b<k ∧ T=(2^k-2^b)::geometric 2 (2^k) d) ∨
    ∃b k,b<k ∧ T=[2^k,3*2^k-2^b]

theorem positive_mass {T : Word} (fam : PositiveFamily T) : ∃i,T.sum+2^i=lastOrder T := by
  rcases fam with ⟨b,k,d,lt,rfl⟩|⟨b,k,lt,rfl⟩
  · obtain ⟨U,split,_⟩:=geometric_last (2^k) d
    have g:=geometric_weight (q:=2) (by decide) (2^k) d
    have lead : 2^b≤2^k:=Nat.pow_le_pow_right (by decide) (by omega)
    have order : lastOrder ((2^k-2^b)::geometric 2 (2^k) d)=2*(2^d*2^k):=by
      rw [split,← List.cons_append,lastOrder_snoc,←Nat.pow_add,Terminal.terminalOrder_power (by decide) (by decide),Nat.pow_add]
    refine ⟨b,?_⟩;rw [order,List.sum_cons]
    simp only [Nat.reduceSub,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at g
    omega
  · have gap : 2^b<2^k:=Nat.pow_lt_pow_of_lt (by decide) lt
    have pos : 0<2^k:=Nat.pow_pos (by decide)
    have lo : 2^(k+1)≤3*2^k-2^b:=by rw [Nat.pow_succ];omega
    have hi : 3*2^k-2^b<2^(k+1+1):=by have bd:=Nat.sub_le (3*2^k) (2^b);rw [Nat.pow_succ,Nat.pow_succ];omega
    have t:=terminal_binary lo hi
    change Terminal.terminalOrder 2 2 (3*2^k-2^b)=_ at t
    refine ⟨b,?_⟩;change 2^k+(3*2^k-2^b+0)+2^b=Terminal.terminalOrder 2 2 (3*2^k-2^b)
    rw [t,Nat.pow_succ];omega

theorem classified_mass {T : Word} (pos : Positive T) (fam : DyadicFamily T) :
    T.sum≤lastOrder T := by
  by_cases deep : 2≤T.length
  · rcases dyadic_tail_cases fam deep with sat|canon|exc
    · exact Nat.le_of_eq (saturated_mass sat)
    · obtain ⟨_,v⟩:=positive_mass (T:=T) (Or.inl canon);exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq v)
    · obtain ⟨_,v⟩:=positive_mass (T:=T) (Or.inr exc);exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq v)
  · cases T with
    | nil=>simp
    | cons c U=>
      cases U with
      | cons x U=>simp at deep
      | nil=>
        obtain ⟨i,lo,hi⟩:=highest_unit (p:=2) (by decide) (pos c (by simp))
        change c+0≤Terminal.terminalOrder 2 2 c
        rw [terminal_binary lo hi];rw [Nat.pow_succ] at hi;omega

end MZV.ThakurVisibility.BinaryShape
namespace MZV.ValueAlgebra.Context
open Thakur Carlitz FieldMoments CutoffRing Joint WordCuts ThakurGauss ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (C : Context K)
variable (size : C.A.elems.length=2^1) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv prime_two size).preserves h) (lr : C.carlitz.preserves h)
include h sp zr lr

private theorem binary_collision {P I J : Word} {a b : Nat} (neq : a≠b)
    (pp : Positive P) (pi : Positive I) (pj : Positive J) (wt : a+1+I.sum=b+1+J.sum)
    (ei : Weak.Eulerian C.A I) (ej : Weak.Eulerian C.A J)
    (rel : Linked (zeta C.A) (P++(a+1)::I) (P++(b+1)::J)) : FamilyCollision C P I J a b := by
  have dir {U V : Word} (l : Linked (zeta C.A) U V) : Ordered (zeta C.A) U V:=by
    rcases l.2.2.2.2 with yes|⟨c,nz,e⟩
    · exact yes
    · exact scaled_reverse C.one C.domain C.A C.large nz e
  obtain ⟨c,nz,eq⟩:=dir rel
  obtain ⟨z,uz,eq'⟩:=dir rel.symm
  exact ⟨neq,wt,pp,rel,⟨c,nz,C.strict_residual_of_euler prime_two size h sp zr lr (by omega) (by omega) pi pj pp wt ei ej eq⟩,
    ⟨z,uz,C.strict_residual_of_euler prime_two size h sp zr lr (by omega) (by omega) pj pi pp wt.symm ej ei eq'⟩⟩

private theorem binary_profile {W : Word} (pw : Positive W) (ne : W≠[]) (eu : Weak.Eulerian C.A W) :
    TerminalProfile C.A 2 W (lastOrder W) := by
  have split {T : Word} (nt : T≠[]) : ∃U c,T=U++[c] := by
    induction T with
    | nil=>exact False.elim (nt rfl)
    | cons t T ih=>
      by_cases z:T=[]
      · exact ⟨[],t,by rw [z];rfl⟩
      · obtain ⟨V,x,eq⟩:=ih z;exact ⟨t::V,x,by rw [eq];rfl⟩
  obtain ⟨U,c,s⟩:=split ne
  have card : C.A.elems.length=2:=size
  exact ⟨U,c,by simpa only [card,Nat.reduceSub,Nat.one_mul] using s,
    by rw [s,lastOrder_snoc,card],pw,fun _ _ cut _=>C.mzv_eulerian_suffix prime_two size h sp zr lr pw cut eu⟩

/-- After a first unequal head, both tails have the same terminal order.
The tail following the larger head has strictly positive deficit. -/
theorem binary_collision_deficit {P I J : Word} {a b : Nat} (lt : a<b)
    (pi : Positive I) (pj : Positive J) (ni : I≠[]) (nj : J≠[])
    (ei : Weak.Eulerian C.A I) (ej : Weak.Eulerian C.A J) (col : FamilyCollision C P I J a b) :
    lastOrder I=lastOrder J ∧ J.sum<lastOrder J ∧ (J.length=1 ∨ PositiveFamily J) := by
  obtain ⟨c,nz,line⟩:=col.forward
  have ord:=terminal_profiles_equal C.one C.domain C.A prime_two size C.large
    (C.binary_profile size h sp zr lr pi ni ei) (C.binary_profile size h sp zr lr pj nj ej) a b col.weight c nz line
  have mi:=classified_mass pi (C.mzv_binary_family size h sp zr lr pi ni ei)
  have gap : J.sum<lastOrder J:=by have:=col.weight;omega
  refine ⟨ord,gap,?_⟩
  by_cases deep : 2≤J.length
  · rcases dyadic_tail_cases (C.mzv_binary_family size h sp zr lr pj nj ej) deep with sat|canon|exc
    · exact False.elim ((Nat.ne_of_lt gap) (saturated_mass sat))
    · exact Or.inr (Or.inl canon)
    · exact Or.inr (Or.inr exc)
  · left;have nz : J.length≠0:=fun e=>nj (List.length_eq_zero_iff.mp e);omega

/-- Binary separation reduces to the positive-deficit families opposite the
larger head, together with the case of a singleton on that side. -/
theorem joint_binary_of_deficit_comparisons
    (visibility : ∀{W : Word},Positive W→W≠[]→(C.mzv prime_two size).hidden W→Weak.Eulerian C.A W)
    (compare : ∀{P I J : Word} {a b : Nat},a<b→Positive I→Positive J→I≠[]→J≠[]→
      (1<I.length ∨ 1<J.length)→DyadicFamily I→(J.length=1 ∨ PositiveFamily J)→
      Weak.Eulerian C.A I→Weak.Eulerian C.A J→lastOrder I=lastOrder J→J.sum<lastOrder J→
      FamilyCollision C P I J a b→False) :
    Separation (zeta C.A) ∧ Separation (Carlitz.li (K:=K) C.A.elems.length) := by
  have suffix {W U T : Word} (pw : Positive W) (hidden : (C.mzv prime_two size).hidden W)
      (cut : W=U++T) (nt : T≠[]) : (C.mzv prime_two size).hidden T := by
    have nw : W≠[]:=fun z=>nt (List.append_eq_nil_iff.mp (cut.symm.trans z)).2
    exact C.mzv_hidden_suffix_of_euler prime_two size h sp zr lr pw cut nt (visibility pw nw hidden)
  apply C.joint_from_value_relations prime_two size h (C.li_spans sp) lr (C.mzv_spans prime_two size sp) zr suffix
  intro P a b I J pp pa ab pi pj wt ni nj deep hi hj link
  cases a with
  | zero=>omega
  | succ a=>
    cases b with
    | zero=>omega
    | succ b=>
      have ei:=visibility pi ni hi.2
      have ej:=visibility pj nj hj.2
      have lt:a<b:=by omega
      have col:=C.binary_collision size h sp zr lr (Nat.ne_of_lt lt) pp pi pj wt ei ej link
      obtain ⟨ord,gap,form⟩:=C.binary_collision_deficit size h sp zr lr lt pi pj ni nj ei ej col
      exact compare lt pi pj ni nj deep (C.mzv_binary_family size h sp zr lr pi ni ei) form ei ej ord gap col

end MZV.ValueAlgebra.Context
