import ThakurBinaryPoleProduct

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues PacketCoefficients TerminalLucas
open MZV.Carlitz.Analytic (Bounded)
variable {S : Type u} {T : Type v} [CutoffRing S] [CutoffRing T]
variable {E : S→T→Prop} (rel : RingRelation E)

def EqCoeffs (E : S→T→Prop) (F : Series S) (G : Series T) := ∀i,E (F.coeff i) (G.coeff i)

private theorem factor_coeff {U : Type w} [CutoffRing U] (a : U) (w : Nat) (H : Series U) (i : Nat) :
    ((Lift a+X w)*H).coeff i=a*H.coeff i+(if w≤i then H.coeff (i-w) else 0) := by
  rw [add_mul];change (Lift a*H).coeff i+(monomial w (1:U)*H).coeff i=_
  rw [lift_coeff,monomial_mul_coeff]
  by_cases h:w≤i <;> simp only [h,if_true,if_false,one_mul]

private theorem rearrange {U : Type w} [CutoffRing U] {a b c : U} (h:a+b=c) : b=c-a := by
  rw [←h,sub_eq_add_neg,add_comm a,add_assoc,add_neg,add_zero]

include rel in
/-- Top-down descent for a monic additive gauge. A rational solution of degree
strictly below w specializes whenever its forcing does, with a freely chosen
constant. The proof recovers each coefficient at degree w+i. -/
theorem transfer (fn : ∀{x t v},E x t→E x v→t=v) {a : S} {b : T} (ab : E a b)
    {w : Nat} (wp : 0<w) (H F : Series S) (G : Series T) (r : S)
    (bh : Bounded H (w-1)) (eq : spread 2 H+(Lift a+X w)*H=F+Lift r) (fg : EqCoeffs E F G) :
    ∃J : Series T,∃c,Bounded J (w-1) ∧ spread 2 J+(Lift b+X w)*J=G+Lift c := by
  have above (i : Nat) (le:w≤i) : H.coeff i=0:=bh i (by omega)
  have regular (d i : Nat) (di:w≤i+d) : ∃t,E (H.coeff i) t:=by
    induction d generalizing i with
    | zero=>rw [above i (by omega)];exact ⟨0,rel.zero⟩
    | succ d ih=>
      by_cases large:w≤i
      · rw [above i large];exact ⟨0,rel.zero⟩
      have next:∃v,E ((spread 2 H).coeff (w+i)) v:=by
        change ∃v,E (if (w+i)%2=0 then H.coeff ((w+i)/2) else 0) v
        split
        · apply ih;omega
        · exact ⟨0,rel.zero⟩
      obtain ⟨v,nv⟩:=next
      have co:=congrArg (fun z:Series S=>z.coeff (w+i)) eq
      change (spread 2 H).coeff (w+i)+((Lift a+X w)*H).coeff (w+i)=F.coeff (w+i)+(if w+i=0 then r else 0) at co
      rw [factor_coeff,above _ (by omega),mul_zero,zero_add,if_pos (by omega),if_neg (by omega),add_zero,
        show w+i-w=i by omega] at co
      have h:=rel.add (fg (w+i)) (rel.neg nv)
      refine ⟨G.coeff (w+i)+ -v,?_⟩
      rw [rearrange co,sub_eq_add_neg];exact h
  let J : Series T:=⟨fun i=>Classical.choose (regular w i (by omega))⟩
  have rep (i : Nat) : E (H.coeff i) (J.coeff i):=Classical.choose_spec (regular w i (by omega))
  let B:=spread 2 J+(Lift b+X w)*J
  have bd : Bounded J (w-1):=by
    intro i hi;have h:=rep i;rw [bh i hi] at h;exact fn h rel.zero
  have each (i : Nat) (nz:i≠0) : B.coeff i=G.coeff i:=by
    have shift : E ((spread 2 H).coeff i) ((spread 2 J).coeff i):=by
      change E (if i%2=0 then _ else 0) (if i%2=0 then _ else 0)
      split <;> first | exact rep _ | exact rel.zero
    have term : E (((Lift a+X w)*H).coeff i) (((Lift b+X w)*J).coeff i):=by
      rw [factor_coeff,factor_coeff];apply rel.add (rel.mul ab (rep i));split <;> first | exact rep _ | exact rel.zero
    have h:=rel.add shift term
    change E ((spread 2 H+(Lift a+X w)*H).coeff i) (B.coeff i) at h
    rw [eq] at h;change E (F.coeff i+(if i=0 then r else 0)) _ at h;rw [if_neg nz,add_zero] at h
    exact fn h (fg i)
  refine ⟨J,B.coeff 0-G.coeff 0,bd,?_⟩
  apply Series.ext;funext i
  change B.coeff i=G.coeff i+(if i=0 then B.coeff 0-G.coeff 0 else 0)
  by_cases z:i=0
  · subst i;rw [if_pos rfl,add_comm,sub_plus]
  · rw [if_neg z,add_zero];exact each i z

end MZV.ThakurVisibility.BinaryPole
