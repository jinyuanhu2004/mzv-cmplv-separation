import ThakurWeightTrace
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {E:Type u} [CutoffRing E]
private local instance {S:Type v} [CutoffRing S]:Std.Associative (fun a b:S=>a*b) := ⟨mul_assoc⟩
private local instance {S:Type v} [CutoffRing S]:Std.Commutative (fun a b:S=>a*b) := ⟨mul_comm⟩

private theorem pell_succ (q d:Nat):q+ellDegree q d*q=ellDegree q (d+1):=by
  induction d with
  | zero=>simp [ellDegree]
  | succ d ih=>
    change q+(q^(d+1)+ellDegree q d)*q=q^(d+1+1)+(q^(d+1)+ellDegree q d)
    rw [ellDegree] at ih;rw [Nat.add_mul,Nat.pow_succ q (d+1)];omega

theorem even_lead_forms {q:Nat} (fr:Frobenius E q) (char:(1:E)+1=0) (z:E) (d:Nat):
    (∀i,i≤d→leadAt z q d i=powK z (ellDegree q i)) ∧
    ∀j,leadAt z q d (d+j)=powK z (q^j*ellDegree q d)*residueGAt (1-z) q j := by
  have flip (a:E):-a=a:=by
    have e:=congrArg (·*a) char;change (1+1)*a=(0:E)*a at e
    rw [add_mul,one_mul,zero_mul] at e;exact (neg_unique e).symm
  have below (i:Nat) (cap:i≤d):leadAt z q d i=powK z (ellDegree q i):=by
    induction i with
    | zero=>rfl
    | succ i ih=>
      have lt:=Nat.pow_lt_pow_of_lt fr.size (show i+1<d+1 by omega)
      rw [leadAt,if_neg (Nat.not_le_of_lt lt),if_pos (Nat.le_of_lt lt),sub_eq_add_neg,zero_add,flip,ih (by omega),pow_iters,←FieldMoments.pow_add,pell_succ]
  refine ⟨below,?_⟩
  intro j;induction j with
  | zero=>simp only [Nat.add_zero,Nat.pow_zero,Nat.one_mul,residueGAt,mul_one];exact below d (by omega)
  | succ j ih=>
    rw [show d+(j+1)=d+j+1 by omega,leadAt,ih,pow_mul,pow_iters,show q^j*ellDegree q d*q=q^(j+1)*ellDegree q d by rw [Nat.pow_succ];ac_rfl]
    cases j with
    | zero=>
      rw [Nat.add_zero,if_pos (Nat.le_refl _),if_pos (Nat.le_refl _),residueGAt,pow_one_base,mul_one,residueGAt,Nat.pow_one,pow_sub fr,pow_one_base,mul_comm]
    | succ j=>
      have lt:=Nat.pow_lt_pow_of_lt fr.size (show d+1<d+(j+1)+1 by omega)
      rw [if_pos (Nat.le_of_lt lt),if_neg (Nat.not_le_of_lt lt),sub_eq_add_neg,neg_zero,add_zero,one_mul,residueGAt,residueGAt,pow_iters,Nat.pow_succ q (j+1)]

def unitWeights (q:Nat) (U V:E) (i:Nat):=powK (powK V q) (q^i)*residueGAt (1-powK U (q-1)) q i

private theorem power_strip {u x:E} (un:u*x=1) {a b c:Nat} (sum:a=b+c):
    powK u a*powK x c=powK u b := by
  rw [sum,FieldMoments.pow_add,mul_assoc,←pow_mul,un,pow_one_base,mul_one]

theorem unit_lead {q:Nat} (fr:Frobenius E q) (char:(1:E)+1=0) (u x:E) (un:u*x=1) (d i:Nat):
    leadAt (powK u (q-1)) q d i=powK (powK u q) (q^i)*unitWeights q u x (i-d) := by
  let P:=even_lead_forms fr char (powK u (q-1)) d
  have cost (j:Nat):q*q^j=(q-1)*ellDegree q j+q:=(ell_cost fr.size j).symm
  by_cases le:i≤d
  · rw [P.1 i le,pow_iters,unitWeights,Nat.sub_eq_zero_of_le le,Nat.pow_zero,residueGAt,mul_one,pow_iters,pow_iters,Nat.mul_one]
    exact (power_strip un (cost i)).symm
  · let j:=i-d
    have e:i=d+j:=by dsimp[j];omega
    have formula:=P.2 j;rw [←e] at formula
    rw [formula,unitWeights,←mul_assoc,pow_iters,pow_iters,pow_iters]
    congr 1
    apply Eq.symm;apply power_strip un
    have mul:=congrArg (·*q^j) (cost d)
    change q*q^i=(q-1)*(q^j*ellDegree q d)+q*q^j
    rw [e,Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm (q^j),←Nat.mul_assoc]
    simpa only [Nat.add_mul] using mul

theorem normalized_linear_lead {q:Nat} (char:(1:E)+1=0) (d:Nat) : linearLead q (fun _=> (1:E)) d=1:=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [linearLead,ih];simp only [mul_one,pow_one_base]
    exact (neg_unique char).symm

end MZV.ThakurGauss
