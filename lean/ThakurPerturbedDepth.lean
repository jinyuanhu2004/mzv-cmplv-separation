import ThakurTwoNodePeriods
import ThakurOriginEndpoint
namespace MZV.ThakurGauss
open Thakur CutoffRing FieldMoments FiniteFieldAverage Carlitz Joint WordCuts

variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
include one hd
/-- A strictly positive perturbation on a normalized Eulerian double has
q times its size at least (q−1)q^N. In particular it is too large to
occur as the small perturbation of a longer word. -/
theorem normalized_double_perturbation {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1))
    (hq : 2<A.elems.length) (N d : Nat) :
    let q:=A.elems.length;let D:=q^N;let e:=q-1;let c:=e*(q*D)+d
    0<d→d<D→Thakur.Weak.Eulerian A [c]→Thakur.Weak.Eulerian A [e*D,c]→
      e*D≤q*d := by
  dsimp only
  let q:=A.elems.length
  let D:=q^N
  let e:=q-1
  let Q:=q*D
  let a:=e*D
  let c:=e*Q+d
  let L:=D-d
  have qgt : 2<q:=hq
  have qm : q=e+1:=by dsimp [e];omega
  have ep : 0<e:=by dsimp [e];omega
  have dp : 0<D:=Nat.pow_pos (by omega : 0<q)
  have pa : 0<a:=Nat.mul_pos ep dp
  have qp : 0<Q:=Nat.mul_pos (by omega : 0<q) dp
  have pc : 0<c:=Nat.lt_of_lt_of_le (Nat.mul_pos ep qp) (Nat.le_add_right ..)
  have qD : q^(N+1)=Q:=Nat.pow_succ' .. 
  have sq : a+D=Q:=by change e*D+D=q*D;rw [qm,Nat.add_mul,Nat.one_mul]
  have eqQ : e*Q+Q=q*Q:=by rw [qm,Nat.add_mul,Nat.one_mul]
  intro pd small tail full
  change d<D at small
  change Thakur.Weak.Eulerian A [c] at tail
  change Thakur.Weak.Eulerian A [a,c] at full
  have ah : a-1+1=a:=by omega
  let k:=a-1
  have head : k+1+D=q^(N+1):=by rw [qD,←sq];dsimp [k];omega
  have root : e*q^(N+1)≤c+1:=by dsimp [c];rw [qD];omega
  have w : L+(k+1+([].sum+c))=q^(N+2):=by
    change L+(k+1+(0+c))=q^(N+2)
    rw [show q^(N+2)=q*q^(N+1) from Nat.pow_succ' ..,qD]
    dsimp [k,L,c];omega
  have div : e∣k+1+([].sum+c):=by
    change e∣a-1+1+(0+c)
    rw [ah,Nat.zero_add]
    have dv:=full.1
    change e∣a+(c+0) at dv
    simpa only [Nat.add_zero] using dv
  have per : Thakur.Weak.PrefixPeriods A []:=fun u v z ne=>False.elim (ne (List.append_eq_nil_iff.mp z.symm).1)
  have mixed:=strict_mixed A pa full
  have mix : Thakur.Weak.MixedPeriod A [] (k+1) [c]:=by change Thakur.Weak.MixedPeriod A [] (a-1+1) [c];rwa [ah]
  have po : ∃u,D=p^u:=⟨(f+1)*N,by dsimp [D,q];rw [size,Nat.pow_mul]⟩
  obtain ⟨b,hb⟩:=mixed_gap_is_power one hd A hp size hq [] (by simp [Positive]) k c N 0 D L pc per tail mix po
    (by change q^1*D=q^(N+1);rw [Nat.pow_one,qD]) head (by dsimp [L];omega) root w div
  change L=q^b at hb
  have bn : b<N:=by
    by_cases bn:b<N
    · exact bn
    · have le : D≤q^b:=Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [L] at hb;omega
  have le : q*L≤D:=by rw [hb,←Nat.pow_succ'];exact Nat.pow_le_pow_right (by omega) (by omega)
  have add : q*L+q*d=q*D:=by rw [←Nat.mul_add];dsimp [L];rw [Nat.sub_add_cancel (Nat.le_of_lt small)]
  change a≤q*d;change q*L+q*d=Q at add;omega

end MZV.ThakurGauss
