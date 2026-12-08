import ThakurRankLeading
import CarlitzPellarin
import CarlitzBaseChange
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients Packets GeneralGrowth CarlitzPellarin
variable {E:Type u} {T:Type v} [CutoffRing E] [CutoffRing T]

private theorem lin_map (V:ScalarMap E T) (q:Nat) (A:Nat→E) (z:E) (N:Nat) :
    V.cast (linear q A z N)=linear q (fun i=>V.cast (A i)) (V.cast z) N := by
  induction N with
  | zero=>exact V.zero
  | succ N ih=>change V.cast (linear q A z N+A N*iterate q z N)=_ ;rw [V.add,V.mul,ih,map_iter];rfl

private theorem geo_map (V:ScalarMap E T) (x:E) (n:Nat):V.cast (geometric x n)=geometric (V.cast x) n:=by
  induction n with
  | zero=>exact V.one
  | succ n ih=>change V.cast (1+x*geometric x n)=_;rw [V.add,V.one,V.mul,ih];rfl

private theorem kernel_mod (V:ScalarMap E T) {q:Nat} (hq:1<q) {b:Nat→E} (van:∀i,V.cast (b i)=0) (d:Nat) (z:E) :
    V.cast (kernel q b d z)=powK (V.cast z) (q^d):=by
  induction d generalizing z with
  | zero=>simp [kernel,powK,mul_one]
  | succ d ih=>rw [kernel,map_sub,V.pow,V.mul,V.pow,ih,ih,van,
    pow_zero_base (Nat.pow_pos (by omega)),pow_zero_base (by omega),zero_mul,sub_eq_add_neg,neg_zero,add_zero,pow_iters,Nat.pow_succ]

private theorem test_mod (V:ScalarMap E T) {q:Nat} (hq:1<q) {b:Nat→E} (van:∀i,V.cast (b i)=0) (d:Nat) (z:E) :
    V.cast (latticeTest q b d z)=powK (V.cast z) (q^d-1):=by
  induction d with
  | zero=>exact V.one
  | succ d ih=>
    rw [latticeTest,V.mul,V.pow,kernel_mod V hq van,ih,pow_iters,←FieldMoments.pow_add]
    congr 1
    have eq:q^d*(q-1)+q^d=q^(d+1):=by rw [←Nat.mul_succ,show (q-1).succ=q by omega,Nat.pow_succ]
    have pos:=Nat.pow_pos (n:=d) (show 0<q by omega);omega

private theorem scalar_s (C:ScalarMap E T) (x:E) : (BaseChange.seriesMap C).cast (constants.cast x)=constants.cast (C.cast x):=
  BaseChange.mono C 0 x

theorem origin_subsample {q:Nat} (hq:1<q) (d t N n:Nat) {b:Nat→Series E} (bo:∀i,(b i).coeff 0=0)
    (W:Nat→Series E) :
    let F:=fun z:Series (Series E)=>geometric
      (linear q (fun i=>constants.cast (W i)) (kernel q (fun i=>constants.cast (b i)) d z) N) t
    (((F (X 1)*latticeTest q (fun i=>constants.cast (b i)) d (X 1)).coeff n).coeff 0)=
      (X (q^d-1)*geometric (linear q (fun i=>constants.cast ((W i).coeff 0)) (X (q^d)) N) t).coeff n := by
  let V:ScalarMap (Series (Series E)) (Series E):=BaseChange.seriesMap constantTerm
  have vanish (i:Nat) : V.cast (constants.cast (b i))=0:=by
    rw [show V.cast (constants.cast (b i))=constants.cast ((b i).coeff 0) from scalar_s constantTerm _,bo,constants.zero]
  have var:V.cast (X 1)=X 1:=by dsimp only [V,X];rw [BaseChange.mono,constantTerm.one]
  change (V.cast (_*_)).coeff n=_
  rw [V.mul,test_mod V hq vanish d,var,Xpow,Nat.one_mul,geo_map,lin_map,kernel_mod V hq vanish d,var,Xpow,Nat.one_mul,mul_comm]
  change (X (q^d-1)*geometric (linear q (fun i=>(BaseChange.seriesMap constantTerm).cast (constants.cast (W i))) (X (q^d)) N) t).coeff n=_
  simp only [scalar_s];rfl

/-- Coefficient of z^(Q−1)P(z^Q) in terms of P. This applies over an
arbitrary coefficient ring and includes an explicit divisibility test. -/
theorem sample_index {Q:Nat} (Qp:0<Q) (P:Series E→Series E) (pol:PolyFun E P) (n:Nat) :
    (X (Q-1)*P (X Q)).coeff n=
      if Q∣n+1 then (P (X 1)).coeff ((n+1)/Q-1) else 0 := by
  obtain ⟨g,N,rfl⟩:=pol
  have hv (i:Nat) : (constants.cast (g i)*powK (X Q) i:Series E)=monomial (Q*i) (g i):=by
    rw [Xpow];apply Series.ext;funext n
    change (monomial 0 (g i)*monomial (Q*i) 1).coeff n=_
    rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero];change g i*(if n=Q*i then 1 else 0)=(if n=Q*i then g i else 0)
    split <;> first | exact mul_one _ | exact mul_zero _
  have sub (m:Nat) : (poly g N (X Q)).coeff m=if Q∣m then (poly g N (X 1)).coeff (m/Q) else 0 := by
    induction N with
    | zero=>by_cases e:Q∣m <;> simp only [e,if_true,if_false] <;> rfl
    | succ N ih=>
      change (poly g N (X Q)).coeff m+(constants.cast (g N)*powK (X Q) N).coeff m=if Q∣m then (poly g N (X 1)).coeff (m/Q)+(constants.cast (g N)*powK (X 1) N).coeff (m/Q) else 0
      rw [ih,hv,Xpow,Nat.one_mul,show (constants.cast (g N)*X N:Series E)=monomial N (g N) from by
        apply Series.ext;funext j;change (monomial 0 (g N)*monomial N 1).coeff j=_
        rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero];change g N*(if j=N then 1 else 0)=(if j=N then g N else 0)
        split <;> first | exact mul_one _ | exact mul_zero _]
      by_cases dvd:Q∣m
      · rw [if_pos dvd,if_pos dvd];obtain ⟨u,rfl⟩:=dvd;rw [Nat.mul_div_cancel_left _ Qp]
        change _+(if Q*u=Q*N then _ else _)=_+(if u=N then _ else _)
        simp only [show (Q*u=Q*N)↔u=N from ⟨Nat.eq_of_mul_eq_mul_left Qp,congrArg (Q*·)⟩]
      · have ne:m≠Q*N:=fun e=>dvd ⟨N,e⟩
        rw [if_neg dvd,if_neg dvd];change 0+(if m=Q*N then _ else _)=0;rw [if_neg ne,zero_add]
  rw [show X (K:=E) (Q-1)=monomial (Q-1) 1 from rfl,monomial_mul_coeff]
  by_cases le:Q-1≤n
  · rw [if_pos le,one_mul,sub]
    have e:n+1=Q+(n-(Q-1)):=by omega
    have dv:(Q∣n+1)↔Q∣n-(Q-1):=by rw [e];exact (Nat.dvd_add_iff_right (Nat.dvd_refl _)).symm
    by_cases ok:Q∣n+1
    · rw [if_pos ok,if_pos (dv.mp ok),e,Nat.add_comm Q,Nat.add_div_right _ Qp];simp
    · rw [if_neg ok,if_neg (fun v=>ok (dv.mpr v))]
  · have nd:¬Q∣n+1:=fun h=>by have:=Nat.le_of_dvd (by omega:0<n+1) h;omega
    rw [if_neg le,if_neg nd]

end MZV.ThakurGauss
