import ThakurBinaryNonpositiveDepth
import ThakurBinaryAdjacentOrdinary
import ThakurBinaryTailJetAgreement
import ThakurBinaryPositiveTailJets
import ThakurBinaryFilledCoefficients
namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurGauss ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (C:Context K) (size:C.A.elems.length=2)
  (h:C.Direct) (sp:C.SmallSpan) (zr:(C.mzv prime_two (f:=1) size).preserves h) (lr:C.carlitz.preserves h)
local notation "R" => Coefficient C.one C.domain
local instance {T:Type u} [CutoffRing T] (o:(1:T)≠0) (d:DomainLaw T) : CutoffRing (Coefficient o d) := ambientRing o d
include h sp zr lr

/-- A filled short diagonal cannot match a deeper positive-deficit
tail. The former's Taylor coefficient first changes at precisely V-B;
the latter is still constant at that precision. -/
theorem binary_short_filled {P I J:Word} {a b i r g j s d:Nat} {longTag:Bool}
    (short:MeasuredTail I i r g true) (shape:I=2^i::Carlitz.geometric 2 (2^i) r)
    (long:MeasuredTail J j s d longTag) (depth:I.length<J.length) (term:lastOrder I=lastOrder J)
    (pi:Positive I) (pj:Positive J) (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J)
    (fj:DyadicFamily J) (col:FamilyCollision C P I J a b) (above:lastOrder I<a+1+I.sum):False:=by
  let B:=2^i;let V:=2^(r+1)*B;let D:=2^j
  have pb:0<B:=Nat.pow_pos (by decide)
  have pd:0<D:=Nat.pow_pos (by decide)
  have wide:2*B≤V:=Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide:0<2) (show 1≤r+1 by omega))
  have ts:lastOrder I=V:=short.terminal;have tl:lastOrder J=V:=term.symm.trans ts
  have ss:=short.length;have sl:=long.length;have sr:r<s:=by omega
  have dk:D<B:=by
    apply Nat.lt_of_not_ge;intro ge
    have st:=Nat.mul_le_mul_left (2^(r+1)) ge
    have le:=Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_of_lt (by decide:1<2) (show r+1<s+1 by omega)) pd
    change 2^(r+1)*D<2^(s+1)*D at le;have ee:2^(s+1)*D=V:=long.terminal.symm.trans tl
    change V≤2^(r+1)*D at st;omega
  have dg:=C.binary_long_deficit_pos size short long depth term col
  have tag:longTag=false:=by cases longTag with | false=>rfl | true=>have z:=long.filled_gap rfl;omega
  have ni:I≠[]:=List.length_pos_iff.mp (by omega);have nj:J≠[]:=List.length_pos_iff.mp (by omega)
  have sm:I.sum=V:=by have x:=short.mass;rw [short.filled_gap rfl,Nat.add_zero] at x;exact x
  have jm:J.sum+d=V:=long.mass.trans (long.terminal.symm.trans tl)
  have pos:PositiveFamily J:=by
    rcases dyadic_tail_cases fj (by omega) with sat|c|e
    · have eq:=saturated_mass sat;omega
    · exact Or.inl c
    · exact Or.inr e
  obtain ⟨B',g',typ,_,_,_,mass,iff,Q,rq,coeff⟩:=binary_positive_tail_jet C.one C.domain C.A size C.large pos
  have typF:typ=false:=by cases typ with
                           | false=>rfl
                           | true=>have z:=(iff rfl).1;omega
  have dg':g'=d:=by omega
  have dB:d<B:=by have v:=long.small;change 2*d≤D at v;omega
  have suffixes:∀U T,I=U++T→T≠[]→Weak.Eulerian C.A T:=fun _ _ eq _=>C.mzv_eulerian_suffix prime_two (f:=1) size h sp zr lr pi eq ei
  obtain ⟨S,rs⟩:=strict_cutoffs C.one C.domain C.A prime_two (f:=1) size C.large I pi suffixes
  have V' : 2*B*2^r=V:=by dsimp only [V];rw [Nat.pow_succ];ac_rfl
  have geo:word 2 (2*B) B r=Carlitz.geometric 2 B r:=by rw [geometric_suffix];rfl
  have imp:=filled_head_coefficient C.one C.domain C.A size C.large (g:=B) ⟨i,rfl⟩ 0 (by decide) r a S
  simp only [Nat.pow_zero,Nat.one_mul,V',geo,←show I=B::Carlitz.geometric 2 B r from shape] at imp
  have sc:=filled_coefficient_embedding C.one C.domain C.A size (by omega:B<V) _ (imp (sm ▸ rs))
  have lc:=coeff b;rw [typF,tl,dg'] at lc
  change ((firstChart C.one C.domain).cast (headPoly C.one C.domain C.large b*Q)).coeff V=(incl C.one C.domain).cast (reciprocalGap (V-d)) at lc
  have agr:=C.binary_tail_jet_agreement size h sp zr lr pi pj ni nj ei ej S Q rs rq (ts ▸ above) col _ _ sc lc
  apply filled_jet_distinct C.one pb wide dB false (by intro f;cases f)
  intro n le;change (filledCoefficient (K:=K) V B).coeff n=(reciprocalGap (K:=K) (V-d)).coeff n
  apply agr n
  have ls:=short.first;change level I+0=V at ls
  have ll:=long.first;rw [tag] at ll;change level J+D=2^(s+1)*D at ll
  have full:2^(s+1)*D=V:=long.terminal.symm.trans tl
  exact Nat.lt_min.mpr ⟨by omega,by omega⟩

/-- The two-tail unequal-depth comparison, including the exceptional
families and every common prefix, under the standard four algebraic inputs. -/
theorem binary_deep_unequal {P I J:Word} {a b:Nat}
    (fi:DyadicFamily I) (fj:DyadicFamily J) (two:2≤I.length) (depth:I.length<J.length)
    (term:lastOrder I=lastOrder J) (pi:Positive I) (pj:Positive J)
    (ei:Weak.Eulerian C.A I) (ej:Weak.Eulerian C.A J) (col:FamilyCollision C P I J a b):False:=by
  have above:=C.binary_unequal_positive_excess size h sp zr lr fi fj two depth term col
  obtain ⟨i,r,g,b₁,t₁,shape⟩:=binary_tail_table_with_shape fi two
  obtain ⟨j,s,d,b₂,t₂⟩:=binary_tail_table fj (by omega)
  have dg:=C.binary_long_deficit_pos size t₁ t₂ depth term col
  have b₂f:b₂=false:=by cases b₂ with | false=>rfl | true=>have z:=t₂.filled_gap rfl;omega
  subst b₂;cases b₁ with
  | true=>exact C.binary_short_filled size h sp zr lr t₁ (shape rfl) t₂ depth term pi pj ei ej fj col above
  | false=>exact C.binary_ordinary_above size h sp zr lr t₁ t₂ depth term pi pj ei ej col above

end MZV.ValueAlgebra.Context
