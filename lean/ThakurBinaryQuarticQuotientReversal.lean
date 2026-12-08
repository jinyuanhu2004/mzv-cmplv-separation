import ThakurBinaryQuarticQuotient
namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzCanonical CarlitzInterpolation CarlitzResidues BinaryPrime BinaryShape
open Carlitz.Analytic (Bounded bounded_X bounded_add bounded_mul Xcoeff)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K]
private local instance {U : Type w} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type w} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

private theorem shift_coeff (k i:Nat) (F:Series K) : (X k*F).coeff i=if k≤i then F.coeff (i-k) else 0:=by
  change (monomial k 1*F).coeff i=_;rw [monomial_mul_coeff];simp only [one_mul]

private theorem rev_shift (F:Series K) (m k:Nat) : reverseAt (m+k) (X k*F)=reverseAt m F:=by
  apply Series.ext;funext i
  change (if i≤m+k then (X k*F).coeff (m+k-i) else 0)=if i≤m then F.coeff (m-i) else 0
  rw [shift_coeff]
  by_cases le:i≤m
  · rw [if_pos le,if_pos (by omega),if_pos (by omega),show m+k-i-k=m-i by omega]
  · rw [if_neg le];by_cases lt:i≤m+k
    · rw [if_pos lt];by_cases z:k=0
      · omega
      · rw [if_neg (by omega)]
    · rw [if_neg lt]

private theorem rev_pad (F:Series K) {m:Nat} (bd:Bounded F m) (p:Nat):
    reverseAt (m+p) F=X p*reverseAt m F:=by
  apply Series.ext;funext i;rw [shift_coeff]
  change (if i≤m+p then F.coeff (m+p-i) else 0)=if p≤i then (if i-p≤m then F.coeff (m-(i-p)) else 0) else 0
  by_cases hi:i≤m+p
  · rw [if_pos hi];by_cases low:p≤i
    · rw [if_pos low,if_pos (by omega),show m+p-i=m-(i-p) by omega]
    · rw [if_neg low,bd _ (by omega)]
  · rw [if_neg hi,if_pos (by omega),if_neg (by omega)]

private theorem rev_add (F G:Series K) (m:Nat):reverseAt m (F+G)=reverseAt m F+reverseAt m G:=by
  apply Series.ext;funext i
  change (if i≤m then F.coeff (m-i)+G.coeff (m-i) else 0)=
    (if i≤m then F.coeff (m-i) else 0)+(if i≤m then G.coeff (m-i) else 0)
  split <;> first | rfl | exact (zero_add _).symm

theorem reverse_bracket (m d:Nat) (dp:0<d) (F:Series K) (bd:Bounded F m) :
    reverseAt (m+d) ((X d+X 1)*F)=(1+X (d-1))*reverseAt m F:=by
  rw [add_mul,rev_add,rev_shift,show m+d=m+1+(d-1) by omega,rev_pad _ (bounded_mul (bounded_X 1) bd |> (fun v=>by rw [Nat.add_comm] at v;exact v)) (d-1),
    rev_shift,add_mul,one_mul]

private theorem bracket_series (n:Nat) : (factor (Polynomial.Z:Poly K) n).val=X (2^n)+X 1:=by
  change (@Polynomial.incl K _).cast (powK Polynomial.Z (2^n)+Polynomial.Z)=_;rw [Polynomial.incl.add,Polynomial.incl.pow]
  change powK (X 1) (2^n)+X 1=_;rw [Xpow,Nat.one_mul]

def lowerReversed (K:Type u) [CutoffRing K] : Nat→Series K
  | 0=>1
  | i+1=>(1+X (2^(i+1)-1))*lowerReversed K i

private theorem dy_le (j:Nat):2≤2^(j+1):=Nat.pow_le_pow_right (by decide:0<2) (show 1≤j+1 by omega)

private theorem low_step (j:Nat) : 2^(j+1+1)-2=(2^(j+1)-2)+2^(j+1):=by
  rw [Nat.pow_succ 2 (j+1)];have:=dy_le j;omega

theorem lower_info (n:Nat) :
    (lowerReversed K n).coeff 0=1 ∧ Bounded (lowerReversed K n) (2^(n+1)-2):=by
  induction n with
  | zero=>exact ⟨rfl,bounded_X 0⟩
  | succ n ih=>
    have b:Bounded (1+X (2^(n+1)-1):Series K) (2^(n+1)):=by
      have h:0<2^(n+1):=Nat.pow_pos (by decide:0<2)
      apply bounded_add
      · intro i hi;exact if_neg (by omega : i≠0)
      · intro i hi;exact if_neg (by omega : i≠2^(n+1)-1)
    have x0:(1+X (2^(n+1)-1):Series K).coeff 0=1:=by
      change (1:K)+(if 0=2^(n+1)-1 then 1 else 0)=1;have:=dy_le n;rw [if_neg (by omega),add_zero]
    rw [lowerReversed,mul_constant,x0,ih.1,one_mul,low_step,Nat.add_comm (2^(n+1)-2) (2^(n+1))];exact ⟨rfl,bounded_mul b ih.2⟩

theorem reverse_lower (one:(1:K)≠0) (hd:DomainLaw K) (n w:Nat) (F:Series K) (bd:Bounded F w) :
    reverseAt (w+(2^(n+1)-2)) ((initialProduct (Polynomial.Z:Poly K) n).val*F)=lowerReversed K n*reverseAt w F:=by
  induction n with
  | zero=>rw [initialProduct,lowerReversed,Nat.zero_add];change reverseAt (w+0) (1*F)=1*reverseAt w F;rw [one_mul,one_mul,Nat.add_zero]
  | succ n ih=>
    let J:=(initialProduct (Polynomial.Z:Poly K) n).val
    have small:Bounded (J*F) (w+(2^(n+1)-2)):=by rw [Nat.add_comm];exact bounded_mul (top_product one hd n).1 bd
    rw [initialProduct,lowerReversed];change reverseAt _ ((J*(factor (Polynomial.Z:Poly K) (n+1)).val)*F)=_
    rw [bracket_series,show J*(X (2^(n+1))+X 1)*F=(X (2^(n+1))+X 1)*(J*F) by ac_rfl,low_step,←Nat.add_assoc,
      reverse_bracket _ _ (Nat.pow_pos (by decide:0<2)) _ small,show reverseAt _ (J*F)=lowerReversed K n*reverseAt w F from ih,mul_assoc]

theorem quotient_reversal (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {n:Nat} (large:3≤n) (van:∀P:Place K n,quarticTest P.α (2^(n-2))=0)
    (bf:Bounded (quarticTest (Polynomial.Z:Poly K) (2^(n-2))).val (8*(2^(n-2)-1))) :
    let N:=2^n;let S:=2^(n/2+1)-2;let w:=8*(2^(n-2)-1)
    ∃A₀:Series K,Bounded A₀ (N+S-8) ∧
      (1+X (N-1))*A₀=lowerReversed K (n/2)*reverseAt w (quarticTest (Polynomial.Z:Poly K) (2^(n-2))).val:=by
  let N:=2^n;let S:=2^(n/2+1)-2;let m:=2^(n-2);let w:=8*(m-1);let t:=N+S-8
  let Z:Poly K:=Polynomial.Z;let f:=quarticTest Z m;let C:=initialProduct Z (n/2)
  have sl:2^(n-2)*4=N:=by rw [←show 2^2=4 from rfl,←Nat.pow_add,show n-2+2=n by omega]
  have lm:2≤m:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤n-2 by omega)
  have comb:w+S=t+N:=by dsimp[t,w,m] at *;omega
  obtain ⟨Y,eq⟩:=quartic_quotient A one hd size (by omega) m van
  change C*f=factor Z n*Y at eq
  have source:Bounded (C.val*f.val) (w+S):=by rw [Nat.add_comm];exact bounded_mul (top_product one hd (n/2)).1 bf
  have yt:Bounded Y.val t:=by
    by_cases z:Y=0
    · rw [z];intro i _;rfl
    obtain ⟨i,bi,non⟩:=top_index Y z
    have hf:=top_factor one n (by omega)
    have live:=PowerSumDegree.product_top_nonzero hd hf.1 hf.2 bi non
    have eq':C.val*f.val=(factor Z n).val*Y.val:=congrArg Subtype.val eq
    have lb:i≤t:=by
      apply Nat.le_of_not_gt;intro e
      exact live (eq' ▸ source (N+i) (by omega))
    exact fun j jj=>bi j (by omega)
  let K₀:=reverseAt t Y.val
  refine ⟨K₀,fun i hi=>if_neg (by omega),?_⟩
  have ev:=congrArg (fun P:Poly K=>reverseAt (w+S) P.val) eq
  change reverseAt (w+S) (C.val*f.val)=reverseAt (w+S) ((factor Z n).val*Y.val) at ev
  rw [show reverseAt (w+S) (C.val*f.val)=lowerReversed K (n/2)*reverseAt w f.val from reverse_lower one hd (n/2) w f.val bf,
    comb,bracket_series,reverse_bracket _ _ (Nat.pow_pos (by decide:0<2)) _ yt] at ev;exact ev.symm

end MZV.ThakurVisibility.BinaryPole
