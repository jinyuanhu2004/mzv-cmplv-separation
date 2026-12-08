import ThakurBinaryRankOneRetention
import ThakurSingletonMatched

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
open ThakurVisibility ThakurVisibility.BinaryShape
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "C₀" => coefficientMap (base one hd)
local instance : CutoffRing R := ambientRing one hd
variable (A:Alphabet K) (size:A.elems.length=2)
local notation "q₀" => A.elems.length
omit [CutoffRing K] in
include size in
private theorem binary_large : 1<A.elems.length := by omega
local notation "hq" => binary_large A size
private local instance {L:Type v} [CutoffRing L] : Std.Associative (fun a b:L=>a*b):=⟨mul_assoc⟩
private local instance {L:Type v} [CutoffRing L] : Std.Commutative (fun a b:L=>a*b):=⟨mul_comm⟩

include size one hd
private theorem sign (x:K) : -x=x:=by
  have ch:=characteristic_of_prime_power A one hd prime_two (f:=1) size
  have t:=ch.vanishes;change ((0:K)+1)+1=0 at t
  rw [zero_add] at t
  have d:=congrArg (·*x) t;dsimp only at d;rw [add_mul,one_mul,zero_mul] at d
  exact (neg_unique d).symm

private theorem head_at_origin_monomial (k:Nat) :
    ∃j,Terminal.terminalOrder 2 2 (k+1)+j=2*(k+1) ∧
      Reduction one hd ((dilate θ).cast (headPoly one hd hq k).val) (X j) := by
  obtain ⟨i,lo,hi⟩:=highest_unit (p:=2) (by decide) (by omega:0<k+1)
  let B:=2^i;let e:=k+1-B
  have round:=by simpa only [B,Nat.pow_succ'] using terminal_binary lo hi
  have cap:0<B:=Nat.pow_pos (by decide)
  have hi':k+1<2*B:=by simpa only [Nat.pow_succ'] using hi
  have kg:k=B-1+e:=by change B≤k+1 at lo;dsimp[e];omega
  have fr:Frobenius (Series R) 2:=size ▸ (ambient_frobenius one hd A prime_two (f:=1) size hq).2
  have ch:=FieldFrobenius.series_characteristic (scalar_characteristic one hd (characteristic_of_prime_power A one hd prime_two (f:=1) size))
  have hch:=ch.vanishes;change ((0:Series R)+1)+1=0 at hch;rw [zero_add] at hch
  have eq:=BinaryChart.origin_block fr (BinaryFactors.double_frobenius one hd A size) hch i e (by change e<B;dsimp[e];omega)
  change residueHead 2 (B-1+e)=X (2*e) at eq
  rw [←kg] at eq
  refine ⟨2*e,?_,?_⟩
  · rw [round];change 2*B+2*e=2*(k+1);dsimp[e];omega
  · have v:=origin_head one hd A prime_two (f:=1) size hq k
    rw [show residueHead (T:=R) q₀ k=X (2*e) by rwa [size]] at v
    rw [head_val,chart_dilation];exact v

omit A size in
private theorem extend_tail_origin (v r n:Nat) :
    (X n:Series R)*((C₀).cast (tailMonomial (1:K) v r)).val=((C₀).cast (tailMonomial (1:K) v (n+r))).val := by
  rw [mapped_tail,mapped_tail,(base one hd).one]
  simp only [tailMonomial,Polynomial.consts.one,one_mul]
  change X n*(Polynomial.incl.cast (powK (lin (1:R)) v*powK Polynomial.Z r))=Polynomial.incl.cast (powK (lin (1:R)) v*powK Polynomial.Z (n+r))
  simp only [Polynomial.incl.mul,Polynomial.incl.pow,FieldMoments.pow_add]
  change X n*(powK (lin (1:R)).val v*powK (X 1) r)=powK (lin (1:R)).val v*(powK (X 1) n*powK (X 1) r)
  rw [show powK (X (K:=R) 1) n=X n by rw [Xpow,Nat.one_mul]];ac_rfl

/-- The complete origin residue of an arbitrary positive binary Eulerian word.
Its X-exponent is twice the weight minus the sum of the rounded letters. -/
theorem binary_word_origin_model {W:Word} (ne:W≠[]) (pw:Positive W)
    (all:∀L T,W=L++T→T≠[]→Weak.Eulerian A T) (P:Poly R)
    (rep:Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) P) :
    ∃r,heightSum W+r=2*W.sum ∧ Reduction one hd ((dilate θ).cast P.val)
      ((C₀).cast (tailMonomial (1:K) (lastOrder W) r)).val :=by
  induction W generalizing P with
  | nil=>contradiction
  | cons a T ih=>
    have pa:=pw a (by simp)
    cases T with
    | nil=>
      obtain ⟨i,lo,hi⟩:=highest_unit (p:=2) (by decide) pa
      let B:=2^(i+1);let r:=2*a-B
      have round:Terminal.terminalOrder 2 2 a=B:=by rw [terminal_binary lo hi];dsimp[B];rw [Nat.pow_succ']
      have up:B≤2*a:=by dsimp[B];rw [Nat.pow_succ'];omega
      have ll:(q₀-1)*a=a:=by rw [size];exact Nat.one_mul _
      have rm:=singleton_block_model one hd A prime_two (f:=1) size hq (i+1) 1 a r
        (by rw [size,Nat.one_mul];change 2*a=B+r;dsimp[r];omega) hi (by dsimp[r,B];omega)
        (by rw [ll];exact pa) P (by rw [ll];simpa using rep)
      rw [sign one hd A size (1:K),pow_one_base,Nat.one_mul] at rm
      refine ⟨r,?_,?_⟩
      · change Terminal.terminalOrder 2 2 a+0+r=2*(a+0);rw [round];dsimp[r];omega
      · change Reduction one hd _ ((C₀).cast (tailMonomial (1:K) (Terminal.terminalOrder 2 2 a) r)).val;rw [round];exact rm
    | cons b T=>
      let W:=b::T
      have pt:Positive W:=fun x hx=>pw x (List.mem_cons_of_mem _ hx)
      have al (L U:Word) (z:W=L++U) (nz:U≠[]):Weak.Eulerian A U:=all (a::L) U (by change a::W=a::(L++U);rw[z]) nz
      obtain ⟨Q,rq⟩:=strict_cutoffs one hd A prime_two (f:=1) size hq W pt al
      obtain ⟨r,wt,rm⟩:=ih (by simp) pt al Q rq
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:a≠0)
      obtain ⟨g,pg,bg,eq⟩:=binary_strict_equation one hd A size k rq rep (all [] _ rfl (by simp))
      obtain ⟨j,wt',rh⟩:=head_at_origin_monomial one hd A size k
      let F:=headPoly one hd hq k*Q;let w:=k+1+W.sum
      have pr:=rh.mul one hd rm
      have cf:(dilate θ).cast F.val=(dilate θ).cast (headPoly one hd hq k).val*(dilate θ).cast Q.val:=(dilate θ).mul .. 
      rw [←cf,extend_tail_origin] at pr
      have f0: (Polynomial.evaluate θ).cast F=0:=by
        rw [ScalarMap.mul];change _*(Polynomial.evaluate (iterate q₀ θ 0)).cast Q=0;rw [rq.2.2 0];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 0 W (by simp[W]),(incl one hd).zero,mul_zero,mul_zero]
      have p0: (Polynomial.evaluate θ).cast P=0:=by
        change (Polynomial.evaluate (iterate q₀ θ 0)).cast P=0;rw [rep.2.2 0];dsimp only;rw [cutoff_eq_zero_of_lt_length _ 0 ((k+1)::W) (by simp),(incl one hd).zero,mul_zero]
      have raw:=retained_level one hd (d:=0) hq g F bg eq 0 (Or.inl (pg ▸ p0)) (pr.actual one hd)
      rw [←pg] at raw
      let D:=scaleMap one hd θ
      have z:=drop_top_correction one hd (D.cast P) (D.cast F) _ _ 0 raw.2
        (Or.inl ((scaled_eval ..).trans p0)) (Or.inl ((scaled_eval ..).trans f0))
      have ch:=FieldFrobenius.series_characteristic (scalar_characteristic one hd (characteristic_of_prime_power A one hd prime_two (f:=1) size))
      have hch:=ch.vanishes;change ((0:Series R)+1)+1=0 at hch;rw [zero_add] at hch
      have minus (x:Series R): -x=x:=by have d:=congrArg (·*x) hch;dsimp only at d;rw [add_mul,one_mul,zero_mul] at d;exact (neg_unique d).symm
      rw [minus] at z
      refine ⟨j+r,?_,⟨agree_trans one hd z pr.same,pr.integral⟩⟩
      change Terminal.terminalOrder 2 2 (k+1)+heightSum (b::T)+(j+r)=2*((k+1)+(b::T).sum)
      omega

end MZV.ThakurGauss
