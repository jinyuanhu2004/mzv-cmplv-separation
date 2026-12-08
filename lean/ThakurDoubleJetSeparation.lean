import ThakurDoubleJets
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin CarlitzResidues
open OrdinaryGauge WordCuts
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "I" => incl one hd
local notation "S" => Series K
local instance : CutoffRing R := ambientRing one hd

include one hd in
private theorem scalar_inv (A:Alphabet K) (hq:1<A.elems.length) {a:K} (nz:a≠0) : ∃b:K,a*b=1:=by
  refine ⟨powK a (A.elems.length-2),?_⟩;change powK a (A.elems.length-2+1)=1
  rw [show A.elems.length-2+1=A.elems.length-1 by omega];exact fermat A one hd nz

private theorem low_agree_reversed {F G:S} {lam:K} (_nz:lam≠0) {B:Nat}
    (h:∀i,i<B→F.coeff i=lam*G.coeff i) (scale:K) (inv:lam*scale=1) :
    ∀i,i<B→G.coeff i=scale*F.coeff i:=by
  intro i lt;rw [h i lt,←mul_assoc,mul_comm scale,inv,one_mul]

include one hd in
theorem noncanonical_double_separation (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (a b B D g h:Nat) (U V:Word) (t s:Bool)
    (left:DoubleJet one hd A hq B D g U t) (right:DoubleJet one hd A hq B D h V s)
    (noncanonical:t=true ∨ s=true) (wt:a+1+(A.elems.length*B-g)=b+1+(A.elems.length*B-h))
    (above:A.elems.length*B<a+1+(A.elems.length*B-g)) (lam:K) (nz:lam≠0)
    (period:Analytic.Jets.PeriodLine A.elems.length (a+1+(A.elems.length*B-g))
      (strictResidual A (a+1) (b+1) U V lam)) : U=V ∧ a=b := by
  let q:=A.elems.length;let v:=q*B
  obtain ⟨P,rp,bp,je⟩:=left.numerator;obtain ⟨Q,rq,bq,jf⟩:=right.numerator
  have matchJet:=strict_jet_agreement one hd A hp size hq a b (v-g) (v-h) v B U V left.nonempty right.nonempty P Q
    rp rq wt above bp bq _ _ (je a) (jf b) lam nz period
  have pd:=left.positive.1;have pg:=left.positive.2.1;have gd:=left.positive.2.2;have ph:=right.positive.2.1;have hh:=right.positive.2.2
  have db:2*D≤B:=by rw [left.scale];exact Nat.mul_le_mul_right _ (by omega)
  have bv:2*B≤v:=Nat.mul_le_mul_right _ (by omega)
  change 2*B≤A.elems.length*B at bv
  have resolve:t=s ∧ g=h:=by
    cases t <;> cases s
    · simp at noncanonical
    · obtain ⟨k,iv⟩:=scalar_inv one hd A hq nz
      have rev:=low_agree_reversed nz matchJet k iv
      exact False.elim (exceptional_vs_canonical one pd (by omega) (right.firstWindow rfl) (by omega) (by omega) (by omega) (by omega) k rev)
    · exact False.elim (exceptional_vs_canonical one pd (by omega) (left.firstWindow rfl) (by omega) (by omega) (by omega) (by omega) lam matchJet)
    · exact ⟨rfl,exceptional_vs_exceptional one (by omega) (left.firstWindow rfl) (right.firstWindow rfl) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pg ph lam matchJet⟩
  obtain ⟨rfl,rfl⟩:=resolve
  exact ⟨left.wordFormula.trans right.wordFormula.symm,by omega⟩

/-- A canonical tail of any length, including a singleton, has a pure
reciprocal jet. A positive-deficit exceptional jet disagrees before B
once each head-times-tail forcing reaches chart level B. -/
theorem reciprocal_vs_double (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (a b B D h g n:Nat) (U V:Word) (nu:U≠[])
    (exc:DoubleJet one hd A hq B D g V true) (P:Poly R)
    (rep:Represents one hd hq n (fun i=>cutoff (powerSum A) i U) P)
    (headBound:ChartBound one hd ((dilate (powK θ A.elems.length)).cast ((headPoly one hd hq a).val*P.val))
      ((B:Int)-(A.elems.length*(a+1+n):Nat)))
    (c:K) (jet:((firstChart one hd).cast (headPoly one hd hq a*P)).coeff (A.elems.length*B)=
      (I).cast (Lift c*reciprocalGap (A.elems.length*B-h)))
    (tiny:B≤A.elems.length*B-h) (wt:a+1+n=b+1+(A.elems.length*B-g))
    (above:A.elems.length*B<a+1+n) (lam:K) (nz:lam≠0)
    (period:Analytic.Jets.PeriodLine A.elems.length (a+1+n) (strictResidual A (a+1) (b+1) U V lam)) : False := by
  let q:=A.elems.length;let v:=q*B
  obtain ⟨Q,rq,bq,ej⟩:=exc.numerator
  have db:2*D≤B:=by rw [exc.scale];exact Nat.mul_le_mul_right _ (by omega)
  have bv:2*B≤v:=Nat.mul_le_mul_right _ (by omega)
  have pd:=exc.positive.1;have pg:=exc.positive.2.1;have gd:=exc.firstWindow rfl
  have full:ChartBound one hd ((dilate (powK θ q)).cast ((headPoly one hd hq b).val*Q.val))
      ((B:Int)-(q*(b+1+(v-g)):Nat)):=by
    rw [ScalarMap.mul];apply chart_mono one hd (chart_mul one hd (head_first_bound one hd A hp size hq b) bq)
    dsimp only [q,v];rw [Nat.mul_add];omega
  have all:=strict_jet_agreement_head one hd A hp size hq a b n (v-g) v B U V nu exc.nonempty P Q rep rq wt above headBound full _ _ jet (ej b) lam nz period
  obtain ⟨k,iv⟩:=scalar_inv one hd A hq nz
  have rev:=low_agree_reversed nz all k iv
  change 2*B≤A.elems.length*B at bv
  apply exceptional_vs_canonical one pd (by omega) gd (by omega) tiny (by omega) (by omega) (k*c)
  intro i lt;have r:=rev i lt;rw [lift_coeff,←mul_assoc] at r;exact r

include one hd in
/-- At a matched singleton [(q−1)B], any head at least B supplies the
whole positive-chart level. This includes the ternary endpoint a=2B. -/
theorem matched_singleton_vs_exceptional (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (a b B D g:Nat) (bg:∃i,B=p^i) (V:Word)
    (exc:DoubleJet one hd A hq B D g V true) (ha:B≤a+1)
    (wt:a+1+(A.elems.length-1)*B=b+1+(A.elems.length*B-g))
    (above:A.elems.length*B<a+1+(A.elems.length-1)*B) (lam:K) (nz:lam≠0)
    (period:Analytic.Jets.PeriodLine A.elems.length (a+1+(A.elems.length-1)*B)
      (strictResidual A (a+1) (b+1) [(A.elems.length-1)*B] V lam)) : False := by
  let q:=A.elems.length;let v:=q*B;let n:=(q-1)*B
  have pb:0<B:=by rw [exc.scale];exact Nat.mul_pos (by omega) exc.positive.1
  have bv:B<v:=by dsimp only [v];simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hq pb
  have gap:v-B=n:=by dsimp only [v,n];rw [Nat.sub_mul,Nat.one_mul]
  have ratio:v=q^(0+1)*B:=by rw [Nat.pow_one]
  obtain ⟨P,rep⟩:=canonical_numerator one hd A hp size hq bg 0 (B:=v) ratio 0
  have cb:=canonical_first_bound one hd A hp size hq bg 0 ratio bv 0 P rep
  have je:=canonical_head_coefficient one hd A hp size hq bg 0 ratio bv 0 a P rep
  simp only [Nat.pow_zero,Nat.mul_one,Nat.sub_self,Int.ofNat_zero,Int.zero_sub,word,suffix,gap] at cb rep
  simp only [Nat.pow_zero,Nat.mul_one] at je
  have ord:a+1≤degreeOrder A one hd (a+1) 1:=by
    apply Nat.le_of_not_gt;intro lt
    exact (degreeOrder_spec A one hd (by omega:0<a+1) 1).2 (powerSum_low A 1 (a+1) _ (by simpa only [Nat.one_mul] using lt))
  have bound:ChartBound one hd ((dilate (powK θ q)).cast ((headPoly one hd hq a).val*P.val)) ((B:Int)-(q*(a+1+n):Nat)):=by
    rw [ScalarMap.mul];apply chart_mono one hd (chart_mul one hd (head_first_bound one hd A hp size hq a) cb)
    dsimp only [q];rw [Nat.mul_add];omega
  have tiny:B≤v-B:=by have le:=Nat.mul_le_mul_right B (show 2≤q by omega);dsimp only [v];omega
  exact reciprocal_vs_double one hd A hp size hq a b B D B g n [n] V (by simp) exc P rep bound _ je tiny wt above lam nz period

end MZV.ThakurGauss
