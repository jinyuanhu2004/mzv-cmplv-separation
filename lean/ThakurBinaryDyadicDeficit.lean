import ThakurBinaryZeroDeficit

namespace MZV.ThakurVisibility.BinaryPrime
open Thakur CutoffRing Carlitz Carlitz.Analytic CarlitzCanonical FieldMoments FiniteFieldAverage Joint
open CarlitzInterpolation CarlitzSubspace CarlitzPellarin ValueAlgebra BinaryPole ThakurGauss
open CarlitzCanonical.Polynomial (Poly)
variable {R : Type u} [CutoffRing R]
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x*y) := ⟨mul_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x*y) := ⟨mul_comm⟩
private local instance {S : Type w} [CutoffRing S] : Std.Associative (fun x y : S=>x+y) := ⟨add_assoc⟩
private local instance {S : Type w} [CutoffRing S] : Std.Commutative (fun x y : S=>x+y) := ⟨add_comm⟩

private theorem neg_id' (ch:(1:R)+1=0) (x:R) : -x=x:=(neg_unique (twice ch x)).symm
private theorem chs (ch:(1:R)+1=0) : (1:Series R)+1=0:=by
  change (constants.cast 1+constants.cast 1:Series R)=0;rw [←constants.add,ch,constants.zero]

private theorem orbit_top (ch:(1:R)+1=0) (β:R) (s r:Nat) :
    let k:=2^(s+r)-2^s
    Bounded (orbitBand β s r) k ∧ (orbitBand β s r).coeff k=1:=by
  induction r with
  | zero=>simp only [Nat.add_zero,Nat.sub_self,orbitBand];exact ⟨bounded_X 0,rfl⟩
  | succ r ih=>
    dsimp only at ih ⊢
    let L:=2^(s+r)
    let b:=L-2^s
    have lp:0<L:=Nat.pow_pos (by decide)
    have ge:2^s≤L:=Nat.pow_le_pow_right (by decide) (by omega)
    have sum:2^(s+(r+1))-2^s=b+L:=by rw [←Nat.add_assoc,Nat.pow_succ'];change 2*L-2^s=b+L;dsimp only [b];omega
    rw [sum,orbitBand]
    refine ⟨bound_node _ _ _ ih.1,?_⟩
    rw [node_coeff,ih.1 _ (by change b<b+L;omega),mul_zero,if_pos (by change L≤b+L;omega),
      Nat.add_sub_cancel,ih.2,sub_eq_add_neg,neg_id' ch,zero_add]

noncomputable def orbitPoly (β:R) (s r:Nat) : Poly R:=⟨orbitBand β s r,band_poly ..⟩

private def nodePoly (β:R) (N:Nat) : Poly R:=Polynomial.consts.cast β-powK Polynomial.Z N
private theorem nodePoly_val (β:R) (N:Nat) : (nodePoly β N).val=nodeFactor N β:=by
  change Polynomial.incl.cast (Polynomial.consts.cast β-powK Polynomial.Z N)=_
  rw [map_sub,Polynomial.incl.pow]
  change Lift β-powK (CarlitzSubspace.X 1) N=_
  rw [Xpow,Nat.one_mul];rfl

private theorem inv_prod {x y:R} (ix:HasUnitInverse x) (iy:HasUnitInverse y) : HasUnitInverse (x*y):=by
  obtain ⟨a,ea⟩:=ix;obtain ⟨b,eb⟩:=iy
  exact ⟨a*b,by rw [show x*y*(a*b)=(x*a)*(y*b) by ac_rfl,ea,eb,mul_one]⟩

private theorem inv_pow {x:R} (ix:HasUnitInverse x) (d:Nat) : HasUnitInverse (powK x d):=by
  obtain ⟨y,eq⟩:=ix;exact ⟨powK y d,by rw [←pow_mul,eq,pow_one_base]⟩

private theorem orbit_eval_units (α β:R) (s r:Nat)
    (units:∀i,i<r→HasUnitInverse (β-powK α (2^(s+i)))) :
    HasUnitInverse ((Polynomial.evaluate α).cast (orbitPoly β s r)):=by
  induction r with
  | zero=>change HasUnitInverse ((Polynomial.evaluate α).cast 1);rw [(Polynomial.evaluate α).one];exact ⟨1,mul_one _⟩
  | succ r ih=>
    have e:orbitPoly β s (r+1)=nodePoly β (2^(s+r))*orbitPoly β s r:=by
      apply Subtype.ext
      change nodeFactor (2^(s+r)) β*_= (nodePoly β _).val*_
      rw [nodePoly_val];rfl
    rw [e,(Polynomial.evaluate α).mul]
    apply inv_prod _ (ih (fun i hi=>units i (by omega)))
    rw [nodePoly,map_sub,Polynomial.eval_const,(Polynomial.evaluate α).pow,Polynomial.eval_Z]
    exact units r (by omega)

private theorem common_reversal (ch:(1:R)+1=0) (α:R) {k d n:Nat} (np:0<n) (sum:k+d=2^n)
    (small:2*d<2^n) (dp:0<d) {S F W V:Series R}
    (bs:Bounded S k) (bf:Bounded F (2^n-2*d)) (bw:Bounded W k) (bv:Bounded V (2^n-2*d))
    (top:W.coeff k=1) (eq:spread 2 S+powK (nodeFactor 1 α) k*S=F)
    (trial:spread 2 W+powK (nodeFactor 1 α) k*W=V) : S=Lift (S.coeff k)*W:=by
  have e:=reduced_reversal ch α np sum small bs bf eq
  have f:=reduced_reversal ch α np sum small bw bv trial
  apply Series.ext;funext i;rw [lift_coeff]
  by_cases le:i≤k
  · have hi:k-i<2^n:=by omega
    have e':=e _ hi;have f':=f _ hi
    change (if k-i≤k then _ else 0)=_ at e' f'
    rw [if_pos (by omega),Nat.sub_sub_self le] at e' f'
    rw [top,one_mul] at f';rw [e',f']
  · rw [bs _ (by omega),bw _ (by omega),mul_zero]

/-- For a proper positive dyadic deficit d=2^a, the calibrated trial
solution has nonvanishing forcing at the prime's orbit point. -/
theorem dyadic_impossible {K:Type u} [CutoffRing K] {n a:Nat} (P:Place K n) (ap:0<a)
    (small:2*2^a<2^n) (S:Series P.R) (F:Poly P.R)
    (bs:Bounded S (2^n-2^a)) (bf:Bounded F.val (2^n-2*2^a)) (nz:F.val≠0)
    (van:(Polynomial.evaluate P.α).cast F=0) :
    spread 2 S+powK (nodeFactor 1 P.α) (2^n-2^a)*S≠F.val:=by
  let α:=P.α
  let d:=2^a;let N:=2^n;let k:=N-d;let r:=n-a-1
  let β:=powK α d
  let W:=orbitBand β a (r+1)
  let U:=orbitBand β (a+1) r
  let V:=Lift (β+α)*U
  let c:=S.coeff k
  have dp:0<d:=Nat.pow_pos (by decide)
  have dN:d<N:=by dsimp only [d,N];omega
  have an:a<n:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp dN
  have arrow:a+(r+1)=n:=by dsimp [r];omega
  have next:a+1+r=n:=by omega
  have dsum:k+d=N:=Nat.sub_add_cancel (Nat.le_of_lt dN)
  have pe:2^(a+1)=2*d:=Nat.pow_succ' ..
  have Wtop:Bounded W k ∧ W.coeff k=1:=by
    have h:=orbit_top P.characteristic β a (r+1);dsimp only at h;rw [arrow] at h;exact h
  have Ubd:Bounded U (N-2*d):=by
    have h:=orbit_top P.characteristic β (a+1) r;dsimp only at h;rw [next,pe] at h;exact h.1
  have Vbd:Bounded V (N-2*d):=by intro j hi;change (Lift _*U).coeff j=0;rw [lift_coeff,Ubd j hi,mul_zero]
  have cs:=chs P.characteristic
  have fr:=binary_frobenius cs
  have split:W=nodeFactor d β*U:=by
    have h:=orbitBand_split β a 1 r
    rw [show 1+r=r+1 by omega] at h
    simpa only [orbitBand,Nat.add_zero,mul_one] using h
  have sp:spread 2 W=nodeFactor N β*U:=by
    have h:=band_spread β a (r+1) 1
    rw [mul_one,show spread 2 (1:Series P.R)=1 from binary_spread_monomial 0 1,mul_one] at h
    change spread 2 W=nodeFactor (2^(a+1+r)) β*U at h;rw [next] at h;exact h
  have tr:spread 2 W+powK (nodeFactor 1 α) k*W=V:=by
    rw [sp,split,←node_power fr α (h:=d) ⟨a,rfl⟩,←mul_assoc,←FieldMoments.pow_add,dsum,node_power fr α ⟨n,rfl⟩,P.fixed,←add_mul]
    change (nodeFactor N β+nodeFactor N α)*U=Lift (β+α)*U
    apply congrArg (·*U)
    change (Lift β-CarlitzSubspace.X N)+(Lift α-CarlitzSubspace.X N)=constants.cast (β+α)
    rw [constants.add,sub_eq_add_neg,sub_eq_add_neg,show (Lift β+ -(CarlitzSubspace.X N))+(Lift α+ -(CarlitzSubspace.X N))=
      (Lift β+Lift α)+(-(CarlitzSubspace.X N)+ -(CarlitzSubspace.X N)) by ac_rfl,twice cs,add_zero]
  have uβ:HasUnitInverse (β+α):=P.lower _ ap an
  have uU:HasUnitInverse ((Polynomial.evaluate α).cast (orbitPoly β (a+1) r)):=by
    apply orbit_eval_units
    intro i hi
    have low:=P.lower (i+1) (by omega) (by omega)
    have su:=inv_pow low d
    have fp:=iter_frobenius (binary_frobenius P.characteristic) ap
    have z:powK (factor α (i+1)) d=β-powK α (2^(a+1+i)):=by
      rw [factor,fp.add,pow_iters,←Nat.pow_add,show i+1+a=a+1+i by omega,sub_eq_add_neg,neg_id' P.characteristic,add_comm]
    exact z ▸ su
  intro eq
  have top:=reduced_full_degree α dsum dp small bs bf nz eq
  have same:=common_reversal P.characteristic α (by omega) dsum small dp bs bf Wtop.1 Vbd Wtop.2 eq tr
  change S=Lift c*W at same
  have actual:F.val=Lift c*V:=by
    rw [←eq,same,spread_scale,show powK (nodeFactor 1 α) k*(Lift c*W)=Lift c*(powK (nodeFactor 1 α) k*W) by ac_rfl,←mul_add,tr]
  have poly:F=Polynomial.consts.cast c*(Polynomial.consts.cast (β+α)*orbitPoly β (a+1) r):=Subtype.ext actual
  let E:=Polynomial.evaluate α
  rw [poly,E.mul,E.mul,Polynomial.eval_const,Polynomial.eval_const] at van
  obtain ⟨v,hv⟩:=inv_prod uβ uU
  apply top
  change c=0
  calc c=c*(((β+α)*E.cast (orbitPoly β (a+1) r))*v):=by rw [hv,mul_one]
       _=_:=by rw [←mul_assoc,van,zero_mul]
/-- After orbit descent, a strict odd-excess obstruction can have only
δ=2. Here d=δ−1, and the last root test is used only at d=0. -/
theorem strict_two {K:Type u} [CutoffRing K] (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {n d:Nat} (large:3≤n) (small:2*d<2^n)
    (data : d≠1→∀P:Place K n, ∃S:Series P.R, ∃F:Poly P.R,
      Bounded S (2^n-d) ∧ Bounded F.val (2^n-2*d) ∧ F.val≠0 ∧
      (Polynomial.evaluate P.α).cast F=0 ∧ (d=0→¬HasRoot F P.α (2^n)) ∧
      spread 2 S+powK (nodeFactor 1 P.α) (2^n-d)*S=F.val) :
    d=1:=by
  classical
  apply Classical.byContradiction
  intro bad
  let P:=finite_place A one hd size n (by omega)
  by_cases zero:d=0
  · subst d;obtain ⟨s,F,bs,bf,_,van,root,eq⟩:=data bad P
    exact root rfl (zero_deficit_root P.characteristic P.α (by omega) F bs bf eq van)
  by_cases dy:∃a,d=2^a
  · obtain ⟨a,rfl⟩:=dy
    obtain ⟨s,F,bs,bf,nz,van,_,eq⟩:=data bad P
    have ap:0<a:=by cases a <;> simp_all
    exact dyadic_impossible P ap small s F bs bf nz van eq
  · obtain ⟨Q,hQ⟩:=nondyadic_impossible A one hd size large (by omega) small dy
    obtain ⟨s,F,bs,bf,nz,_,_,eq⟩:=data bad Q
    exact hQ s F.val bs bf nz eq

end MZV.ThakurVisibility.BinaryPrime
