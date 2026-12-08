import ThakurRankOriginBridge
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

noncomputable def rankMono {S:Type u} [CutoffRing S] (n:Nat) (c:S):Poly S:=
  Polynomial.consts.cast c*powK Polynomial.Z n

private theorem rankMono_val {S:Type u} [CutoffRing S] (n:Nat) (c:S):
    (rankMono n c).val=monomial n c:=by
  change Polynomial.incl.cast (Polynomial.consts.cast c*powK Polynomial.Z n)=_
  rw [Polynomial.incl.mul,Polynomial.incl.pow]
  change monomial 0 c*powK (X 1) n=_
  rw [Xpow,Nat.one_mul,Analytic.mono_mul,Nat.zero_add,mul_one]

private theorem rankMono_one {S:Type u} [CutoffRing S] (n:Nat) (c:S):
    (Polynomial.evaluate (1:S)).cast (rankMono n c)=c:=by
  rw [rankMono,ScalarMap.mul,Polynomial.eval_const,ScalarMap.pow,Polynomial.eval_Z,pow_one_base,mul_one]

private theorem embed_poly_const {T:Type v} [CutoffRing T] (f:ScalarMap K T) (c:K):
    (coefficientMap f).cast (Polynomial.consts.cast c)=Polynomial.consts.cast (f.cast c):=
  Subtype.ext (BaseChange.mono f 0 c)

noncomputable def rankReflection {S:Type u} [CutoffRing S] : ScalarMap (Poly S) (Poly S):=
  substitute Polynomial.consts (lin 1)

private theorem embedded_reflection (P:Poly K) :
    (reflectPoly one hd).cast ((coefficientMap (base one hd)).cast P)=
      (BaseChange.seriesMap (base one hd)).cast (rankReflection.cast P).val:=by
  let B:=base one hd;let C:=coefficientMap B;let D:=BaseChange.seriesMap B
  apply poly_maps_equal (comp (reflectPoly one hd) C) (comp D (comp Polynomial.incl rankReflection))
  · intro c;change (reflectPoly one hd).cast (C.cast (Polynomial.consts.cast c))=D.cast (rankReflection.cast (Polynomial.consts.cast c)).val
    rw [embed_poly_const,rankReflection,subst_const,reflectPoly,subst_const];exact (BaseChange.mono B 0 c).symm
  · change (reflectPoly one hd).cast (C.cast Polynomial.Z)=D.cast (rankReflection.cast Polynomial.Z).val
    rw [coefficientMap_Z,reflectPoly,subst_Z,rankReflection,subst_Z,lin_series]
    change 1-X 1=D.cast (1-X 1);rw [map_sub,D.one,show D.cast (X 1)=X 1 from (BaseChange.mono B 1 1).trans (congrArg (monomial 1) B.one)]

private theorem embed_eval_one (P:Poly K):
    (base one hd).cast ((Polynomial.evaluate 1).cast P)=(Polynomial.evaluate (1:R)).cast ((coefficientMap (base one hd)).cast P):=by
  let B:=base one hd;let C:=coefficientMap B
  apply poly_maps_equal (comp B (Polynomial.evaluate 1)) (comp (Polynomial.evaluate 1) C)
  · intro a;change B.cast ((Polynomial.evaluate 1).cast (Polynomial.consts.cast a))=_
    rw [Polynomial.eval_const];change _=(Polynomial.evaluate 1).cast (C.cast (Polynomial.consts.cast a))
    rw [embed_poly_const,Polynomial.eval_const]
  · change B.cast ((Polynomial.evaluate 1).cast Polynomial.Z)=(Polynomial.evaluate (1:R)).cast (C.cast Polynomial.Z)
    rw [Polynomial.eval_Z,B.one,coefficientMap_Z,Polynomial.eval_Z]

private theorem corrected_reduction (H P:Poly R) (n:Nat) (r:R) (h:Reduction one hd (Lift r*H.val) P.val):
    Reduction one hd (Lift r*(H-rankMono n ((Polynomial.evaluate 1).cast H)).val)
      (P-rankMono n ((Polynomial.evaluate 1).cast P)).val:=by
  let ev:=Polynomial.evaluate (1:R);let u:=ev.cast H;let v:=ev.cast P
  have sc:=value_one_bound one hd (Polynomial.consts.cast r*H-P) h.same
  change Lower one hd (ev.cast (Polynomial.consts.cast r*H-P)) 1 at sc
  rw [map_sub,ev.mul,Polynomial.eval_const] at sc
  have val:=value_one_bound one hd P h.integral
  have mr:Reduction one hd (Lift r*(rankMono n u).val) (rankMono n v).val:=by
    rw [rankMono_val,rankMono_val]
    change Reduction one hd (monomial 0 r*monomial n u) (monomial n v)
    rw [Analytic.mono_mul,Nat.zero_add]
    refine ⟨?_,?_⟩
    · intro i;change Lower one hd ((if i=n then r*u else 0)-(if i=n then v else 0)) 1
      split
      · exact sc
      · rw [sub_eq_add_neg,neg_zero,add_zero];exact Or.inl rfl
    · intro i;change Lower one hd (if i=n then v else 0) 0;split
      · exact val
      · exact Or.inl rfl
  change Reduction one hd (Lift r*(H.val-(rankMono n u).val)) (P.val-(rankMono n v).val)
  rw [mul_sub];exact h.sub one hd mr

/-- A genuine normalized head model carries the upper-zero Taylor jet
of the rational interpolator down to its finite-field polynomial. -/
theorem rank_model_zeros (H:Poly R) (P:Poly K) (m n:Nat) (r:R) (s:Int)
    (ro:FractionOrder hd r (-s))
    (red:Reduction one hd (Lift r*H.val) ((coefficientMap (base one hd)).cast P).val)
    (jets:∀i,i<m→Lower one hd (((reflectPoly one hd).cast (H-monoPoly one hd n ((Polynomial.evaluate 1).cast H))).coeff i) (s+1)):
    ∀i,i<m→(rankReflection.cast (P-rankMono n ((Polynomial.evaluate 1).cast P))).val.coeff i=0:=by
  let B:=base one hd;let C:=coefficientMap B;let V:=reflectPoly one hd
  let h:=H-rankMono n ((Polynomial.evaluate 1).cast H)
  let p0:=P-rankMono n ((Polynomial.evaluate 1).cast P)
  have std:monoPoly one hd n ((Polynomial.evaluate 1).cast H)=rankMono n ((Polynomial.evaluate 1).cast H):=Subtype.ext (rankMono_val ..).symm
  rw [std] at jets
  have adj:=corrected_reduction one hd H (C.cast P) n r red
  have mapmon (c:K):C.cast (rankMono n c)=rankMono n (B.cast c):=by
    rw [rankMono,C.mul,embed_poly_const,C.pow,coefficientMap_Z];rfl
  have emb:C.cast p0=C.cast P-rankMono n ((Polynomial.evaluate 1).cast (C.cast P)):=by
    dsimp only [p0];rw [map_sub,mapmon,embed_eval_one]
  have ag:=reflection_agrees one hd (Polynomial.consts.cast r*h) (C.cast p0) (by rw [emb];exact adj.same)
  rw [V.mul,show V.cast (Polynomial.consts.cast r)=Lift r from subst_const ..,embedded_reflection] at ag
  intro i hi;apply Classical.byContradiction;intro nz
  have unit:FractionOrder hd (B.cast ((rankReflection.cast p0).val.coeff i)) 0:=
    ⟨constants.cast _,1,seriesOne one,0,0,(mono_initial nz 0).ord,one_order one,rfl,rfl⟩
  have low:=((agree_symm one hd ag) i).add one hd (by
    change Lower one hd ((Lift r*V.cast h).coeff i) (0+1);rw [lift_coeff]
    have l:Lower one hd r (-s):=Or.inr ⟨_,ro,Int.le_refl _⟩
    exact (l.mul one hd (jets i hi)).mono one hd (by omega))
  change Lower one hd ((B.cast ((rankReflection.cast p0).val.coeff i)-(Lift r*V.cast h).coeff i)+(Lift r*V.cast h).coeff i) _ at low
  rw [sub_plus] at low;have bad:=exact_le_lower one hd unit low;omega


variable (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f) (hq:1<A.elems.length)
local notation "q₀" => A.elems.length
private local instance {L:Type v} [CutoffRing L] : Std.Associative (fun a b:L=>a*b):=⟨mul_assoc⟩
private local instance {L:Type v} [CutoffRing L] : Std.Commutative (fun a b:L=>a*b):=⟨mul_comm⟩

private theorem center_pull (P:Poly K) (V:Series K):
    (substitute constants (1-V)).cast (rankReflection.cast P)=(substitute constants V).cast P:=by
  let E:=substitute constants (1-V)
  apply poly_maps_equal (comp E rankReflection) (substitute constants V)
  · intro a;change E.cast (rankReflection.cast (Polynomial.consts.cast a))=_;rw [rankReflection,subst_const,subst_const,subst_const]
  · change E.cast (rankReflection.cast Polynomial.Z)=_
    rw [rankReflection,subst_Z,lin,map_sub,subst_const,subst_Z,constants.one,subst_Z]
    have negv: -(1-V)=V-1:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    change 1-(1-V)=V;rw [sub_eq_add_neg _ (1-V),negv,add_comm,sub_plus]

include one hd hp size hq
/-- The pulled-back rank identity and the singleton at the origin give
the sharp local multiplicity bound, over every prime-power alphabet. -/
theorem rank_reflected_bound (a m M C u:Nat) (mP:0<M)
    (au:(q₀-1)*u=q₀*a) (cm:(q₀-1)*C=M)
    (P:Poly K) (nz:(Polynomial.evaluate 1).cast P≠0)
    (jets:∀i,i<m→(rankReflection.cast (P-rankMono u ((Polynomial.evaluate 1).cast P))).val.coeff i=0):
    let U:=1-X (K:=K) 1;let V:=powK U (q₀-1);let k:=(Polynomial.evaluate 1).cast P
    powK U (q₀*M)*(substitute constants V).cast P=
      constants.cast k*powK U (q₀*a)*residueHeadAt (1-V) q₀ (M-1) →
    m≤Terminal.terminalOrder p q₀ C:=by
  dsimp only;intro id
  let q:=q₀;let e:=q-1;let k:=(Polynomial.evaluate 1).cast P
  let U:=1-X (K:=K) 1;let V:=powK U e;let E:=substitute constants V
  let L:=Terminal.terminalOrder p q C
  let P0:=P-rankMono u k
  have van:=substitute_jet_lower one hd (rankReflection.cast P0) m jets (1-V) (power_coordinate_order one A hq)
  rw [center_pull] at van
  change ∀i,i<m→(E.cast P0).coeff i=0 at van
  have zU:HasXOrder U 0:=⟨by omega,by change (1:K)-0≠0;rw [sub_eq_add_neg,neg_zero,add_zero];exact one⟩
  have up (t:Nat):HasXOrder (powK U t) 0:=by
    have v:=Carlitz.pow_order one hd zU t;simpa only [series_pow,Nat.zero_mul] using v
  have oh:=pulled_origin_head_order one hd A hp size hq C (M-1) (by rw [cm];omega)
  have ne:0<q:=by dsimp[q];omega
  have pc:0<C:=by apply Nat.pos_of_ne_zero;intro z;rw [z,Nat.mul_zero] at cm;omega
  have MC:powK V (q*C)=powK U (q*M):=by
    dsimp only [V];rw [pow_iters,show e*(q*C)=q*M by rw [Nat.mul_left_comm,cm]]
  have VA:powK V u=powK U (q*a):=by dsimp only [V];rw [pow_iters,au]
  have cu:HasXOrder (constants.cast k*powK U (q*a)) 0:=hasXOrder_mul hd ⟨by omega,nz⟩ (up _)
  let B:=residueHeadAt (1-V) q (M-1)
  have val:HasXOrder ((constants.cast k*powK U (q*a))*(powK U (q*M)-B)) L:=by rw [←MC];simpa only [Nat.zero_add] using hasXOrder_mul hd cu oh
  have transformed: -(powK U (q*M)*E.cast P0)=(constants.cast k*powK U (q*a))*(powK U (q*M)-B):=by
    dsimp only [P0];rw [map_sub,rankMono,E.mul,subst_const,E.pow,subst_Z,VA,mul_sub,mul_sub]
    change -(powK U (q*M)*E.cast P-powK U (q*M)*(constants.cast k*powK U (q*a)))=_ 
    change powK U (q*M)*E.cast P=constants.cast k*powK U (q*a)*B at id
    rw [id,mul_comm (powK U (q*M))]
    symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  rw [←transformed] at val
  apply Nat.le_of_not_gt;intro bad;change L<m at bad
  have v0:(E.cast P0*powK U (q*M)).coeff L=0:=mul_coeff_zero_of_left (fun i hi=>van _ (by omega))
  rw [mul_comm] at v0
  exact val.2 (by change -((powK U (q*M)*E.cast P0).coeff L)=0;rw [v0,neg_zero])


/-- Data of the actual degree-two rank trace in one fixed letter.
The normalizing scalar may have arbitrary integral valuation. -/
structure RankTwoTraceModel (b:Nat) where
  firstPacket : Nat
  secondPacket : Nat
  index : Nat
  model : Poly K
  normalizer : R
  order : degreeOrder A one hd (b+1) 2=2*(b+1)+2*firstPacket+secondPacket
  total : q₀^2*index=b+1+firstPacket+secondPacket
  divisible : q₀-1∣b+1+firstPacket+secondPacket
  scale : FractionOrder hd normalizer (-((degreeOrder A one hd (b+1) 2:Int)-(ellDegree q₀ 2*(b+1):Nat)))
  reduction : Reduction one hd (Lift normalizer*chart one hd hq 2 b) ((coefficientMap (base one hd)).cast model).val
  nonzero : (Polynomial.evaluate (1:K)).cast model≠0
  trace : let U:=1-X (K:=K) 1;let V:=powK U (q₀-1);let κ:=(Polynomial.evaluate (1:K)).cast model
    powK U (q₀*index)*(substitute constants V).cast model=
      constants.cast κ*powK U (q₀*(b+1))*residueHeadAt (1-V) q₀ (index-1)

/-- The rank trace supplies the entire one-letter hypothesis in the
larger-field joint separation theorem. -/
theorem second_head_law_of_rank (data:∀b,q₀-1∣b+1→Nonempty (RankTwoTraceModel one hd A hq b)):
    SecondHeadLaw one hd A hq p:=by
  intro b c even mult
  obtain ⟨r⟩:=data b even
  let q:=q₀;let e:=q-1;let M:=r.index;let P:=r.model;let u:=q*((b+1)/e)
  have ep:0<e:=by dsimp[e,q];omega
  obtain ⟨m,mb,jets⟩:=mult
  have red:=r.reduction
  rw [←chartPolynomial_series] at red
  have finite:=rank_model_zeros one hd (chartPolynomial one hd hq 2 b) P m u r.normalizer _ r.scale red jets
  have au:e*u=q*(b+1):=by dsimp only [u];rw [Nat.mul_left_comm,Nat.mul_div_cancel' even]
  have mpos:0<M:=by apply Nat.pos_of_ne_zero;intro zz;have z:=r.total;change q^2*M=_ at z;rw [zz,Nat.mul_zero] at z;omega
  have div:e∣q^2*M:=by rw [r.total];exact r.divisible
  have es:e+1=q:=by dsimp[e,q];omega
  have slope:q^2*M=M+e*((q+1)*M):=by
    rw [show q^2=q*q by simp [Nat.pow_succ]]
    have ss:q*q=1+e*(q+1):=by
      calc q*q=q*(e+1):=by rw [es]
           _=q*e+q:=Nat.mul_succ ..
           _=q*e+(e+1):=by rw [es]
           _=1+e*(q+1):=by rw [Nat.mul_succ,Nat.mul_comm e q];omega
    rw [ss,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  rw [slope] at div
  have de:e∣M:=(Nat.dvd_add_iff_left (Nat.dvd_mul_right e ((q+1)*M))).mpr div
  obtain ⟨C,me⟩:=de
  have bound:=rank_reflected_bound one hd A hp size hq (b+1) m M C u mpos au me.symm P r.nonzero finite r.trace
  have cs:e*(q^2*C)=b+1+r.firstPacket+r.secondPacket:=by
    rw [Nat.mul_left_comm,←me];exact r.total
  have qq:q^2=p^(f*2):=by dsimp[q];rw [size,Nat.pow_mul]
  have term:Terminal.terminalOrder p q (q^2*C)=q^2*Terminal.terminalOrder p q C:=by
    rw [qq];exact Terminal.terminalOrder_scale hp.1 (by dsimp[q];omega) _ _
  exact ⟨r.firstPacket,r.secondPacket,q^2*C,r.order,cs,term ▸ Nat.le_trans mb (Nat.mul_le_mul_left (q^2) bound)⟩
end MZV.ThakurGauss
