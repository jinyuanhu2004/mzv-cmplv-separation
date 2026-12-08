import ThakurEvenHeadCriterion
import ThakurHeadCongruence
namespace MZV.Terminal
private theorem scaled_subdigits {p u n:Nat} (hp:0<p) (j:Nat) :
    Subdigits p (p^j*u) (p^j*n) ↔ Subdigits p u n:=by
  induction j with
  | zero=>simp
  | succ j ih=>rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc,splitDigits,Nat.mul_mod_right,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp,ih];simp

theorem terminalOrder_scale {p q:Nat} (hp:1<p) (hq:0<q) (j C:Nat) :
    terminalOrder p q (p^j*C)=p^j*terminalOrder p q C:=by
  let J:=p^j;let B:=lucasMaximum p q C;let U:=lucasMaximum p q (J*C)
  have jp:0<J:=Nat.pow_pos (by omega)
  have fits:=max_fits hp q (J*C)
  obtain ⟨n,unit⟩:=power_dvd_subdigits hp j U C fits
  have fit:Subdigits p n C:=(scaled_subdigits (by omega:0<p) j).1 (unit ▸ fits)
  have ub:q*U≤J*C:=by simpa only [Nat.mul_comm q] using (Nat.le_div_iff_mul_le hq).1 (max_le p q (J*C))
  have nb:q*n≤C:=by rw [unit,Nat.mul_left_comm] at ub;exact Nat.le_of_mul_le_mul_left ub jp
  have nB:n≤B:=le_max hp hq nb fit
  have base:q*B≤C:=by simpa only [Nat.mul_comm q] using (Nat.le_div_iff_mul_le hq).1 (max_le p q C)
  have fit':Subdigits p (J*B) (J*C):=(scaled_subdigits (by omega:0<p) j).2 (max_fits hp q C)
  have lo:J*B≤U:=le_max hp hq (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ base) fit'
  have eq:U=J*B:=Nat.le_antisymm (unit ▸ Nat.mul_le_mul_left J nB) lo
  change q*(J*C-U)=J*(q*(C-B))
  rw [eq,←Nat.mul_sub,Nat.mul_left_comm]
end MZV.Terminal

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

private theorem residue_scalar_order {a:K} (nz:a≠0):FractionOrder hd ((base one hd).cast a) 0:=
  ⟨constants.cast a,1,seriesOne one,0,0,(mono_initial nz 0).ord,one_order one,rfl,rfl⟩

theorem TaylorOrder.scalar_iff (P:Series K) (i:Nat) :
    TaylorOrder one hd ((BaseChange.seriesMap (base one hd)).cast P) i ↔ HasXOrder P i:=by
  refine ⟨fun h=>⟨fun n hi=>?_,?_⟩,TaylorOrder.of_scalar one hd⟩
  · apply Classical.byContradiction;intro nz
    have val:=residue_scalar_order one hd nz
    have bad:=exact_le_lower one hd val (h.before n hi);omega
  · intro zero;apply fracOrder_nonzero one hd h.leading
    change (base one hd).cast (P.coeff i)=0;rw [zero,(base one hd).zero]

variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size:A.elems.length=p^f) (hq:1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq one hd

/-- Origin Taylor order of the corrected finite-field singleton head. -/
theorem origin_head_order (C k:Nat) (wk:(q₀-1)*C=k+1):
    HasXOrder (powK (1-X (K:=K) 1) (q₀*C)-residueHeadAt (X 1) q₀ k) (Terminal.terminalOrder p q₀ C):=by
  let q:=q₀;let w:=k+1;let F:=headPoly one hd hq k
  have cp:0<C:=by apply Nat.pos_of_ne_zero;intro zz;rw [zz,Nat.mul_zero] at wk;omega
  have wc:0<w:=by dsimp[w];omega
  have eu:=singleton_all_euler one hd A hp size hq cp [] [(q-1)*C] rfl (by simp)
  change Thakur.Weak.Eulerian A [(q-1)*C] at eu;rw [wk] at eu
  let S:=fun (_:Nat)=>(1:Series K)
  have emp:Represents one hd hq 0 S 1:=⟨by simp only [Nat.mul_zero,Nat.zero_div];exact Analytic.bounded_X 0,
    (coefficients_closed one hd).one,fun _=>by rw [(Polynomial.evaluate _).one,powK,(incl one hd).one,mul_one]⟩
  let W:=fun n=>powerSum A n w*S n
  have sum (n:Nat):degreeSum W n=cutoff (powerSum A) n [w]:=by
    change degreeSum (fun i=>powerSum A i w*cutoff (powerSum A) i []) n=_;exact strict_step A w [] n
  have lim:Analytic.Weak.Limit (degreeSum W) (zeta A [w]):=by
    intro i;exact ⟨i+1,fun n hn j hj=>by rw [sum];exact zeta_coefficient_stable A [] wc (by omega)⟩
  have line:Analytic.Jets.PeriodLine q (k+1+0) (zeta A [w]):=by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using (Or.inr eu : Analytic.Jets.PeriodLine q [w].sum (zeta A [w]))
  obtain ⟨⟨g,gb,rg,ge⟩,node⟩:=head_gauge one hd A hp size hq k 0 S 1 emp.1 emp.2.1 emp.2.2 _ lim line
  simp only [Nat.add_zero,mul_one] at gb ge node
  let G:Poly R:=⟨g,w/(q-1),gb⟩
  let Z:=strictPolynomial one hd w G
  have rep:= (finite_gauge_nodes one hd hq wc F W g gb rg ge node).1
  have repr:Represents one hd hq ((q-1)*C) (fun n=>cutoff (powerSum A) n [(q-1)*C]) Z:=by
    rw [wk];simpa only [sum] using rep
  have init:=singleton_at_origin one hd A hp size hq C (wk ▸ wc) Z repr
  have atzero:(Polynomial.evaluate θ).cast Z=0:=by
    have e:=repr.2.2 0
    change (Polynomial.evaluate θ).cast Z=powK _ _*(incl one hd).cast 0 at e
    rwa [(incl one hd).zero,mul_zero] at e
  have act:(dilate θ).cast F.val=chart one hd hq 0 k:=by rw [head_val,chart_dilation];rfl
  have red:=origin_head one hd A hp size hq k
  have headone:(Polynomial.evaluate θ).cast F=1:=by
    rw [head_at];have z:=actual_interpolation one hd A hp size hq 0 k
    change interpolator _ θ k=powK (1:R) (k+1)*(incl one hd).cast (powerSum A 0 (k+1)) at z
    rwa [pow_one_base,powerSum_zero,(incl one hd).one,one_mul] at z
  have div:w/(q-1)=C:=by change (k+1)/(q-1)=C;rw [←wk,Nat.mul_div_cancel_left _ (by omega)]
  let D:=scaleMap one hd θ;let M:=monoPoly one hd (q*C) (powK θ (q*C)*g.coeff C)
  have lev:=retained_level one hd (d:=0) hq G F gb ge 0 (Or.inl atzero) (act ▸ red.actual one hd)
  have ap:=lev.2
  change AgreeAt one hd (D.cast Z).val (monomial (q*(w/(q-1))) (powK θ (q*(w/(q-1)))*g.coeff (w/(q-1)))-(D.cast F).val) 0 at ap
  rw [div] at ap
  let val:=powK θ (q*C)*g.coeff C
  have scalar:Lower one hd (val-1) 1:=by
    have z:=value_one_bound one hd (M-D.cast F-D.cast Z) (agree_symm one hd ap)
    change Lower one hd ((Polynomial.evaluate (1:R)).cast (M-scaledPoly one hd θ F-scaledPoly one hd θ Z)) 1 at z
    rw [map_sub,map_sub,mono_eval_one,scaled_eval,scaled_eval,headone,atzero,sub_eq_add_neg _ (0:R),neg_zero,add_zero] at z
    exact z
  let M1:=monoPoly one hd (q*C) 1
  have rm:Reduction one hd M.val M1.val:=by
    refine ⟨?_,chart_monomial one hd (fracOrder_one one hd) _⟩
    intro i;change Lower one hd ((if i=q*C then val else 0)-(if i=q*C then 1 else 0)) 1
    split
    · exact scalar
    · rw [sub_eq_add_neg,neg_zero,add_zero];exact Or.inl rfl
  let H:=(residueHeadPoly q k : Poly R)
  have rh:Reduction one hd (D.cast F).val H.val:=by
    change Reduction one hd ((dilate θ).cast F.val) ((residueHeadPoly q k : Poly R)).val
    rw [act,residueHeadPoly_val];exact red
  have both:=agree_trans one hd ap ((rm.sub one hd rh).same)
  have aj:=reflection_agrees one hd (D.cast Z) (M1-H) both
  have ord:=TaylorOrder.transfer one hd (agree_symm one hd aj) init.2
  apply (TaylorOrder.scalar_iff one hd _ _).1
  let V:=reflectPoly one hd
  have mon:M1=powK (Polynomial.Z:Poly R) (q*C):=by
    apply Subtype.ext;change X (q*C) = Polynomial.incl.cast (powK Polynomial.Z (q*C))
    rw [Polynomial.incl.pow];change X (q*C)=powK (X 1) (q*C);rw [Xpow,Nat.one_mul]
  have vz:V.cast (Polynomial.Z:Poly R)=1-X 1:=subst_Z ..
  have hh:V.cast H=residueHeadAt (X 1) q k:=by
    change V.cast (residueHeadAt (lin 1) q k)=_;rw [map_residueHeadAt,reflect_lin]
  let B:=BaseChange.seriesMap (base one hd)
  have bx:B.cast (X (K:=K) 1)=X 1:=by change B.cast (monomial 1 1)=_;rw [BaseChange.mono,(base one hd).one]
  change TaylorOrder one hd (V.cast (M1-H)) _ at ord
  rw [map_sub,mon,V.pow,vz,hh] at ord
  change TaylorOrder one hd (B.cast _) _
  rw [map_sub,B.pow,map_sub,B.one,bx,map_residueHeadAt,bx];exact ord
section Substitution
open PacketCoefficients CarlitzPellarin
omit A hp size hq one hd in
private theorem coefficient0_poly (z:Series K) (z0:z.coeff 0=0) (P:Poly K):
    ((substitute constants z).cast P).coeff 0=P.val.coeff 0:=by
  apply poly_maps_equal (comp constantTerm (substitute constants z)) (comp constantTerm Polynomial.incl)
  · intro a;change ((substitute constants z).cast (Polynomial.consts.cast a)).coeff 0=a
    rw [subst_const];rfl
  · change ((substitute constants z).cast Polynomial.Z).coeff 0=0;rw [subst_Z,z0]

omit A hp size hq one hd in
private theorem zero_factor (P:Poly K) (m:Nat) (v:∀i,i<m→P.val.coeff i=0):
    ∃T:Poly K,P=powK Polynomial.Z m*T ∧ T.val.coeff 0=P.val.coeff m:=by
  obtain ⟨b,bd⟩:=P.property
  let T:Poly K:=⟨⟨fun i=>P.val.coeff (m+i)⟩,b,fun i hi=>bd _ (by omega)⟩
  refine ⟨T,?_,congrArg P.val.coeff (Nat.add_zero m)⟩
  apply Subtype.ext;change P.val=(Polynomial.incl.cast (powK Polynomial.Z m))*T.val
  rw [Polynomial.incl.pow];change P.val=powK (X 1) m*T.val
  rw [Xpow,Nat.one_mul];apply Series.ext;funext i;rw [monomial_mul_coeff]
  split
  · rename_i ge;rw [one_mul];change P.val.coeff i=P.val.coeff (m+(i-m));congr 1;omega
  · rename_i lo;exact v _ (by omega)

omit A hp size hq in
theorem substitute_jet_lower (P:Poly K) (m:Nat) (v:∀i,i<m→P.val.coeff i=0) (z:Series K)
    (initial:HasXOrder z 1):∀i,i<m→((substitute constants z).cast P).coeff i=0:=by
  obtain ⟨T,id,_⟩:=zero_factor P m v
  rw [id,ScalarMap.mul,ScalarMap.pow,subst_Z]
  have hr:=Carlitz.pow_order one hd initial m;rw [series_pow,Nat.one_mul] at hr
  exact fun i hi=>mul_coeff_zero_of_left (fun n hn=>hr.1 _ (by omega))

omit A hp size hq in
theorem substitute_jet_order (P:Poly K) (m:Nat) (v:HasXOrder P.val m) (z:Series K)
    (initial:HasXOrder z 1):HasXOrder ((substitute constants z).cast P) m:=by
  obtain ⟨T,id,lead⟩:=zero_factor P m v.1
  have u:HasXOrder ((substitute constants z).cast T) 0:=⟨by omega,by rw [coefficient0_poly z (initial.1 0 (by decide)),lead];exact v.2⟩
  have hr:=Carlitz.pow_order one hd initial m;rw [series_pow,Nat.one_mul] at hr
  rw [id,ScalarMap.mul,ScalarMap.pow,subst_Z];exact hasXOrder_mul hd hr u

omit hp size hd in
theorem power_coordinate_order : HasXOrder (1-powK (1-X (K:=K) 1) (q₀-1)) 1 := by
  let q:=q₀;let e:=q-1
  have rate : (powK (1-X (K:=K) 1) e).coeff 0=1:=by
    rw [TerminalLucas.linear_coeff,powK,pos_zero,mul_one]
  have bin1 (n:Nat) : positiveBinom (K:=K) n 1=natScalar n := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pos_pascal n 0,pos_zero,ih,natScalar]
  have fs (xs:List K):fieldSum (fun _=>(1:K)) xs=natScalar xs.length:=by
    induction xs with
    | nil=>rfl
    | cons a xs ih=>rw [fieldSum,List.length_cons,natScalar,ih,add_comm]
  have ee:e+1=q:=by dsimp[e,q];omega
  have sq : natScalar (K:=K) (e+1)=0:=(congrArg (natScalar (K:=K)) ee).trans ((fs A.elems).symm.trans (moment_zero A))
  have ne:natScalar (K:=K) e≠0:=by intro zz;rw [natScalar,zz,zero_add] at sq;exact one sq
  refine ⟨?_,?_⟩
  · intro i ix;have eq:i=0:=by omega
    subst i;change (1:K)-(powK (1-X (K:=K) 1) e).coeff 0=0;rw [rate,sub_eq_add_neg,add_neg]
  · change (0:K)-(powK (1-X (K:=K) 1) e).coeff 1≠0
    rw [TerminalLucas.linear_coeff,show powK (-1:K) 1= -1 from mul_one _,bin1,neg_mul,one_mul,sub_eq_add_neg,negneg,zero_add];exact ne

/-- Pulling the centered singleton head through X↦1−(1−X)^(q−1)
preserves its exact leading exponent. -/
theorem pulled_origin_head_order (C k:Nat) (wk:(q₀-1)*C=k+1):
    let V:=powK (1-X (K:=K) 1) (q₀-1)
    HasXOrder (powK V (q₀*C)-residueHeadAt (1-V) q₀ k) (Terminal.terminalOrder p q₀ C):=by
  dsimp only
  let V:=powK (1-X (K:=K) 1) (q₀-1)
  let T:=1-V
  let P:Poly K:=powK (lin 1) (q₀*C)-residueHeadAt Polynomial.Z q₀ k
  have ord:HasXOrder P.val (Terminal.terminalOrder p q₀ C):=by
    change HasXOrder (Polynomial.incl.cast P) _
    rw [show Polynomial.incl.cast P=powK (1-X 1) (q₀*C)-residueHeadAt (X 1) q₀ k from by
      dsimp only [P];rw [map_sub,Polynomial.incl.pow,map_residueHeadAt];change powK (lin (1:K)).val _ - _=_;rw [lin_series];rfl]
    exact origin_head_order one hd A hp size hq C k wk
  have v:=substitute_jet_order one hd P _ ord T (power_coordinate_order one A hq)
  let B:=substitute constants T
  have lin0:B.cast (lin (1:K))=V:=by
    change B.cast (Polynomial.consts.cast 1-Polynomial.Z)=_;rw [map_sub,subst_const,constants.one,subst_Z]
    have negv: -(1-V)=V-1:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    change 1-(1-V)=V;rw [sub_eq_add_neg _ (1-V),negv,add_comm,sub_plus]
  change HasXOrder (B.cast (powK (lin 1) (q₀*C)-residueHeadAt Polynomial.Z q₀ k)) _ at v
  rwa [map_sub,B.pow,lin0,map_residueHeadAt,subst_Z] at v
end Substitution
end MZV.ThakurGauss
