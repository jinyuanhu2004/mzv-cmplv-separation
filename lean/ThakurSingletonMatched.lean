import ThakurCanonicalPair
import ThakurOriginProfiles

namespace MZV.TerminalLucas
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace PacketCoefficients Terminal CarlitzCanonical CarlitzResidues Joint CarlitzInterpolation
variable {K : Type u} [CutoffRing K]

theorem pos_reflect (n i : Nat) (le : i≤n) : positiveBinom (K:=K) n (n-i)=positiveBinom n i := by
  induction n generalizing i with
  | zero=>rw [show i=0 by omega]
  | succ n ih=>
    cases i with
    | zero => simp only [Nat.sub_zero];rw [(pos_top _).1,pos_zero]
    | succ i =>
      by_cases top : i=n
      · subst i;rw [Nat.sub_self,pos_zero,(pos_top _).1]
      have lb : i<n:=by omega
      obtain ⟨j,eq⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n-i≠0)
      have ej : j=n-(i+1):=by omega
      rw [show n+1-(i+1)=j+1 by omega,pos_pascal,pos_pascal,show j+1=n-i by omega,ih i (by omega),ej,ih (i+1) (by omega),add_comm]

theorem bin_low_block {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (hd : Joint.DomainLaw K)
    (i d n j : Nat) (low : j<p^i) :
    positiveBinom (K:=K) (d*p^i+n) j=positiveBinom n j := by
  let H:=p^i
  let U:=1+X (K:=K) 1
  have step : powK U H=1+X H := by
    dsimp only [U,H];rw [←series_pow,FieldFrobenius.series_pow_add_prime_power hp ch hd,series_pow,series_pow,pow_one_base,Xpow,Nat.one_mul]
  induction d with
  | zero => rw [Nat.zero_mul,Nat.zero_add]
  | succ d ih =>
    have eq : (d+1)*p^i+n=p^i+(d*p^i+n):=by rw [Nat.succ_mul];omega
    unfold positiveBinom at ⊢ ih;rw [series_pow,series_pow] at ⊢;rw [series_pow,series_pow] at ih
    change (powK U ((d+1)*p^i+n)).coeff j=_
    rw [eq,FieldMoments.pow_add,step,add_mul,one_mul]
    change _+(X H*powK U (d*p^i+n)).coeff j=_
    rw [monomial_mul_coeff,if_neg (show ¬H≤j by exact Nat.not_le.mpr low),add_zero];exact ih

theorem linear_coeff (n i : Nat) :
    (powK (1-X (K:=K) 1) n).coeff i=powK (-1:K) i*positiveBinom n i := by
  let D:=dilate (-1:K)
  have ux : D.cast (1+X 1)=1-X 1 := by
    rw [D.add,D.one,dilate_x,show Lift (-1:K) = -(1:Series K) from (constants.neg (1:K)).trans (congrArg Neg.neg constants.one),neg_mul,one_mul,sub_eq_add_neg]
  rw [←ux,←D.pow];unfold positiveBinom;rw [series_pow];rfl

/-- When the truncation defining the even singleton ends inside one
Frobenius block, its chart polynomial factors into two powers of linear
forms. The statement allows any number of whole blocks. -/
theorem firstPolynomial_block {p q : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (hd : Joint.DomainLaw K)
    (i d C n : Nat) (hq : 0<q) (block : q*C=d*p^i+n) (small : C<p^i) (fits : n≤C) :
    firstPolynomial (K:=K) q C=monomial (d*p^i) (powK (-1:K) (C-n))*powK (1-X 1) n := by
  let L:=d*p^i
  have tot : (q-1)*C+C=q*C :=by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have ge : (q-1)*C≤L :=by dsimp[L];omega
  apply Series.ext;funext j
  rw [monomial_mul_coeff]
  change (if (q-1)*C≤j ∧ j≤q*C then powK (-1:K) (j-(q-1)*C)*positiveBinom (q*C) (q*C-j) else 0)=
    (if L≤j then powK (-1:K) (C-n)*(powK (1-X (K:=K) 1) n).coeff (j-L) else 0)
  by_cases win : (q-1)*C≤j ∧ j≤q*C
  · rw [if_pos win]
    have z : q*C-j<p^i:=by omega
    have low:=bin_low_block hp ch hd i d n (q*C-j) z
    rw [←block] at low;rw [low]
    by_cases t:L≤j
    · rw [if_pos t,linear_coeff]
      have mul : j-(q-1)*C=(C-n)+(j-L):=by dsimp[L] at *;omega
      have bin : q*C-j=n-(j-L):=by dsimp[L] at *;omega
      rw [mul,bin,pos_reflect n _ (by dsimp[L] at *;omega),FieldMoments.pow_add,mul_assoc]
    · rw [if_neg t,(pos_top n).2 _ (by dsimp[L] at *;omega),mul_zero]
  · rw [if_neg win];by_cases t:L≤j
    · rw [if_pos t,linear_coeff,(pos_top n).2 _ (by dsimp[L] at *;omega),mul_zero,mul_zero]
    · rw [if_neg t]

end MZV.TerminalLucas

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint PacketCoefficients
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge TerminalLucas CarlitzCutoffInterpolation
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "C₀" => coefficientMap (base one hd)
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include hp size hq

/-- The normalized ordinary interpolator for an arbitrary even singleton
has an explicit two-factor origin residue when its terminal truncation
lies in one p-power block. This includes both larger-field double families. -/
theorem singleton_block_model (i d C n : Nat) (block : q₀*C=d*p^i+n) (small : C<p^i) (fits : n≤C)
    (pos : 0<(q₀-1)*C) (G : Poly R)
    (rep : Represents one hd hq ((q₀-1)*C) (fun s=>cutoff (powerSum A) s [(q₀-1)*C]) G) :
    Reduction one hd ((dilate θ).cast G.val)
      ((C₀).cast (tailMonomial (powK (-1:K) (C-n)) (d*p^i) n)).val := by
  let q:=q₀
  let L:=d*p^i
  let c:=(q-1)*C
  let N:=nodes one hd hq
  let E:=comp (dilate θ) (@Polynomial.incl R _)
  have eq:=represented_singleton one hd A hp size hq pos (show q-1∣c from ⟨C,rfl⟩) G rep
  have cn : mapNodes E (mapNodes Polynomial.consts N)=mapNodes constants N := by
    cases N with
    | mk t iv u=>
      have fix (a:R) : E.cast (Polynomial.consts.cast a)=constants.cast a := dilate_lift θ a
      simp only [mapNodes,fix]
  have z : E.cast Polynomial.Z=scaledNode one hd q 0 := by
    change (dilate θ).cast (X 1)=monomial 1 θ
    rw [dilate_x];apply Series.ext;funext j;rw [lift_coeff]
    change θ*(if j=1 then 1 else 0)=(if j=1 then θ else 0)
    split <;> first | exact mul_one _ | exact mul_zero _
  have actual : (dilate θ).cast G.val=cutoffCoeff (mapNodes constants N) (scaledNode one hd q 0) c := by
    change E.cast G=_;rw [eq,map_cutoffCoeff,cn,z]
  obtain ⟨P,pe,_,red⟩:=origin_singleton one hd A hp size hq C
  let σ:=powK (-1:K) (C-n)
  have Lx : Lift σ*X L=monomial L σ := by
    apply Series.ext;funext j;rw [lift_coeff]
    change σ*(if j=L then 1 else 0)=(if j=L then σ else 0)
    split <;> first | exact mul_one _ | exact mul_zero _
  have pp : P=Polynomial.consts.cast σ*(powK Polynomial.Z L*powK (lin 1) n) := by
    apply Subtype.ext
    rw [pe,firstPolynomial_block hp.1 (characteristic_of_prime_power A one hd hp size) hd i d C n (by omega) block small fits]
    change monomial L σ*powK (1-X 1) n=Lift σ*(Polynomial.incl.cast (powK Polynomial.Z L)*Polynomial.incl.cast (powK (lin 1) n))
    rw [Polynomial.incl.pow,Polynomial.incl.pow,show Polynomial.incl.cast (lin (1:K))=1-X 1 by rw [lin,map_sub,Polynomial.consts.one,Polynomial.incl.one];rfl,
      show Polynomial.incl.cast (Polynomial.Z:Poly K)=X 1 from rfl,Xpow,Nat.one_mul,←mul_assoc,Lx]
  rw [←actual,←translatedPolynomial_val,pp] at red
  let T:=translatedPolynomial one hd
  have sv (c:K) : T.cast (Polynomial.consts.cast c)=Polynomial.consts.cast ((base one hd).cast c) := subst_const .. 
  have tZ : T.cast Polynomial.Z=lin (1:R) := subst_Z ..
  have tl : T.cast (lin (1:K))=Polynomial.Z := by
    rw [lin,map_sub,sv,(base one hd).one,tZ,lin]
    change (1:Poly R)-(1-Polynomial.Z)=Polynomial.Z
    calc
      _=((1-Polynomial.Z)+Polynomial.Z)-(1-Polynomial.Z) :=congrArg (·-(1-Polynomial.Z)) (sub_plus (1:Poly R) Polynomial.Z).symm
      _=Polynomial.Z := by rw [sub_eq_add_neg,add_comm (1-Polynomial.Z) Polynomial.Z,add_assoc,add_neg,add_zero]
  change Reduction one hd _ (T.cast (Polynomial.consts.cast σ*(powK Polynomial.Z L*powK (lin 1) n))).val at red
  rw [T.mul,T.mul,T.pow,T.pow,sv,tZ,tl] at red
  rw [mapped_tail];exact red


/-- At a matched nondiagonal terminal order qQ, every even singleton
has the model Y^(qQ) X^(qD), and its positive deficit g satisfies
qg+(q−1)qD=qQ. Both the scale and the residue are conclusions. -/
theorem singleton_matched (C Q : Nat) (pos : 0<C) (power : ∃ u,Q=p^u) (large : 2<q₀)
    (matchOrder : Terminal.terminalOrder p q₀ C=q₀*Q) (G : Poly R)
    (rep : Represents one hd hq ((q₀-1)*C) (fun s=>cutoff (powerSum A) s [(q₀-1)*C]) G) :
    let D:=Terminal.lucasMaximum p q₀ C
    let g:=Q-(q₀-1)*D
    0<g ∧ g≤Q ∧ (q₀-1)*C=q₀*Q-g ∧ q₀*g+(q₀-1)*(q₀*D)=q₀*Q ∧
      Reduction one hd ((dilate θ).cast G.val)
        ((C₀).cast (tailMonomial (powK (-1:K) (C-q₀*D)) (q₀*Q) (q₀*D))).val := by
  let q:=q₀
  let D:=Terminal.lucasMaximum p q C
  let g:=Q-(q-1)*D
  have qp : 0<q:=by dsimp[q];omega
  have fits : q*D≤C:=by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le qp).mp (Terminal.max_le _ _ _)
  have dc : D≤C := Nat.le_trans (Nat.le_mul_of_pos_left _ qp) fits
  change q*(C-D)=q*Q at matchOrder
  have eq : C=Q+D:=by have h:=Nat.eq_of_mul_eq_mul_left qp matchOrder;omega
  have qe : (q-1)*D+D=q*D:=by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  have bound : (q-1)*D≤Q:=by omega
  have gap : (q-1)*D<Q:=by
    have pf : 0<f := by apply Nat.pos_of_ne_zero;intro z;rw [size,z,Nat.pow_zero] at hq;omega
    have shift : p∣q := by obtain ⟨b,eb⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:f≠0);exact ⟨p^b,by dsimp[q];rw [size,eb,Nat.pow_succ']⟩
    have lt:=Terminal.entry_lt_terminalOrder hp.1 qp shift pos
    change (q-1)*C<q*(C-D) at lt;rw [matchOrder,eq,Nat.mul_add] at lt
    have full : (q-1)*Q+Q=q*Q:=by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
    omega
  have id : (q-1)*C+g=q*Q:=by rw [eq,Nat.mul_add];dsimp only [g];rw [Nat.add_assoc,Nat.add_sub_of_le bound,←Nat.succ_mul,show (q-1).succ=q by omega]
  have ed : q*g+(q-1)*(q*D)=q*Q:=by rw [show (q-1)*(q*D)=q*((q-1)*D) by ac_rfl,←Nat.mul_add];dsimp [g];rw [Nat.sub_add_cancel bound]
  refine ⟨by change 0<g;dsimp[g];omega,Nat.sub_le ..,by change (q-1)*C=q*Q-g;omega,ed,?_⟩
  obtain ⟨u,pu⟩:=power
  have pv : q*Q=p^(f+u):=by dsimp[q];rw [size,pu,Nat.pow_add]
  have dd : D≤Q:=Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<q-1)) bound
  have pq : 0<Q:=pu ▸ Nat.pow_pos (by have:=hp.1;omega)
  have lt : C<p^(f+u):=by rw [←pv];have :=Nat.mul_le_mul_right Q (show 3≤q by dsimp[q];omega);omega
  have form:=singleton_block_model one hd A hp size hq (f+u) 1 C (q*D) (by change q*C=_;rw [eq,Nat.mul_add,Nat.one_mul,pv]) lt fits (Nat.mul_pos (by omega) pos) G rep
  rw [Nat.one_mul,←pv] at form;exact form


/-- The diagonal terminal order (q−1)qJ also isolates a single Frobenius
block. Its singleton parameter satisfies D<J strictly. -/
theorem singleton_diagonal (C J : Nat) (power : ∃u,J=p^u) (large : 2<q₀)
    (matchOrder : Terminal.terminalOrder p q₀ C=(q₀-1)*(q₀*J)) (G : Poly R)
    (rep : Represents one hd hq ((q₀-1)*C) (fun s=>cutoff (powerSum A) s [(q₀-1)*C]) G) :
    let D:=Terminal.lucasMaximum p q₀ C
    C=(q₀-1)*J+D ∧ D<J ∧
      Reduction one hd ((dilate θ).cast G.val)
        ((C₀).cast (tailMonomial (powK (-1:K) (C-q₀*D)) ((q₀-1)*(q₀*J)) (q₀*D))).val := by
  let q:=q₀
  let e:=q-1
  let D:=Terminal.lucasMaximum p q C
  have qp : 0<q:=by dsimp[q];omega
  have ep : 0<e:=by dsimp[e,q];omega
  have fits : q*D≤C:=by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le qp).mp (Terminal.max_le _ _ _)
  have dc : D≤C := Nat.le_trans (Nat.le_mul_of_pos_left _ qp) fits
  change q*(C-D)=e*(q*J) at matchOrder
  rw [show e*(q*J)=q*(e*J) by ac_rfl] at matchOrder
  have eq : C=e*J+D:=by have h:=Nat.eq_of_mul_eq_mul_left qp matchOrder;omega
  have succ (r:Nat) : e*r+r=q*r:=by rw [←Nat.succ_mul,show e.succ=q by dsimp[e];omega]
  have hb : D≤J:=by exact Nat.le_of_mul_le_mul_left (show e*D≤e*J by have:=succ D;omega) ep
  obtain ⟨u,pu⟩:=power
  have jp : 0<J:=pu ▸ Nat.pow_pos (by have:=hp.1;omega)
  have jQ : J<q*J:=by have:=Nat.mul_le_mul_right J (show 2≤q by dsimp[q];omega);omega
  have pv : q*J=p^(f+u):=by dsimp[q];rw [size,pu,Nat.pow_add]
  have g : D<J:=by
    apply Nat.lt_of_le_of_ne hb;intro bad
    have cc : C=q*J:=by rw [eq,bad,succ]
    have nz:= (lucas hp.1 (characteristic_of_prime_power A one hd hp size) one hd _ _).mpr (Terminal.max_fits hp.1 q C)
    change positiveBinom (K:=K) C D≠0 at nz
    rw [cc,bad,pv] at nz
    have cf:=bin_prime_power_coeff hp.1 (characteristic_of_prime_power A one hd hp size) hd (f+u) 1 J
    rw [Nat.mul_one,Nat.mod_eq_of_lt (pv ▸ jQ),if_neg (Nat.ne_of_gt jp)] at cf
    exact nz cf
  have sm : C<p^(f+u):=by rw [←pv];have :=succ J;omega
  have posC : 0<C:=by have:=Nat.mul_pos ep jp;omega
  have form:=singleton_block_model one hd A hp size hq (f+u) e C (q*D)
    (by change q*C=_;rw [eq,Nat.mul_add,←pv];ac_rfl) sm fits (Nat.mul_pos ep posC) G rep
  rw [←pv] at form;exact ⟨eq,g,form⟩

end MZV.ThakurGauss

