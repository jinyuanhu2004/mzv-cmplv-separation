import ThakurCriticalHead
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open MZV.Carlitz.Analytic (Bounded bounded_X bounded_mul)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

def scaledPoly (y : R) (P : Polynomial.Poly R) : Polynomial.Poly R := ⟨(dilate y).cast P.val,by
  obtain ⟨b,bd⟩:=P.property
  exact ⟨b,fun i h=>by change powK y i*P.val.coeff i=0;rw [bd i h,mul_zero]⟩⟩

theorem scaled_eval (y : R) (P : Polynomial.Poly R) :
    (Polynomial.evaluate (1:R)).cast (scaledPoly one hd y P)=(Polynomial.evaluate y).cast P := by
  obtain ⟨b,bd⟩:=P.property
  have sb : Bounded (scaledPoly one hd y P).val b := fun i h=>by
    change powK y i*P.val.coeff i=0;rw [bd i h,mul_zero]
  change Polynomial.chosenValue 1 _=Polynomial.chosenValue y _
  rw [Polynomial.value_eq 1 _ sb,Polynomial.value_eq y _ bd]
  apply same_sum;intro i _
  change powK y i*P.val.coeff i*powK (1:R) i=P.val.coeff i*powK y i
  rw [pow_one_base,mul_one,mul_comm]

def monoPoly (u : Nat) (c : R) : Polynomial.Poly R := ⟨monomial u c,u,fun _i hi=>if_neg (by omega)⟩

theorem mono_eval_one (u : Nat) (c : R) : (Polynomial.evaluate (1:R)).cast (monoPoly one hd u c)=c := by
  change Polynomial.chosenValue (1:R) _=c
  rw [Polynomial.value_eq 1 _ (m:=u) (fun _i hi=>if_neg (by omega))]
  change eval (monomial u c).coeff (u+1) (1:R)=c
  rw [eval_mono _ _ _ _ (by omega),pow_one_base,mul_one]

private theorem lower_mono {i : Int} (u : Nat) (c : R) (b : Lower one hd c i) :
    ChartBound one hd (monomial u c) i := by
  intro k;change Lower one hd (if k=u then c else 0) i;split
  · exact b
  · exact Or.inl rfl

private theorem nodes_scaled (Q : Nat) :
    (dilate (powK θ Q)).cast (nodeFactor 1 θ)=binomial one hd 1 θ (powK θ Q) := by
  rw [nodeFactor,map_sub,dilate_lift]
  unfold binomial;congr 1
  apply Series.ext;funext i
  change powK (powK θ Q) i*(if i=1 then 1 else 0)=if i=1 then _ else 0
  by_cases e : i=1
  · subst i;simp [powK,mul_one]
  · simp only [if_neg e,mul_zero]

/-- The factor θ−θ^Q X has a unique lower coefficient for Q>1. -/
theorem least_strict_chart {Q w : Nat} (hQ : 1<Q) {g : Series R} {v : Int}
    (gv : LeastChart one hd ((dilate (powK θ Q)).cast g) v) :
    LeastChart one hd ((dilate (powK θ Q)).cast (powK (nodeFactor 1 θ) w*g)) (v-(Q*w:Nat)) := by
  rw [(dilate _).mul,(dilate _).pow,nodes_scaled]
  induction w with
  | zero => simpa only [powK,one_mul,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] using gv
  | succ w ih =>
    have vj:=least_binomial one hd (k:=1) θ (powK θ Q) (theta_order one hd) (theta_power_order one hd Q)
      (by omega) ih
    rw [Int.min_eq_right (by omega)] at vj
    rw [powK,mul_assoc,Nat.mul_succ]
    exact (show -(Q:Int)+(v-((Q*w:Nat):Int))=v-((Q*w+Q:Nat):Int) by omega) ▸ vj

/-- At Q=1 the two coefficients of θ(1−X) have equal order. The first
attaining coefficient of the input cannot cancel with its predecessor. -/
private theorem tied_factor {P : Series R} {v : Int} (h : LeastChart one hd P v) :
    LeastChart one hd (binomial one hd 1 θ θ*P) ((-1)+v) := by
  have val:=theta_order one hd
  have low : Lower one hd θ (-1):=Or.inr ⟨_,val,Int.le_refl _⟩
  have coeff (j : Nat) : (binomial one hd 1 θ θ*P).coeff j=
      θ*P.coeff j-(if 1≤j then θ*P.coeff (j-1) else 0) := by
    rw [binomial,sub_mul];change (Lift θ*P).coeff j-(monomial 1 θ*P).coeff j=_
    rw [lift_coeff,monomial_mul_coeff]
  obtain ⟨i,ord,first⟩:=leastN h.attained
  refine ⟨fun j=>?_,i,?_⟩
  · rw [coeff,sub_eq_add_neg]
    apply (low.mul one hd (h.bound j)).add one hd
    apply Lower.neg one hd;split
    · exact low.mul one hd (h.bound _)
    · exact Or.inl rfl
  · rw [coeff];apply lower_sub one hd (fracOrder_mul one hd val ord) (j:=(-1)+(v+1)) _ (by omega)
    split
    · rename_i pos
      apply low.mul one hd
      rcases h.bound (i-1) with z|⟨n,on,le⟩
      · exact Or.inl z
      · have ne : n≠v:=by intro e;subst n;have :=first _ on;omega
        exact Or.inr ⟨n,on,by omega⟩
    · exact Or.inl rfl

theorem least_strict_chart_pos {Q w : Nat} (hQ : 0<Q) {g : Series R} {v : Int}
    (gv : LeastChart one hd ((dilate (powK θ Q)).cast g) v) :
    LeastChart one hd ((dilate (powK θ Q)).cast (powK (nodeFactor 1 θ) w*g)) (v-(Q*w:Nat)) := by
  by_cases big : 1<Q
  · exact least_strict_chart one hd big gv
  have eq : Q=1:=by omega
  subst Q
  rw [(dilate _).mul,(dilate _).pow,nodes_scaled,show powK θ 1=θ by rw [powK,powK,mul_one],Nat.one_mul]
  have h : LeastChart one hd ((dilate θ).cast g) v := by simpa only [powK,mul_one] using gv
  induction w with
  | zero => simpa only [powK,one_mul,Int.natCast_zero,Int.sub_zero] using h
  | succ w ih =>
    rw [powK,mul_assoc]
    have step:=tied_factor one hd ih
    exact (show (-1:Int)+(v-w)=v-((w+1:Nat):Int) by omega) ▸ step

/-- Every noncritical term of the shifted polynomial g(y^q) is strictly
higher than the Gauss level of (θ−y)^w g at y=θ^Q X. -/
theorem shift_remainder_pos {q Q w k : Nat} (hq : 1<q) (hQ : 0<Q) (wk : w=(q-1)*k)
    (g : Series R) (bg : Bounded g k) {v : Int}
    (gv : ChartBound one hd ((dilate (powK θ Q)).cast g) v) :
    let y:=powK θ Q
    ChartBound one hd ((dilate y).cast (spread q g)-monomial (q*k) (powK y (q*k)*g.coeff k))
      (v-(Q*w:Nat)+1) := by
  dsimp only
  intro i
  let y:=powK θ Q
  change Lower one hd (powK y i*(if i%q=0 then g.coeff (i/q) else 0)-
    (if i=q*k then powK y (q*k)*g.coeff k else 0)) _
  by_cases top : i=q*k
  · subst i;rw [Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ (by omega),if_pos rfl,sub_eq_add_neg,add_neg];exact Or.inl rfl
  · rw [if_neg top,sub_eq_add_neg,neg_zero,add_zero]
    by_cases div : i%q=0
    · rw [if_pos div]
      let j:=i/q
      have ij : q*j=i := by dsimp [j];have e:=Nat.mod_add_div i q;omega
      by_cases jk : j<k
      · have ratio : i=(q-1)*j+j := by rw [←Nat.succ_mul,show (q-1).succ=q by omega,ij]
        have val:=theta_power_order one hd (Q*((q-1)*j))
        have extra : Lower one hd (powK y ((q-1)*j)) (-((Q*((q-1)*j):Nat):Int)) := by
          dsimp only [y];rw [pow_iters];exact Or.inr ⟨_,val,Int.le_refl _⟩
        have o:=extra.mul one hd (gv j)
        change Lower one hd (powK y _*(powK y j*g.coeff j)) _ at o
        change Lower one hd (powK y i*g.coeff j) _
        rw [ratio,FieldMoments.pow_add,mul_assoc]
        apply o.mono one hd
        have le:=Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left jk (by omega : 0<q-1)) (by omega : 0<Q)
        rw [←wk] at le;omega
      · have lt : k<j := by
          by_cases e : k=j
          · rw [←e] at ij;exact False.elim (top ij.symm)
          · omega
        rw [bg _ lt,mul_zero];exact Or.inl rfl
    · rw [if_neg div,mul_zero];exact Or.inl rfl

theorem shift_remainder {q Q w k : Nat} (hq : 1<q) (hQ : 1<Q) (wk : w=(q-1)*k)
    (g : Series R) (bg : Bounded g k) {v : Int}
    (gv : ChartBound one hd ((dilate (powK θ Q)).cast g) v) :
    let y:=powK θ Q
    ChartBound one hd ((dilate y).cast (spread q g)-monomial (q*k) (powK y (q*k)*g.coeff k))
      (v-(Q*w:Nat)+1) :=
  shift_remainder_pos one hd hq (by omega) wk g bg gv

end MZV.ThakurGauss
