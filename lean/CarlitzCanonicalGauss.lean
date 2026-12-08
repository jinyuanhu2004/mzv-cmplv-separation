import CarlitzCanonicalStrictGauge
import ThakurGaussBaseline

/-! Exact Gauss orders for binomial factors and the first strict gauge. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient CarlitzResidues ValueAlgebra Joint ThakurGauss
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

structure LeastChart (F : Series (Coefficient one dom)) (v : Int) : Prop where
  bound : ChartBound one dom F v
  attained : ∃ i,FractionOrder dom (F.coeff i) v

theorem exact_le_lower {z : Coefficient one dom} {v j : Int} (o : FractionOrder dom z v)
    (bound : Lower one dom z j) : j≤v := by
  rcases bound with zero|⟨k,ord,low⟩
  · exact False.elim (fracOrder_nonzero one dom o zero)
  · exact order_unique o ord ▸ low

theorem lower_sub {x y : Coefficient one dom} {i j : Int} (xv : FractionOrder dom x i)
    (yv : Lower one dom y j) (lt : i<j) : FractionOrder dom (x-y) i := by
  rcases yv with zero|⟨k,ky,le⟩
  · simpa only [zero,sub_eq_add_neg,neg_zero,add_zero] using xv
  · exact fracOrder_sub one dom xv ky (by omega)

theorem sub_lower {x y : Coefficient one dom} {i j : Int} (xv : Lower one dom x j)
    (yv : FractionOrder dom y i) (lt : i<j) : FractionOrder dom (x-y) i := by
  have eq : x-y= -(y-x) := by apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
  rw [eq];exact fracOrder_neg one dom (lower_sub one dom yv xv lt)

theorem least_chart_exists {F : Series (Coefficient one dom)} {m : Nat} (bd : Bounded F m) (nz : F≠0) :
    ∃ v,LeastChart one dom F v := by
  have finite (n : Nat) : (∀ i,i<n → F.coeff i=0) ∨
      ∃ j v,j<n ∧ FractionOrder dom (F.coeff j) v ∧ ∀ i,i<n → Lower one dom (F.coeff i) v := by
    induction n with
    | zero => exact Or.inl (by omega)
    | succ n ih =>
      by_cases z : F.coeff n=0
      · rcases ih with low|⟨j,v,jl,jo,small⟩
        · exact Or.inl (fun i hi => by by_cases eq : i=n <;> simp_all <;> exact low i (by omega))
        · exact Or.inr ⟨j,v,by omega,jo,fun i hi => by
            by_cases eq : i=n
            · exact Or.inl (eq ▸ z)
            · exact small i (by omega)⟩
      · obtain ⟨s,ord⟩ := fracOrder_exists one dom z
        rcases ih with low|⟨j,v,jl,jo,small⟩
        · exact Or.inr ⟨n,s,by omega,ord,fun i hi => by
            by_cases eq : i=n
            · exact Or.inr ⟨s,eq ▸ ord,Int.le_refl _⟩
            · exact Or.inl (low i (by omega))⟩
        · by_cases he : s≤v
          · exact Or.inr ⟨n,s,by omega,ord,fun i hi => by
              by_cases eq : i=n
              · exact Or.inr ⟨s,eq ▸ ord,Int.le_refl _⟩
              · exact (small i (by omega)).mono one dom he⟩
          · exact Or.inr ⟨j,v,by omega,jo,fun i hi => by
              by_cases eq : i=n
              · exact Or.inr ⟨s,eq ▸ ord,by omega⟩
              · exact small i (by omega)⟩
  rcases finite (m+1) with zero|⟨j,v,jl,jo,small⟩
  · apply False.elim (nz ?_);apply Series.ext;funext i
    by_cases le : i≤m
    · exact zero i (by omega)
    · exact bd i (by omega)
  · refine ⟨v,fun i => ?_,j,jo⟩
    by_cases le : i≤m
    · exact small i (by omega)
    · exact Or.inl (bd i (by omega))

def binomial (k : Nat) (c d : Coefficient one dom) := Lift c-monomial k d

private theorem bin_coeff (k : Nat) (c d : Coefficient one dom) (P : Series (Coefficient one dom)) (j : Nat) :
    (binomial one dom k c d*P).coeff j=c*P.coeff j-(if k≤j then d*P.coeff (j-k) else 0) := by
  rw [binomial,sub_mul];change (Lift c*P).coeff j-(monomial k d*P).coeff j=_
  rw [lift_coeff,monomial_mul_coeff]

/-- Multiplication by a binomial with a unique dominant monomial has exact
Gauss order v+min(i,j), with no restrictions on how many coefficients of
the input polynomial attain its own order. -/
theorem least_binomial {k : Nat} (c d : Coefficient one dom) {i j v : Int}
    (ci : FractionOrder dom c i) (dj : FractionOrder dom d j) (dist : i≠j)
    {P : Series (Coefficient one dom)} (pv : LeastChart one dom P v) :
    LeastChart one dom (binomial one dom k c d*P) (min i j+v) := by
  have lc : Lower one dom c (min i j) := Or.inr ⟨i,ci,Int.min_le_left ..⟩
  have ld : Lower one dom d (min i j) := Or.inr ⟨j,dj,Int.min_le_right ..⟩
  obtain ⟨w,hw⟩ := pv.attained
  refine ⟨fun n => ?_,?_⟩
  · rw [bin_coeff,sub_eq_add_neg]
    apply Lower.add one dom (lc.mul one dom (pv.bound n))
    apply Lower.neg one dom
    split
    · exact ld.mul one dom (pv.bound _)
    · exact Or.inl rfl
  · by_cases ij : i<j
    · refine ⟨w,?_⟩;rw [Int.min_eq_left (by omega),bin_coeff]
      apply lower_sub one dom (fracOrder_mul one dom ci hw) (j:=j+v) _ (by omega)
      split
      · exact (show Lower one dom d j from Or.inr ⟨_,dj,Int.le_refl _⟩).mul one dom (pv.bound _)
      · exact Or.inl rfl
    · refine ⟨w+k,?_⟩;rw [Int.min_eq_right (by omega),bin_coeff,if_pos (by omega : k≤w+k),Nat.add_sub_cancel]
      apply sub_lower one dom (j:=i+v) _ (fracOrder_mul one dom dj hw) (by omega)
      exact (show Lower one dom c i from Or.inr ⟨_,ci,Int.le_refl _⟩).mul one dom (pv.bound _)

theorem theta_power_order (n : Nat) : FractionOrder dom (powK (K:=Coefficient one dom) (theta one dom) n) (-(n:Int)) := by
  simpa using fracOrder_pow one dom (theta_order one dom) n

private theorem dilate_node (y c : Coefficient one dom) (k : Nat) :
    (dilate y).cast (nodeFactor k c)=binomial one dom k c (powK y k) := by
  rw [nodeFactor,map_sub,dilate_lift]
  unfold binomial;congr 1
  apply Series.ext;funext i
  change powK y i*(if i=k then 1 else 0)=if i=k then powK y k else 0
  by_cases e : i=k <;> simp [e,mul_zero,mul_one]

theorem dilated_spread_bound {q m : Nat} (hq : 1<q) (F : Series (Coefficient one dom))
    (bd : Bounded F m) {β : Int} (cb : ChartBound one dom ((dilate (powK (theta one dom) q)).cast F) β) :
    ChartBound one dom ((dilate (powK (theta one dom) q)).cast (spread q F)) (β-(q*(q-1)*m:Nat)) := by
  let θ := theta one dom
  let y := powK θ q
  intro n
  change Lower one dom (powK y n*(if n%q=0 then F.coeff (n/q) else 0)) _
  by_cases dv : n%q=0
  · rw [if_pos dv]
    let i := n/q
    have ni : q*i=n := by dsimp only [i];have := Nat.mod_add_div n q;omega
    by_cases im : i≤m
    · let u := q*(q-1)*i
      have ex : powK y n=powK θ u*powK y i := by
        dsimp only [y];rw [pow_iters,pow_iters,←FieldMoments.pow_add];congr 1
        dsimp only [u]
        rw [←ni,Nat.mul_assoc,←Nat.mul_add];congr 1
        rw [←Nat.succ_mul];congr 1;omega
      have coeff := cb i
      change Lower one dom (powK y i*F.coeff i) β at coeff
      change Lower one dom (powK y n*F.coeff i) _
      rw [ex,mul_assoc]
      have ord : Lower one dom (powK θ u) (-(u:Int)) := Or.inr ⟨_,theta_power_order one dom u,Int.le_refl _⟩
      apply (ord.mul one dom coeff).mono one dom
      have le : u≤q*(q-1)*m := Nat.mul_le_mul_left _ im
      omega
    · rw [bd _ (by omega),mul_zero];exact Or.inl rfl
  · rw [if_neg dv,mul_zero];exact Or.inl rfl

private theorem strict_multiplier {q s V : Nat} (hq : 1<q) (dominate : q*s<V)
    (t : Nat) (F : Series (Coefficient one dom)) {β : Int} (lf : LeastChart one dom F β) :
    let θ := theta one dom;let y := powK θ q;
    LeastChart one dom ((dilate y).cast (nodeFactor s (powK θ V))*(powK ((dilate y).cast (nodeFactor 1 θ)) t*F))
      (β-(q*t:Nat)-(V:Int)) := by
  let θ := theta one dom
  let y := powK θ q
  let U := binomial one dom 1 θ y
  have t0 := theta_order one dom
  have tq := theta_power_order one dom q
  have power (n : Nat) : LeastChart one dom (powK U n*F) (β-(q*n:Nat)) := by
    induction n with
    | zero => simpa only [powK,one_mul,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] using lf
    | succ n ih =>
      have pr := least_binomial one dom (k:=1) θ y t0 tq (by omega) ih
      change LeastChart one dom (U*(powK U n*F)) _ at pr
      rw [Int.min_eq_right (by omega)] at pr
      rw [powK,mul_assoc,Nat.mul_succ];exact (show -(q:Int)+(β-(q*n:Nat))=β-((q*n+q:Nat):Int) by omega) ▸ pr
  have main := least_binomial one dom (k:=s) (powK θ V) (powK θ (q*s)) (theta_power_order one dom V)
     (theta_power_order one dom (q*s)) (by omega) (power t)
  rw [Int.min_eq_left (by omega)] at main
  change LeastChart one dom ((dilate y).cast _*(powK ((dilate y).cast _) t*F)) _
  rw [dilate_node,dilate_node,show powK y 1=y by rw [powK,powK,mul_one],show powK y s=powK θ (q*s) from pow_iters θ q s]
  exact (show -(V:Int)+(β-(q*t:Nat))=β-(q*t:Nat)-(V:Int) by omega) ▸ main

/-- The first Frobenius chart of a strict reduced-gauge solution has
infinity order at least 2V−B in every coefficient. -/
theorem strict_solution_bound {q s V B m t : Nat} (hq : 1<q) (bs : B=q*s) (bv : B<V)
    (budget : (q-1)*m≤s+t) (F H : Series (Coefficient one dom)) (bd : Bounded F m)
    (gauge : spread q F=nodeFactor s (powK (theta one dom) V)*(powK (nodeFactor 1 (theta one dom)) t*F)+H)
    (force : ChartBound one dom ((dilate (powK (theta one dom) q)).cast H) ((V:Int)-(q*t:Nat)-(B:Int))) :
    ChartBound one dom ((dilate (powK (theta one dom) q)).cast F) (2*(V:Int)-(B:Int)) := by
  let θ := theta one dom;let y := powK θ q;let C := dilate y;let Z := C.cast F
  have bz : Bounded Z m := fun n hn => by change powK y n*F.coeff n=0;rw [bd n hn,mul_zero]
  by_cases zero : Z=0
  · exact fun i => Or.inl (congrArg (fun f : Series (Coefficient one dom) => f.coeff i) zero)
  obtain ⟨β,ord⟩ := least_chart_exists one dom bz zero
  apply chart_mono one dom ord.bound
  by_cases yes : 2*(V:Int)-(B:Int)≤β
  · exact yes
  have small := dilated_spread_bound one dom hq F bd ord.bound
  let U := C.cast (nodeFactor s (powK θ V))*(powK (C.cast (nodeFactor 1 θ)) t*Z)
  have mult : LeastChart one dom U (β-(q*t:Nat)-(V:Int)) := strict_multiplier one dom hq (by omega) t Z ord
  obtain ⟨n,atn⟩ := mult.attained
  have geq := congrArg C.cast gauge
  change C.cast (spread q F)=C.cast (_*_+H) at geq
  rw [C.add,C.mul,C.mul,C.pow] at geq
  change C.cast (spread q F)=U+C.cast H at geq
  have co := congrArg (fun P : Series (Coefficient one dom) => P.coeff n) geq
  change (C.cast (spread q F)).coeff n=U.coeff n+(C.cast H).coeff n at co
  have diff : (C.cast (spread q F)).coeff n-(C.cast H).coeff n=U.coeff n := by rw [co,sub_eq_add_neg,add_assoc,add_neg,add_zero]
  rw [←diff] at atn
  have margin : q*(q-1)*m≤B+q*t := by
    have s := Nat.mul_le_mul_left q budget
    rwa [Nat.mul_add,←bs,←Nat.mul_assoc] at s
  let d := β-(q*t:Nat)-(V:Int)+1
  have lh : Lower one dom ((C.cast H).coeff n) d := (force n).mono one dom (by dsimp [d];omega)
  have ls : Lower one dom ((C.cast (spread q F)).coeff n) d := (small n).mono one dom (by dsimp [d];omega)
  have both := ls.add one dom (lh.neg one dom)
  rw [←sub_eq_add_neg] at both
  have bad := exact_le_lower one dom atn both
  dsimp [d] at bad;omega

end MZV.CarlitzCanonical
