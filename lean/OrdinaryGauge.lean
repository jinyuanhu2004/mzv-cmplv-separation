import CarlitzCanonicalMixedGauge
import EvenSingleton
/-! Change of coordinates from the verified normalized analytic kernel in
Z=y/θ to the ordinary polynomial difference g(y^q)−(θ−y)^w g(y). -/
namespace MZV.OrdinaryGauge
open Thakur CutoffRing Carlitz Carlitz.Analytic Carlitz.Analytic.Kernel
open CarlitzInterpolation FieldMoments FiniteFieldAverage CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical ValueAlgebra Joint
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd
local notation "ι" => incl one hd
local notation "θ" => theta one hd
private local instance : Std.Associative (fun x y : R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : R=>x*y) := ⟨mul_comm⟩
private local instance : Std.Associative (fun x y : Series R=>x*y) := ⟨mul_assoc⟩
private local instance : Std.Commutative (fun x y : Series R=>x*y) := ⟨mul_comm⟩

def ordinary (F : Rows K) : Series R := ⟨fun i=>(incl one hd).cast (CarlitzSubspace.X i*F i)⟩
private def lifted (d k : Nat) (c : Series K) : Series R := monomial k ((incl one hd).cast (CarlitzSubspace.X d*c))

theorem ordinary_zero : ordinary one hd (fun _=>0)=0 := by
  apply Series.ext;funext i
  change (incl one hd).cast (CarlitzSubspace.X i*0)=0;rw [mul_zero,(incl one hd).zero]

theorem ordinary_add (F G : Rows K) :
    ordinary one hd (fun i=>F i+G i)=ordinary one hd F+ordinary one hd G := by
  apply Series.ext;funext i
  change (incl one hd).cast (CarlitzSubspace.X i*(F i+G i))=_
  rw [mul_add,(incl one hd).add];rfl

theorem ordinary_sub (F G : Rows K) :
    ordinary one hd (fun i=>F i-G i)=ordinary one hd F-ordinary one hd G := by
  apply Series.ext;funext i
  change (incl one hd).cast (CarlitzSubspace.X i*(F i-G i))=_
  rw [mul_sub,map_sub (incl one hd)];rfl

private theorem basis_eq (k : Nat) (c : Series K) :
    ordinary one hd (fun i=>if i=k then c else 0)=lifted one hd k k c := by
  apply Series.ext;funext i
  change (incl one hd).cast (CarlitzSubspace.X i*(if i=k then c else 0))=if i=k then _ else 0
  split
  · subst i;rfl
  · rw [mul_zero,(incl one hd).zero]

private theorem shifted (d k : Nat) (c : Series K) :
    nodeFactor 1 θ*lifted one hd (d+1) k c=lifted one hd d k c-lifted one hd (d+1) (k+1) c := by
  have cancel : θ*(incl one hd).cast (CarlitzSubspace.X (d+1)*c)=(incl one hd).cast (CarlitzSubspace.X d*c) := by
    rw [show d+1=1+d by omega,←Xadd,mul_assoc,(incl one hd).mul,←mul_assoc,theta_x,one_mul]
  apply Series.ext;funext i;rw [node_coeff]
  change θ*(if i=k then _ else 0)-(if 1≤i then (if i-1=k then _ else 0) else 0)=
    (if i=k then _ else 0)-(if i=k+1 then _ else 0)
  by_cases eq : i=k
  · simp only [if_pos eq];rw [cancel,if_neg (by omega : ¬ i=k+1)]
    by_cases pos : 1≤i
    · rw [if_pos pos,if_neg (by omega)]
    · rw [if_neg pos]
  · simp only [if_neg eq,mul_zero]
    by_cases pos : 1≤i
    · rw [if_pos pos];by_cases eq' : i=k+1
      · rw [if_pos eq',if_pos (by omega)]
      · rw [if_neg eq',if_neg (by omega)]
    · rw [if_neg pos,if_neg (by omega : ¬i=k+1)]

theorem ordinary_den (w k : Nat) (c : Series K) :
    ordinary one hd (denRows w k c)=powK (nodeFactor 1 θ) w*lifted one hd (k+w) k c := by
  induction w generalizing k with
  | zero => exact (basis_eq one hd k c).trans (one_mul _).symm
  | succ w ih =>
    rw [denRows,ordinary_sub,ih k,ih (k+1),show k+1+w=k+w+1 by omega,←mul_sub,←shifted,
      powK];ac_rfl

private theorem spread_mono {q : Nat} (hq : 0<q) (k : Nat) (v : R) :
    spread q (monomial k v)=monomial (q*k) v := by
  apply Series.ext;funext i
  change (if i%q=0 then (if i/q=k then v else 0) else 0)=if i=q*k then v else 0
  by_cases e : i=q*k
  · subst i;rw [Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ hq,if_pos rfl,if_pos rfl]
  · rw [if_neg e];split
    · rename_i h;have hh:=Nat.mod_add_div i q;rw [h,Nat.zero_add] at hh
      rw [if_neg (fun z=>e (by rw [←hh];exact congrArg (q*·) z))]
    · rfl

theorem ordinary_generator {q w k : Nat} (hq : 1<q) (ad : (q-1)*k≤w) (c : Series K) :
    ordinary one hd (generator q w k c)=spread q (lifted one hd (k+w) k c)-
      powK (nodeFactor 1 θ) w*lifted one hd (k+w) k c := by
  change ordinary one hd (fun i=>(if i=q*k then CarlitzSubspace.X (w-(q-1)*k)*c else 0)-denRows w k c i)=_
  rw [ordinary_sub,basis_eq,ordinary_den];unfold lifted;rw [spread_mono one hd (by omega : 0<q)]
  have hqk : (q-1)*k+k=q*k := by rw [←Nat.succ_mul,show (q-1).succ=q by omega]
  congr 1
  rw [←mul_assoc,Xadd,show q*k+(w-(q-1)*k)=k+w by omega]

private def poly (w : Nat) : List (Nat×Series K) → Series R
  | [] => 0
  | (k,c)::t => lifted one hd (k+w) k c+poly w t

private theorem spread_add {q : Nat} (F G : Series R) : spread q (F+G)=spread q F+spread q G := by
  apply Series.ext;funext i
  change (if i%q=0 then F.coeff (i/q)+G.coeff (i/q) else 0)=
    (if i%q=0 then _ else 0)+(if i%q=0 then _ else 0)
  split <;> first | rfl | exact (add_zero _).symm

private theorem spread_zero (q : Nat) : spread q (0:Series R)=0 := by
  apply Series.ext;funext i
  change (if i%q=0 then (0:R) else 0)=0;simp

theorem polynomial_gauge {q w : Nat} (hq : 1<q) (g : List (Nat×Series K))
    (adm : ∀ t∈g,(q-1)*t.1≤w) :
    ordinary one hd (fun i=>sumGenerators q w i g)=spread q (poly one hd w g)-
      powK (nodeFactor 1 θ) w*poly one hd w g := by
  induction g with
  | nil =>
    change ordinary one hd (fun _=>0)=spread q 0-powK _ _*0
    rw [ordinary_zero,spread_zero,mul_zero,sub_eq_add_neg,add_neg]
  | cons t g ih =>
    obtain ⟨k,c⟩:=t
    change ordinary one hd (fun i=>generator q w k c i+sumGenerators q w i g)=_
    rw [ordinary_add,ordinary_generator one hd hq (adm (k,c) (List.mem_cons_self ..)),
      ih (fun t ht=>adm t (List.mem_cons_of_mem _ ht)),poly,spread_add,mul_add]
    have na (a b : Series R) : -(a+b)= -a + -b := by
      symm;apply neg_unique
      calc
        _ = (-a+a)+(-b+b) := by
          letI : Std.Associative (fun x y : Series R=>x+y) := ⟨add_assoc⟩
          letI : Std.Commutative (fun x y : Series R=>x+y) := ⟨add_comm⟩
          ac_rfl
        _ = 0 := by rw [left_neg,left_neg,add_zero]
    rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,na]
    letI : Std.Associative (fun x y : Series R=>x+y) := ⟨add_assoc⟩
    letI : Std.Commutative (fun x y : Series R=>x+y) := ⟨add_comm⟩
    ac_rfl

private theorem degree {q w : Nat} (hq : 1<q) (g : List (Nat×Series K))
    (adm : ∀ t∈g,(q-1)*t.1≤w) : Bounded (poly one hd w g) (w/(q-1)) := by
  induction g with
  | nil => exact fun _ _=>rfl
  | cons t l ih =>
    obtain ⟨k,c⟩:=t
    have le : k≤w/(q-1) := (Nat.le_div_iff_mul_le (by omega : 0<q-1)).mpr
      ((Nat.mul_comm ..) ▸ (adm (k,c) (List.mem_cons_self ..)))
    apply bounded_add _ (ih (fun t ht=>adm t (List.mem_cons_of_mem _ ht)))
    exact fun i hi=>if_neg (by omega)


private theorem scaled_rows (a : Series K) (F : Rows K) :
    ordinary one hd (fun i=>a*F i)=Lift ((incl one hd).cast a)*ordinary one hd F := by
  apply Series.ext;funext i;rw [lift_coeff]
  change (incl one hd).cast (CarlitzSubspace.X i*(a*F i))=(incl one hd).cast a*(incl one hd).cast (CarlitzSubspace.X i*F i)
  rw [←(incl one hd).mul,←mul_assoc,mul_comm (CarlitzSubspace.X i) a,mul_assoc]

def rationalCoefficients (F : Series R) := ∀i,IsRational hd (F.coeff i)

theorem embedded_rational {a : Series K} (p : Polynomial a) : IsRational hd ((incl one hd).cast a) :=
  ⟨a,1,seriesOne one,p,one_poly,rfl⟩

theorem inv_polynomial {D : Series K} (pd : Polynomial D) (nz : D≠0) :
    ∃ s : R, IsRational hd s ∧ s*(incl one hd).cast D=1 := by
  refine ⟨frac hd 1 D nz,⟨1,D,nz,one_poly,pd,rfl⟩,?_⟩
  apply Quotient.sound;change ((1:Series K)*D)*1=1*(D*1);rw [mul_one,mul_one]

private theorem coefficients (w : Nat) (g : List (Nat×Series K)) (pc : ∀t∈g,Polynomial t.2) :
    rationalCoefficients one hd (poly one hd w g) := by
  induction g with
  | nil => exact fun _=>rational_zero one hd
  | cons t g ih =>
    obtain ⟨k,c⟩:=t
    intro i;apply rational_add hd _ (ih (fun t ht=>pc t (List.mem_cons_of_mem _ ht)) i)
    change IsRational hd (if i=k then (incl one hd).cast (CarlitzSubspace.X (k+w)*c) else (0:R))
    split
    · obtain ⟨m,hm⟩:=pc (k,c) (List.mem_cons_self ..)
      exact embedded_rational one hd ⟨_,bounded_mul (bounded_X (k+w)) hm⟩
    · exact rational_zero one hd

def Solves (q w : Nat) (F : Series R) :=
  ∃ b : Series R, Bounded b (w/(q-1)) ∧ rationalCoefficients one hd b ∧ spread q b=powK (nodeFactor 1 θ) w*b+F

private theorem solves_rows {q w : Nat} (hq : 1<q) (F : Rows K) (g : List (Nat×Series K))
    (adm : ∀ t∈g,(q-1)*t.1≤w) (pc : ∀ t∈g,Polynomial t.2) (eq : F=fun i=>sumGenerators q w i g) :
    Solves one hd q w (ordinary one hd F) := by
  refine ⟨poly one hd w g,degree one hd hq g adm,coefficients one hd w g pc,?_⟩
  rw [eq,polynomial_gauge one hd hq g adm,sub_eq_add_neg,add_comm (powK _ _*_) _,add_assoc,
    left_neg,add_zero]

theorem solves_scale {q w : Nat} {F : Series R} (s : R) (rs : IsRational hd s) (h : Solves one hd q w F) :
    Solves one hd q w (Lift s*F) := by
  obtain ⟨b,bd,rb,eq⟩:=h
  refine ⟨Lift s*b,fun n hn=>by rw [lift_coeff,bd n hn,mul_zero],fun i=>by rw [lift_coeff];exact rational_mul hd rs (rb i),?_⟩
  rw [spread_scale,eq,mul_add];congr 1;ac_rfl

/-- Coefficientwise convergence of the normalized rational rows to a
period-line value gives the ordinary polynomial gauge. -/
theorem from_period_rows {p f q w b m : Nat} (hq : 1<q) (size : q=p^f)
    (fr : Geometric.Frobenius K p) (pw : 0<w) (F : Rows K)
    (bounded : ∀i, Bounded (F i) m) (supp : ∀i,b<i → F i=0) (conv : (q-1)*b<q*w)
    (v : Series K) (lim : Jets.Converges q w b F v) (per : Jets.PeriodLine q w v) :
    Solves one hd q w (ordinary one hd F) := by
  rcases per with rfl|period
  · have hz : Vanishes q w b F := fun j=>by obtain ⟨L,H⟩:=lim j;exact ⟨L,fun n hn=>H n hn j (Nat.le_refl _)⟩
    obtain ⟨g,adm,eq⟩:=gauge_of_vanishes hq pw conv F (fun i _=>bounded i) hz
    apply solves_rows one hd hq F g (fun t ht=>Nat.le_of_lt (adm t ht).2.1) (fun t ht=>(adm t ht).2.2)
    funext i
    by_cases le : i≤b
    · exact eq i le
    · rw [supp i (by omega),sum_support hq adm (by omega)]
  · obtain ⟨k,wt⟩:=period.1
    have hk : 0<k := by by_cases h : k=0 <;> first | (subst k;simp at wt;omega) | omega
    have per' : Jets.PeriodLine q w v := Or.inr period
    obtain ⟨D,P,⟨d,bd⟩,⟨a,ba⟩,D0,_,rel⟩:=Weak.period_data hq wt F 1 ⟨0,bounded_X 0⟩ rfl _ v lim per'
      (fun n=>(one_mul _).symm)
    subst w
    have small : b<q*k := by
      apply Nat.lt_of_mul_lt_mul_left (a:=q-1)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm (q-1) q] using conv
    obtain ⟨g,adm,eq⟩:=gauge_of_period_relation hq size fr hk one hd F D P bounded supp bd ba small rel
    let all:=(k,P)::g
    let w:=(q-1)*k
    have e : k+w=q*k := by dsimp [w];rw [Nat.add_comm,←Nat.succ_mul,show (q-1).succ=q by omega]
    have h := solves_rows one hd hq (fun i=>D*F i) all (by
      intro t ht;rcases List.mem_cons.mp ht with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (adm t h).2.1) (by
      intro t ht;rcases List.mem_cons.mp ht with rfl|h
      · exact ⟨a,ba⟩
      · exact (adm t h).2.2) (by
      funext i
      change D*F i=generator q w k P i+sumGenerators q w i g
      by_cases low : i≤q*k-1
      · have hi:=eq i low
        change D*F i-generator q w k P i=_ at hi
        rw [←hi,add_comm,sub_plus]
      · have high : b<i := by omega
        have gz : generator q w k P i=0 := by
          by_cases same : i=k+w
          · subst i;exact critical_top hq size fr P
          · exact generator_support_le hq (Nat.le_refl w) P (by omega)
        rw [supp i high,mul_zero,gz,sum_support hq adm (by omega),add_zero])
    have dn : D≠0 := fun z=>one (D0.symm.trans (congrArg (fun t : Series K=>t.coeff 0) z))
    obtain ⟨s',rs,su⟩:=inv_polynomial one hd ⟨d,bd⟩ dn
    have out:=solves_scale one hd s' rs h
    rw [scaled_rows,←mul_assoc,←constants.mul,su,constants.one,one_mul] at out
    exact out

end MZV.OrdinaryGauge
