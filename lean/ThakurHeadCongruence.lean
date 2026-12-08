import ThakurOriginHead
import ThakurCriticalRoot

/-! A comparison of residue heads of weights congruent modulo q−1.
The Artin–Schreier equation gives the congruence directly, without Lucas sums. -/
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
variable {S : Type u} [CutoffRing S]

/-- Divisibility by the n-th power of the chart variable Y. -/
def Multiple (Y : S) (n : Nat) (v : S) := ∃ t,v=powK Y n*t
namespace Multiple
variable {Y z w : S} {a b : Nat}
theorem zero (Y : S) (k : Nat) : Multiple Y k 0 := ⟨0,(mul_zero _).symm⟩
theorem pow (Y : S) (k : Nat) : Multiple Y k (powK Y k) := ⟨1,(mul_one _).symm⟩
theorem all (Y z : S) : Multiple Y 0 z := ⟨z,(one_mul _).symm⟩
theorem lower (h : Multiple Y a z) (le : b≤a) : Multiple Y b z := by
  obtain ⟨t,rfl⟩:=h
  refine ⟨powK Y (a-b)*t,?_⟩
  rw [←mul_assoc,←FieldMoments.pow_add];congr 2;omega
theorem add (h : Multiple Y a z) (g : Multiple Y a w) : Multiple Y a (z+w) := by
  obtain ⟨t,rfl⟩:=h;obtain ⟨v,rfl⟩:=g;exact ⟨t+v,(mul_add ..).symm⟩
theorem mul (h : Multiple Y a z) (g : Multiple Y b w) : Multiple Y (a+b) (z*w) := by
  obtain ⟨t,rfl⟩:=h;obtain ⟨v,rfl⟩:=g
  refine ⟨t*v,?_⟩;rw [FieldMoments.pow_add]
  letI : Std.Associative (fun a b : S=>a*b):=⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : S=>a*b):=⟨mul_comm⟩
  ac_rfl
theorem scale (v : S) (h : Multiple Y a z) : Multiple Y a (v*z) := by
  simpa only [Nat.zero_add] using (all Y v).mul h
theorem sum (n : Nat) (f : Fin n→S) (h : ∀i,Multiple Y a (f i)) : Multiple Y a (sumBelow n f) := by
  induction n with
  | zero=>exact zero _ _
  | succ n ih=>exact (h 0).add (ih _ (fun i=>h i.succ))
end Multiple

/-- The defect j means that at most j single unweighted copies of z occur. -/
def Defect (Y : S) (j : Nat) (F : Series S) := ∀ n,Multiple Y (n-j) (F.coeff n)
namespace Defect
variable {Y : S} {F G : Series S} {a b : Nat}
theorem zero (Y : S) (j : Nat) : Defect Y j 0:=fun _=>Multiple.zero _ _
theorem oneD (Y : S) : Defect Y 0 1:=by
  intro i;change Multiple Y (i-0) (if i=0 then 1 else 0)
  split
  · rename_i e;subst i;exact Multiple.all _ _
  · exact Multiple.zero _ _
theorem weaken (h : Defect Y a F) (ab : a≤b) : Defect Y b F:=fun n=>(h n).lower (by omega)
theorem add (h : Defect Y a F) (g : Defect Y a G) : Defect Y a (F+G):=fun i=>(h i).add (g i)
theorem mul (h : Defect Y a F) (g : Defect Y b G) : Defect Y (a+b) (F*G) := by
  intro n;apply Multiple.sum;intro i
  exact ((h i.val).mul (g (n-i.val))).lower (by omega)
theorem pow (h : Defect Y a F) (n : Nat) : Defect Y (a*n) (powK F n) := by
  induction n with
  | zero=>simpa only [Nat.mul_zero] using oneD Y
  | succ n ih=>simpa only [Nat.mul_succ,Nat.add_comm] using h.mul ih
theorem sum (F : Nat→Series S) (m : Nat) (h : ∀i,i<m → Defect Y a (F i)) : Defect Y a (degreeSum F m) := by
  induction m with
  | zero=>exact zero _ _
  | succ i ih=>exact (ih (fun j e=>h j (by omega))).add (h i (by omega))
end Defect

def residueGAt (Y : S) (q : Nat) : Nat→S
  | 0=>1
  | i+1=>powK Y (q^(i+1))

def residueHeadAt (Y : S) (q : Nat) (k : Nat) : S :=
  if k=0 then 1 else degreeSum (fun i=>if _h : 0<q^i ∧ q^i≤k then
    residueGAt Y q i*residueHeadAt Y q (k-q^i) else 0) (k+1)
termination_by k
decreasing_by omega

variable (Y : S)
def chartBody (q r : Nat) : Series S := degreeSum (fun i=>monomial (q^i) (residueGAt Y q i)) (r+1)
def headSeries (q : Nat) : Series S := ⟨residueHeadAt Y q⟩

private theorem body_defect (q r : Nat) : Defect Y 1 (chartBody Y q r) := by
  apply Defect.sum;intro i _ n
  change Multiple _ (n-1) (if n=q^i then residueGAt Y q i else (0:S))
  split
  · rename_i e;subst n
    cases i with
    | zero=>exact Multiple.all _ _
    | succ i=>exact (Multiple.pow _ _).lower (by omega)
  · exact Multiple.zero _ _

private theorem mono_power (c : S) (j n : Nat) :
    powK (monomial j c) n=monomial (j*n) (powK c n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [powK,ih,Analytic.mono_mul,Nat.mul_succ,Nat.add_comm j];rfl

private theorem mono_neg (k : Nat) (c : S) : monomial k (-c)= -monomial k c := by
  apply Series.ext;funext n;change (if n=k then -c else 0)= -(if n=k then c else 0)
  split <;> first | rfl | exact neg_zero.symm

private theorem body_linear {q : Nat} (F : Frobenius (Series S) q) (r : Nat) :
    chartBody Y q r-powK (chartBody Y q r) q=
      (monomial 1 (1:S)-monomial q (1-powK Y q))-
      monomial (q^(r+1)) (powK Y (q^(r+1))) := by
  let c:=powK Y q
  let space:=monomial 1 (1:S)-monomial q (1-c)
  have as : monomial q (1-c)=monomial q (1:S)-monomial q c := by
    apply Series.ext;funext n;change (if n=q then 1-c else 0)=(if n=q then 1 else 0)-(if n=q then c else 0)
    split <;> simp only [sub_eq_add_neg,neg_zero,add_zero]
  letI : Std.Associative (fun a b : Series S=>a+b):=⟨add_assoc⟩
  letI : Std.Commutative (fun a b : Series S=>a+b):=⟨add_comm⟩
  have negate (x y : Series S) : -(x+y)= -x + -y := by
    symm;apply neg_unique;calc
      _ = (-x+x)+(-y+y) := by ac_rfl
      _ = _ := by rw [left_neg,left_neg,add_zero]
  change chartBody Y q r-powK (chartBody Y q r) q=space-_
  induction r with
  | zero=>
    have base : chartBody Y q 0=monomial 1 (1:S) := zero_add _
    rw [base,mono_power,pow_one_base,Nat.one_mul,Nat.pow_one]
    dsimp only [space];rw [as];simp only [sub_eq_add_neg,negate,negneg]
    change monomial 1 (1:S)+ -monomial q 1=(monomial 1 1+(-monomial q 1+monomial q c))+ -monomial q c
    calc
      _ = (monomial 1 (1:S)+ -monomial q 1)+(monomial q c+ -monomial q c) := by rw [add_neg,add_zero]
      _ = _ := by ac_rfl
  | succ r ih=>
    let M:=monomial (q^(r+1)) (powK Y (q^(r+1)))
    have step : chartBody Y q (r+1)=chartBody Y q r+M := rfl
    have nxt : powK M q=monomial (q^(r+1+1)) (powK Y (q^(r+1+1))) := by rw [show M=_ from rfl,mono_power,pow_iters,Nat.pow_succ q (r+1)]
    rw [step,F.add,nxt,sub_eq_add_neg,negate]
    change (chartBody Y q r+M)+(-powK (chartBody Y q r) q + -_)=_
    calc
      _ = ((chartBody Y q r-powK (chartBody Y q r) q)+M)+ -monomial (q^(r+1+1)) (powK Y (q^(r+1+1))) := by rw [sub_eq_add_neg];ac_rfl
      _ = _ := by rw [ih,sub_plus,sub_eq_add_neg]


private theorem body_mul_coeff {q : Nat} (hq : 1<q) (r n : Nat) (nr : n≤r) :
    ((chartBody Y q r)*headSeries Y q).coeff n=
      degreeSum (fun i=>if _h : 0<q^i ∧ q^i≤n then residueGAt Y q i*residueHeadAt Y q (n-q^i) else 0) (n+1) := by
  let term : Nat→S:=fun i=>if _h : 0<q^i ∧ q^i≤n then residueGAt Y q i*residueHeadAt Y q (n-q^i) else 0
  have ev (s : Nat) :
      (degreeSum (fun i=>monomial (q^i) (residueGAt Y q i)) s*headSeries Y q).coeff n=degreeSum term s := by
    induction s with
    | zero=>change ((0:Series S)*_).coeff n=0;rw [zero_mul];rfl
    | succ i ih=>
      rw [degreeSum,add_mul];change _+(monomial (q^i) (residueGAt Y q i)*headSeries Y q).coeff n=degreeSum term i+term i
      rw [ih,monomial_mul_coeff];dsimp only [term];have p:=Nat.pow_pos (n:=i) (by omega : 0<q)
      by_cases le : q^i≤n
      · rw [if_pos le,dif_pos ⟨p,le⟩];rfl
      · rw [if_neg le,dif_neg (fun h=>le h.2)]
  rw [chartBody,ev]
  change degreeSum term (r+1)=degreeSum term (n+1)
  induction r with
  | zero=>have z : n=0 := by omega
          rw [z]
  | succ r ih=>
    by_cases l : n≤r
    · rw [degreeSum,ih l,show term (r+1)=0 from dif_neg
        (fun h=>Nat.not_le.mpr (Nat.lt_trans (by omega) (Nat.lt_pow_self (n:=r+1) hq)) h.2),add_zero]
    · rw [show r+1=n by omega]

private theorem body_reciprocal {q : Nat} (hq : 1<q) (r : Nat) :
    Analytic.Weak.agrees r (((1:Series S)-chartBody Y q r)*headSeries Y q) 1 := by
  intro n nr
  rw [sub_mul,one_mul]
  change residueHeadAt Y q n-(chartBody Y q r*headSeries Y q).coeff n=_
  rw [body_mul_coeff Y hq r n nr]
  by_cases z : n=0
  · subst n;rw [residueHeadAt,if_pos rfl];simp only [degreeSum,Nat.pow_zero,show ¬(0<1 ∧ 1≤0) by omega,dif_neg,add_zero]
    rw [dif_neg (fun h : False=>h),add_zero]
    change (1:S)-0=1;rw [sub_eq_add_neg,neg_zero,add_zero]
  · rw [residueHeadAt,if_neg z,sub_eq_add_neg,add_neg]
    change (0:S)=(if n=0 then 1 else 0);rw [if_neg z]

private theorem geometric_sum (z : Series S) (m : Nat) :
    z*CarlitzResidues.geometric z m=degreeSum (fun i=>powK z (i+1)) m := by
  induction m with
  | zero=>exact mul_zero _
  | succ m ih=>change z*(CarlitzResidues.geometric z m+powK z m)=degreeSum _ m+_;rw [mul_add,ih];rfl

theorem residue_step {q : Nat} (hq : 1<q) (F : Frobenius (Series S) q) (b : Nat) (le : q≤b) :
    Multiple Y (b-(q-1)) (residueHeadAt Y q (b-1)-(1-powK Y q)*residueHeadAt Y q (b-q)) := by
  let E:=chartBody Y q b
  let H:=headSeries Y q
  let geom:=CarlitzResidues.geometric E (q-1)
  let tail:=monomial (q^(b+1)) (powK Y (q^(b+1)))
  let front:=monomial 1 (1:S)-monomial q (1-powK Y q)
  have high : b<q^(b+1):=Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hq)
  have eq : E-powK E q=(E*geom)*(1-E) := by
    have p : powK E q=E*powK E (q-1) := by change powK E q=powK E (q-1+1);congr 1;omega
    rw [p,show E-E*powK E (q-1)=E*(1-powK E (q-1)) by rw [mul_sub,mul_one],←geometric_identity]
    letI : Std.Associative (fun a b : Series S=>a*b):=⟨mul_assoc⟩
    letI : Std.Commutative (fun a b : Series S=>a*b):=⟨mul_comm⟩
    dsimp only [geom];ac_rfl
  have origin:=body_reciprocal Y hq b
  have paired:= (Analytic.Weak.agrees_ring b).mul (a:=E*geom) (b:=E*geom) (fun _ _=>rfl) origin
  change Analytic.Weak.agrees b ((E*geom)*((1-E)*H)) ((E*geom)*1) at paired
  rw [mul_one,←mul_assoc,←eq] at paired
  have left:=paired b (Nat.le_refl _)
  have high0 : (tail*H).coeff b=0 := by dsimp only [tail];rw [monomial_mul_coeff,if_neg (by omega)]
  have lin : E-powK E q=front-tail:=body_linear Y F b
  rw [lin,sub_mul] at left
  change (front*H).coeff b-(tail*H).coeff b=(E*geom).coeff b at left
  rw [high0,sub_eq_add_neg,neg_zero,add_zero] at left
  have frontEq : (front*H).coeff b=residueHeadAt Y q (b-1)-(1-powK Y q)*residueHeadAt Y q (b-q) := by
    dsimp only [front];rw [sub_mul]
    change (monomial 1 (1:S)*H).coeff b-(monomial q (1-powK Y q)*H).coeff b=_
    rw [monomial_mul_coeff,if_pos (by omega),one_mul,monomial_mul_coeff,if_pos le];rfl
  have bound : Defect Y (q-1) (E*geom) := by
    dsimp only [geom];rw [geometric_sum];apply Defect.sum;intro i hi
    have term:=(body_defect Y q b).pow (i+1)
    exact term.weaken (by omega)
  change Multiple Y (b-(q-1)) (residueHeadAt Y q (b-1)-(1-powK Y q)*residueHeadAt Y q (b-q))
  rw [←frontEq,left];exact bound b


theorem residue_shift_at {q : Nat} (hq : 1<q) (FF : Frobenius (Series S) q)
    (k n : Nat) : Multiple Y (k+1)
      (residueHeadAt Y q (k+(q-1)*n)-powK (1-powK Y q) n*residueHeadAt Y q k) := by
  let D:=1-powK Y q
  induction n with
  | zero=>
    simp only [Nat.mul_zero,Nat.add_zero,powK,one_mul,sub_eq_add_neg,add_neg];exact Multiple.zero _ _
  | succ n ih=>
    let d:=k+(q-1)*n
    let j:=d+(q-1)
    have le : q≤j+1 := by dsimp[j];omega
    have step:=residue_step Y hq FF (j+1) le
    change Multiple Y (j+1-(q-1)) (residueHeadAt Y q (j+1-1)-D*residueHeadAt Y q (j+1-q)) at step
    rw [show j+1-1=j by omega,show j+1-q=d by dsimp[j];omega,show j+1-(q-1)=d+1 by dsimp[j];omega] at step
    have sc:=Multiple.scale D ih
    change Multiple Y (k+1) (D*(residueHeadAt Y q d-powK D n*residueHeadAt Y q k)) at sc
    rw [mul_sub,←mul_assoc] at sc
    have out:=(step.lower (show k+1≤d+1 by dsimp[d];omega)).add sc
    rw [sub_chain] at out
    rw [Nat.mul_succ,←Nat.add_assoc];exact out


theorem map_residueHeadAt {T : Type v} [CutoffRing T] (C : ScalarMap S T) (q k : Nat) :
    C.cast (residueHeadAt Y q k)=residueHeadAt (C.cast Y) q k := by
  have sums (f : Nat→S) (m : Nat) : C.cast (degreeSum f m)=degreeSum (fun i=>C.cast (f i)) m := by
    induction m with
    | zero=>exact C.zero
    | succ m ih=>rw [degreeSum,C.add,ih];rfl
  induction k using Nat.strongRecOn with
  | ind k ih=>
    rw [residueHeadAt,residueHeadAt]
    split
    · exact C.one
    · rw [sums];apply same_sum;intro i _
      split
      · rename_i h
        rw [C.mul,ih _ (by omega)];congr 1
        cases i with
        | zero=>exact C.one
        | succ i=>exact C.pow Y _
      · exact C.zero

variable {R : Type v} [CutoffRing R]
theorem residueHead_as_polynomial (q k : Nat) :
    residueHeadAt (nodeFactor 1 (1:R)) q k=residueHead q k := by
  induction k using Nat.strongRecOn with
  | ind k ih=>
    rw [residueHeadAt,residueHead];split
    · rfl
    · apply same_sum;intro i _;split
      · rename_i h;rw [ih _ (by omega)]
        cases i <;> rfl
      · rfl

def residueHeadPoly (q k : Nat) : Polynomial.Poly R := residueHeadAt (lin 1) q k
theorem residueHeadPoly_val (q k : Nat) :
    (residueHeadPoly (R:=R) q k).val=residueHead q k := by
  change Polynomial.incl.cast (residueHeadAt (lin 1) q k)=_
  rw [map_residueHeadAt,lin,map_sub];exact residueHead_as_polynomial (R:=R) q k

private theorem poly_frob {q : Nat} (hq : 1<q) (F : Frobenius (Series (Series R)) q) :
    Frobenius (Series (Polynomial.Poly R)) q := by
  let C:=Carlitz.BaseChange.seriesMap (Polynomial.incl (R:=R))
  have inj {a b : Series (Polynomial.Poly R)} (eq : C.cast a=C.cast b) : a=b := by
    apply Series.ext;funext i;apply Subtype.ext
    exact congrArg (fun t : Series (Series R)=>t.coeff i) eq
  exact ⟨hq,fun a b=>inj (by rw [C.pow,C.add,F.add,C.add,C.pow,C.pow])⟩

/-- Genuinely polynomial divisibility at one; the cofactor is a bounded
polynomial in the indeterminate, rather than a series at the origin. -/
theorem field_residue_shift {K : Type w} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
    (A₀ : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A₀.elems.length=p^f)
    (hq : 1<A₀.elems.length) (k n : Nat) :
    let q:=A₀.elems.length; letI : CutoffRing (Coefficient one hd) := ambientRing one hd
    HasRoot (residueHeadPoly q (k+(q-1)*n)-powK Polynomial.Z (q*n)*residueHeadPoly q k :
      Polynomial.Poly (Coefficient one hd)) 1 (k+1) := by
  letI : CutoffRing (Coefficient one hd) :=ambientRing one hd
  let q:=A₀.elems.length
  let Y:=lin (1:Coefficient one hd)
  let Z:=(Polynomial.Z (R:=Coefficient one hd))
  let ch:=scalar_characteristic one hd (characteristic_of_prime_power A₀ one hd hp size)
  let dom : DomainLaw (Coefficient one hd):=ambient_domain one hd
  have FS:=FieldFrobenius.series_characteristic (FieldFrobenius.series_characteristic ch)
  have DS:=FieldFrobenius.series_domain (FieldFrobenius.series_domain dom)
  have big:=poly_frob (R:=Coefficient one hd) hq ⟨hq,fun a b=>size ▸ FieldFrobenius.pow_add_prime_power hp.1 FS DS f a b⟩
  have sm : Frobenius (Polynomial.Poly (Coefficient one hd)) q := by
    refine ⟨hq,fun a b=>Subtype.ext ?_⟩
    change Polynomial.incl.cast (powK (a+b) q)=Polynomial.incl.cast (powK a q+powK b q)
    rw [Polynomial.incl.pow,Polynomial.incl.add,(ambient_frobenius one hd A₀ hp size hq).2.add,
      Polynomial.incl.add,Polynomial.incl.pow,Polynomial.incl.pow]
  have relation:=residue_shift_at Y hq big k n
  have yq : powK Y q=1-powK Z q := by change powK (1-Z) q=_;rw [pow_sub sm,pow_one_base]
  have xq : (1:Polynomial.Poly (Coefficient one hd))-powK Y q=powK Z q := by
    rw [yq];have eq : -(1-powK Z q)=powK Z q-1:=by symm;apply neg_unique;rw [sub_chain,sub_eq_add_neg,add_neg]
    rw [sub_eq_add_neg,eq,add_comm,sub_plus]
  rw [xq,pow_iters] at relation;exact relation

end MZV.ThakurGauss
