import ThakurGaussMonomials
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient PacketCoefficients Packets ValueAlgebra
variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

theorem chart_word {q : Nat} (hq : 1<q) (d : Nat) (w : List Nat) :
    ChartBound one hd (wordValue (chartCoefficient one hd hq d) w) (-(total (chartCost q d) w:Nat)) := by
  induction w with
  | nil => exact chart_monomial one hd (fracOrder_one one hd) 0
  | cons i w ih =>
    have prod := chart_mul one hd (chart_g_bound one hd hq d i) ih
    apply chart_mono one hd prod
    change -((chartCost q d i+total (chartCost q d) w:Nat):Int)≤_
    omega

private theorem cost_sum {q : Nat} (hq : 1<q) (d : Nat) (w : List Nat) :
    total (chartCost q d) w+total (slope q d) w=gamma q d*total (fun i=>q^i) w := by
  induction w with
  | nil => simp [total]
  | cons i w ih =>
    simp only [total,Nat.mul_add];have v := normalized_g_cost hq d i
    rw [Nat.mul_comm (q^i) (gamma q d)] at v;omega

/-- Sharp Gauss lower bound on all coefficients of P_(k+1)(θ^(q^d)X).
The companion evaluation_order attains precisely the same integer at X=1. -/
theorem all_charts (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (d k : Nat) :
    ChartBound one hd (chart one hd hq d k)
      ((degreeOrder A one hd (k+1) d:Int)-(ellDegree A.elems.length d*(k+1):Nat)) := by
  let q := A.elems.length
  let H := d+k
  let key := total (tag q (k+2) H d)
  let ws := wordTable q (H+1) k k
  let M := room key ws
  let r := representative key ws
  let c := chartCoefficient one hd hq d
  let V : ScalarMap K (Series (Coefficient one hd)) := comp constants (base one hd)
  have data (w : List Nat) (hw : w∈ws) : total (fun i=>q^i) w=k ∧ w.length<k+2 ∧ ∀j∈w,j≤H := by
    obtain ⟨m,l,b⟩ := mem_table hq hw
    exact ⟨m,by omega,fun j jm=>by have := b j jm;omega⟩
  have same (x : List Nat) (hx : x∈ws) (y : List Nat) (hy : y∈ws) (e : key x=key y) : x.Perm y :=
    tag_separates hq (by omega) (data x hx).2.1 (data y hy).2.1 (data x hx).2.2 (data y hy).2.2 e
  have collect := collect_words V key ws M c (fun _ mem=>has_room key mem) same
  have repr : chart one hd hq d k=trace ws (wordValue c) := interpolator_words hq _ _ _ _ _ (by omega) (by dsimp [H];omega)
  rw [repr,collect]
  apply chart_sum;intro i _
  by_cases nz : mass K key ws i≠0
  · have hm := (rep_hit key ws i (mass_has nz)).1
    have b := packet_monomial_bound A hp size hq one hd d k i nz
    change degreeOrder A one hd (k+1) d≤d*(k+1)+total (slope q d) (r i)+gamma q d at b
    have sum := cost_sum hq d (r i)
    change total (chartCost q d) (r i)+total (slope q d) (r i)=gamma q d*total (fun i=>q^i) (r i) at sum
    rw [(data _ hm).1] at sum
    have frac : FractionOrder hd ((base one hd).cast (mass K key ws i)) 0 :=
      ⟨constants.cast (mass K key ws i),1,seriesOne one,0,0,(mono_initial nz 0).ord,one_order one,rfl,rfl⟩
    have v := chart_mul one hd (chart_monomial one hd frac 0) (chart_word one hd hq d (r i))
    apply chart_mono one hd v
    have eq : ellDegree q d*(k+1)=d*(k+1)+gamma q d*k+gamma q d := by
      rw [←gamma_ellDegree hq d,Nat.add_mul,Nat.mul_succ (gamma q d)];omega
    change (degreeOrder A one hd (k+1) d:Int)-(ellDegree q d*(k+1):Nat)≤0+(-((total (chartCost q d) (r i):Nat):Int))
    rw [eq];omega
  · rw [Classical.not_not.mp nz,V.zero,zero_mul];exact fun _=>Or.inl rfl

/-- Gauss's inequality and its concrete attaining specialization, over
every prime-power field and at every Frobenius rank. -/
theorem all_charts_attained (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (d k : Nat) :
    let ord : Int := (degreeOrder A one hd (k+1) d:Int)-(ellDegree A.elems.length d*(k+1):Nat)
    ChartBound one hd (chart one hd hq d k) ord ∧
    FractionOrder hd (interpolator (R:=Coefficient one hd) (nodes one hd hq) (iterate A.elems.length (theta one hd) d) k) ord :=
  ⟨all_charts one hd A hp size hq d k,evaluation_order one hd A hp size hq d k⟩

end MZV.ThakurGauss
