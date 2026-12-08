import ThakurCriticalTransport
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts CarlitzCutoffInterpolation
open MZV.Carlitz.Analytic (Bounded)
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd

def RootsThrough (q : Nat) (t : K) (c depth : Nat) (P : Poly K) : Prop :=
  ∀j,j<depth → ∃m,c+1≤q^j*m ∧ HasRoot P (iterate q t j) m

private theorem ambient_one : (1:R)≠0 := fracOrder_nonzero one hd (fracOrder_one one hd)

theorem node_equal {q : Nat} (hq : 1<q) (P G : Poly R)
    (eq : ∀n,(Polynomial.evaluate (iterate q θ n)).cast P=(Polynomial.evaluate (iterate q θ n)).cast G) : P=G := by
  have z:=node_vanishing one hd hq (P-G) (fun n=>by rw [map_sub,eq,sub_eq_add_neg,add_neg])
  rw [←sub_plus P G,z,zero_add]

theorem represented_singleton (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {c : Nat} (pos : 0<c) (div : A.elems.length-1∣c)
    (G : Poly R) (rep : Represents one hd hq c (fun n=>cutoff (powerSum A) n [c]) G) :
    G=cutoffCoeff (mapNodes Polynomial.consts (nodes one hd hq)) Polynomial.Z c := by
  let q:=A.elems.length
  let N:=nodes one hd hq
  apply node_equal one hd hq;intro n
  have cn : mapNodes (Polynomial.evaluate (iterate q θ n)) (mapNodes Polynomial.consts N)=N := by
    cases N with
    | mk t iv u=>simp only [mapNodes,Polynomial.eval_const]
  rw [map_cutoffCoeff,Polynomial.eval_Z,cn]
  obtain ⟨k,ek⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  rw [rep.2.2 n,ek,actual_cutoff one hd A hp size hq n k (by rwa [ek] at div)]

theorem strict_singleton_root (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {c : Nat} (pos : 0<c) (div : A.elems.length-1∣c)
    (G : Poly R) (rep : Represents one hd hq c (fun n=>cutoff (powerSum A) n [c]) G) :
    HasRoot G θ (c+1) := by
  let q:=A.elems.length
  let N:=nodes one hd hq
  let P:=cutoffCoeff (mapNodes Polynomial.consts N) Polynomial.Z c
  have eq : G=P := represented_singleton one hd A hp size hq pos div G rep
  have f0:=(ambient_frobenius one hd A hp size hq).2
  have FP : Frobenius (Poly R) q := ⟨hq,fun a b=>by
    apply Subtype.ext
    change (@Polynomial.incl R _).cast (powK (a+b) q)=(@Polynomial.incl R _).cast (powK a q+powK b q)
    rw [Polynomial.incl.pow,Polynomial.incl.add,Polynomial.incl.add,Polynomial.incl.pow,Polynomial.incl.pow];exact f0.2 _ _⟩
  obtain ⟨T,hT⟩:=cutoff_multiple FP (mapNodes Polynomial.consts N) Polynomial.Z c pos
  exact ⟨T,eq.trans hT⟩

/-- If the forcing has transported roots along the first d nodes, the
same ordinary gauge and its strict numerator have the transported root
on the next node. -/
theorem gauge_roots {q w c d : Nat} (hp : Frobenius (Series R) q) (weight : c+1≤w)
    (g F : Poly R) (eq : spread q g.val=powK (nodeFactor 1 θ) w*g.val+F.val)
    (tail : RootsThrough q θ c d F) :
    RootsThrough q θ c (d+1) (strictPolynomial one hd w g) := by
  let G:=strictPolynomial one hd w g
  have id : spreadPoly q g=G+F := by apply Subtype.ext;change spread q g.val=G.val+F.val;rw [strict_series];exact eq
  intro j jn
  induction j with
  | zero=>refine ⟨w,by simpa using weight, g,rfl⟩
  | succ j ih=>
    obtain ⟨a,aa,ha⟩:=ih (by omega)
    obtain ⟨b,bb,hb⟩:=tail j (by omega)
    let m:=min a b
    have both : HasRoot (spreadPoly q g) (iterate q θ j) m := by
      rw [id];exact root_add (root_lower ha (Nat.min_le_left ..)) (root_lower hb (Nat.min_le_right ..))
    obtain ⟨r,rm,gr⟩:=transport_root hp (ambient_one one hd) (ambient_domain one hd) g both
    have cm : c+1≤q^j*m := by
      by_cases ab : a≤b
      · simpa only [m,Nat.min_eq_left ab] using aa
      · simpa only [m,Nat.min_eq_right (by omega : b≤a)] using bb
    have bound:=Nat.le_trans cm (Nat.mul_le_mul_left (q^j) rm)
    rw [←Nat.mul_assoc,←Nat.pow_succ] at bound
    exact ⟨r,bound,root_product gr (powK (lin θ) w)⟩

private theorem strict_sum (A : Alphabet K) (a : Nat) (w : Word) (n : Nat) :
    degreeSum (fun i=>powerSum A i a*cutoff (powerSum A) i w) n=cutoff (powerSum A) n (a::w) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [degreeSum,ih,cutoff_succ_cons]

/-- Transport of the terminal root for every actual Eulerian strict
cutoff and for every polynomial representing that cutoff. -/
theorem strict_terminal_roots (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) (I : Word) (c : Nat) (pos : Positive (I++[c]))
    (all : ∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T)
    (P : Poly R) (rep : Represents one hd hq (I++[c]).sum (fun n=>cutoff (powerSum A) n (I++[c])) P) :
    RootsThrough A.elems.length θ c (I.length+1) P := by
  induction I generalizing P with
  | nil=>
    have pc:=pos c (by simp)
    have eu:=all [] [c] rfl (by simp)
    intro n nb;have e : n=0:=by change n<0+1 at nb;omega
    subst n;exact ⟨c+1,by simp,strict_singleton_root one hd A hp size hq pc (by simpa using eu.1) P (by simpa using rep)⟩
  | cons a I ih=>
    let E:=I++[c]
    have pp : Positive E:=fun i hi=>pos i (List.mem_cons_of_mem _ hi)
    have sub (u T : Word) (split : E=u++T) (ne : T≠[]) : Thakur.Weak.Eulerian A T :=
      all (a::u) T (by change a::E=a::(u++T);rw [split]) ne
    obtain ⟨G,rg⟩:=strict_cutoffs one hd A hp size hq E pp sub
    have roots:=ih pp sub G rg
    have pa:=pos a (List.mem_cons_self ..)
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    let S:=fun n=>cutoff (powerSum A) n E
    let Xn:=fun n=>powerSum A n (k+1)*S n
    let w:=k+1+E.sum
    let F:=headPoly one hd hq k*G
    let z:=zeta A ((k+1)::E)
    have lim : Carlitz.Analytic.Weak.Limit (degreeSum Xn) z := by
      intro j;refine ⟨j+1,fun n hn i hi=>?_⟩
      dsimp only [Xn,S];rw [strict_sum];exact zeta_coefficient_stable A E pa (by omega)
    have eu:=all [] ((k+1)::E) rfl (by simp)
    have gauge:=head_gauge one hd A hp size hq k E.sum S G rg.1 rg.2.1 rg.2.2 z lim (Or.inr eu)
    obtain ⟨u,bu,ru,eq⟩:=gauge.1
    let U : Poly R:=⟨u,w/(A.elems.length-1),bu⟩
    have cp:=(finite_gauge_nodes one hd hq (show 0<w by dsimp [w];omega) F Xn u bu ru eq gauge.2).1
    have same : P=strictPolynomial one hd w U := by
      apply represents_unique one hd hq rep
      simpa only [Xn,S,strict_sum] using cp
    have bnd : c≤E.sum := by
      have bound (T : Word) : c≤(T++[c]).sum := by
        induction T with
        | nil=>simp
        | cons a T ih=>change c≤a+(T++[c]).sum;omega
      exact bound I
    have rt : RootsThrough A.elems.length θ c (I.length+1) F := fun j jb=>by
      obtain ⟨m,mm,div⟩:=roots j jb;exact ⟨m,mm,root_product div _⟩
    rw [same]
    exact gauge_roots one hd (ambient_frobenius one hd A hp size hq).2 (by dsimp [w];omega) U F eq rt

end MZV.ThakurGauss
