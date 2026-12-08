import ThakurBinaryAffineTransfer
import ThakurBinaryEvenStrict

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzResidues CutoffRing Joint WordCuts FieldMoments FiniteFieldAverage
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
local notation "S" => Series K
local notation "xx" => CarlitzSubspace.X (K:=K)
local instance : CutoffRing (CarlitzInterpolationAmbient.Coefficient one hd) := ValueAlgebra.ambientRing one hd
include one hd size
private theorem power_sum_even {v : Nat} (ev : 2∣v) (n : Nat) : supported 2 0 (powerSum A n v) := by
  obtain ⟨b,rfl⟩:=ev
  have eq:=CarlitzSubspace.powerSum_scale_prime_power A one hd prime_two (f:=1) (by simpa using size) n b 1
  simp only [Nat.pow_one,Nat.mul_comm b 2,powK,mul_one] at eq
  rw [eq];exact square_supported_even A one hd size _

theorem even_double_factor {a c : Nat} (ea : 2∣a) (ec : 2∣c) (n : Nat) :
    supported 2 0 (powerSum A n a*cutoff (powerSum A) n [c]) := by
  obtain ⟨b,rfl⟩:=ec
  have eq:=cutoff_frobenius A one hd prime_two (f:=1) (by simpa using size) [b] n 1
  simp only [Nat.pow_one,List.map_cons,List.map_nil,powK,mul_one] at eq
  rw [eq]
  exact support_mul (power_sum_even A one hd size ea n) (square_supported_even A one hd size _)

omit one hd size in
theorem even_degree_sum (f : Nat→S) (h : ∀n,supported 2 0 (f n)) (N : Nat) : supported 2 0 (degreeSum f N) := by
  induction N with
  | zero=>exact fun _ _=>rfl
  | succ N ih=>exact support_add ih (h N)

omit one hd size in
theorem part_agrees {i : Nat} {F G : S} (h : Analytic.Weak.agrees i F G) (r : Nat) :
    Analytic.Weak.agrees i (part 2 r F) (part 2 r G) := by
  intro n le;change (if _ then F.coeff n else 0)=(if _ then G.coeff n else 0);rw [h n le]

private theorem char_two_series (s : S) : s+s=0 := by
  apply ValueAlgebra.embed_injective one hd
  change (CarlitzInterpolationAmbient.incl one hd).cast (s+s)=(CarlitzInterpolationAmbient.incl one hd).cast 0
  rw [ScalarMap.add,ScalarMap.zero]
  exact BinaryPlace.char_two one hd A size _

/-- For a primitive diagonal and an even terminal double, a period
relation descends to the singleton of the same prefix weight. -/
theorem AffineWeak.mixed_singleton {P : Word} {v a c : Nat} (sum : P.sum=v) (dy : ∃j,v=2^j)
    (ev : 2∣v) (ea : 2∣a) (ec : 2∣c) (pos : Positive [a,c])
    (aff : AffineWeak one hd A size P 1 v) (per : Thakur.Weak.MixedPeriod A P a [c]) :
    Thakur.Weak.MixedPeriod A [v] a [c] := by
  obtain ⟨j,hj⟩:=dy
  have pv : 0<v:=hj ▸ Nat.pow_pos (by decide)
  let T:=fun n=>powerSum A n a*cutoff (powerSum A) n [c]
  let F:=fun P : Word=>fun N=>degreeSum (fun n=>Thakur.Weak.inclusive A n P*T n) N
  let Y:=fun N=>degreeSum (fun n=>powerSum A n v*T n) N
  let B:S:=1+xx v
  let H:=xx (v-1)
  let D:=xx (2*v-1)
  have ep (n : Nat) : supported 2 0 (Thakur.Weak.inclusive A n [v]):=by
    obtain ⟨k,ek⟩:=ev
    have eq:=inclusive_frobenius A one hd prime_two (f:=1) (by simpa using size) [k] n 1
    simp only [Nat.pow_one,List.map_cons,List.map_nil,powK,mul_one] at eq
    rw [ek,eq];exact square_supported_even A one hd size _
  have id (N : Nat) : B*F P N=(1+D)*F [v] N+(xx v+D)*Y N:=by
    dsimp only [F,Y]
    rw [←ThakurGauss.ds_times,←ThakurGauss.ds_times,←ThakurGauss.ds_times,←ThakurGauss.ds_add]
    congr 1;funext n
    rw [←mul_assoc,show B*Thakur.Weak.inclusive A n P=_ from aff.cleared_cutoff one hd A size ⟨j,hj⟩ n,add_mul]
    simp only [mul_assoc];rfl
  have ident (N : Nat) : H*part 2 0 (B*F P N)+part 2 1 (B*F P N)=H*(B*F [v] N):=
    parity_project_affine ev pv (even_degree_sum _ (fun n=>support_mul (ep n) (even_double_factor A one hd size ea ec n)) N)
      (even_degree_sum _ (fun n=>support_mul (power_sum_even A one hd size ev n) (even_double_factor A one hd size ea ec n)) N)
      (char_two_series A one hd size) (id N)
  obtain ⟨Z,zlim,zper⟩:=per
  have vpos : Positive [v]:=by simpa [Positive] using pv
  let E:=Analytic.Weak.sign [v].length*Thakur.Weak.mixedValue A [v] [a,c]
  have elim : Analytic.Weak.Limit (F [v]) E:=Thakur.Weak.mixed_limit A [v] [c] vpos pos
  have infid : H*part 2 0 (B*Z)+part 2 1 (B*Z)=H*(B*E):=by
    apply Series.ext;funext i
    obtain ⟨L,l⟩:=zlim i;obtain ⟨M,m⟩:=elim i
    let N:=max L M
    have ar:=Analytic.Weak.agrees_ring (K:=K) i
    have same (G : S) : Analytic.Weak.agrees i G G:=fun _ _=>rfl
    have q:=ar.mul (same B) (l N (Nat.le_max_left ..))
    have lhs:=ar.add (ar.mul (same H) (part_agrees q 0)) (part_agrees q 1)
    have rhs:=ar.mul (same H) (ar.mul (same B) (m N (Nat.le_max_right ..)))
    exact ((lhs i (Nat.le_refl _)).symm.trans (congrArg (fun S₀:S=>S₀.coeff i) (ident N))).trans (rhs i (Nat.le_refl _))
  let w:=v+a+c
  let G:=seriesPow (li (K:=K) 2 [1]) w
  have ew : 2∣w := Nat.dvd_add (Nat.dvd_add ev ea) ec
  have eg : supported 2 0 G:=by
    obtain ⟨k,ek⟩:=ew
    change supported 2 0 (seriesPow _ w)
    rw [ek,show 2*k=k+k by omega,Analytic.pow_sum];exact square_supported_even A one hd size _
  have gc : G.coeff 0=1:=by
    have h1 : (li (K:=K) 2 [1]).coeff 0=1:=by
      change (0+degreeFactor (K:=K) 2 0 1*1).coeff 0=1
      rw [zero_add,mul_one,degreeFactor,invEll,Analytic.pow_one];rfl
    dsimp only [G];induction w with
    | zero=>rfl
    | succ n ih=>rw [seriesPow,mul_constant,h1,ih,mul_one]
  have line : Geometric.RationalMultiple Z G:=by
    rcases zper with z|⟨_,z⟩
    · subst Z;exact ⟨1,0,0,0,fun i h=>if_neg (by omega : i≠0),fun _ _=>rfl,rfl,by rw [mul_zero,zero_mul]⟩
    · simpa only [sum,size,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.reduceSub,Nat.div_one] using z
  refine ⟨E,elim,Or.inr ⟨by simp [size],?_⟩⟩
  simpa only [size,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.reduceSub,Nat.div_one] using
    projected_affine_multiple A one hd size pv eg (gc ▸ one) infid line

omit one hd size in
theorem singleton_prefix_periods {v : Nat} (pv : 0<v) (e : Thakur.Weak.Eulerian A [v]) :
    Thakur.Weak.PrefixPeriods A [v] := by
  intro U V eq ne
  cases U with
  | nil=>contradiction
  | cons t U=>
    have h:=List.cons.inj eq
    have nil : U=[]:=(List.append_eq_nil_iff.mp h.2.symm).1
    subst U
    rw [←h.1]
    refine ⟨zeta A [v],?_,Or.inr e⟩
    intro j;refine ⟨j,fun N ge i le=>?_⟩
    dsimp only;rw [weak_singleton_cutoff];exact zeta_coefficient_stable A [] pv (by omega)

/-- Even terminal entries exclude every unscaled diagonal from a minimum
obstruction, including the boundary where its weight saturates the budget. -/
theorem Minimal.not_even_diagonal (d : Nat) {a c : Nat} (ea : 2∣a) (ec : 2∣c) :
    ¬Minimal A (1::geometric 2 1 d) a c := by
  intro m
  let v:=2^(d+1)
  let P:=1::geometric 2 1 d
  have wt : P.sum=v:=by simpa only [Nat.mul_one] using binary_weight 1 d
  have pv : 0<v:=Nat.pow_pos (by decide)
  have ev : 2∣v:=by dsimp only [v];rw [Nat.pow_succ'];exact Nat.dvd_mul_right .. 
  have aff : AffineWeak one hd A size P 1 v:=by
    simpa only [Nat.pow_zero,Nat.mul_one] using diagonal_affine one hd A size 0 d
  have data:=m.obstruction.data
  have pos : Positive [a,c]:=by
    intro k hk;rcases (show k=a ∨ k=c by simpa using hk) with rfl|rfl
    · exact data.head
    · exact data.terminal
  have e:=EvenSingleton.singleton_eulerian one hd A prime_two (f:=1) (by simpa using size)
    (by omega) pv (by simp [size])
  have ob : Obstruction A [v] a c:=⟨⟨by simpa [Positive] using pv,data.head,data.terminal,
    singleton_prefix_periods A pv e,data.tail,aff.mixed_singleton A one hd size wt ⟨_,rfl⟩ ev ea ec pos data.mixed⟩,
    m.obstruction.fails,by simpa using pv⟩
  have small:=(m.least [v] a c ob).2 (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using congrArg (fun n=>n+a+c) wt)
  have gn : geometric 2 1 d≠[]:=by cases d <;> simp [Carlitz.geometric]
  have gl : 0<(geometric 2 1 d).length:=List.length_pos_iff.mpr gn
  simp only [List.length_cons,List.length_nil] at small;omega

/-- Below saturation, the sole possible even-excess prefix left by the
four-family classification is the isolated double (3,5). -/
theorem Minimal.even_strict_three_five {P : Word} {a c n b e : Nat} (m : Minimal A P a c)
    (fam : ReducedPrefix P) (bn : b<n) (ah : a+2^b=2^n) (ct : c=2^n+e)
    (ep : 0<e) (ev : 2∣e) (strict : P.sum+e<2^b) : P=[3,5] := by
  have pb : 0<b:=by have :=m.obstruction.prefix_weight;cases b <;> simp_all <;> omega
  have evenpow {k : Nat} (pk : 0<k) : 2∣2^k:=by
    cases k with
    | zero=>omega
    | succ k=>rw [Nat.pow_succ'];exact Nat.dvd_mul_right ..
  have eb:=evenpow pb;have en:=evenpow (show 0<n by omega)
  rcases m.even_strict_prefix A one hd size fam bn ah ct ep ev strict with ⟨d,rfl⟩|eq
  · exact False.elim (Minimal.not_even_diagonal A one hd size d (by omega) (by omega) m)
  · exact eq

/-- At any positive even excess, saturation included, the isolated
double [3,5] is the only possible reduced minimum prefix. -/
theorem Minimal.even_three_five {P : Word} {a c n b e : Nat} (m : Minimal A P a c)
    (fam : ReducedPrefix P) (bn : b<n) (ah : a+2^b=2^n) (ct : c=2^n+e)
    (ep : 0<e) (ev : 2∣e) (cap : P.sum+e≤2^b) : P=[3,5] := by
  by_cases strict : P.sum+e<2^b
  · exact m.even_strict_three_five A one hd size fam bn ah ct ep ev strict
  have sat : P.sum+e=2^b:=by omega
  have pb : 0<b:=by have :=m.obstruction.prefix_weight;cases b <;> simp_all <;> omega
  have evenpow {k : Nat} (pk : 0<k) : 2∣2^k:=by
    cases k with
    | zero=>omega
    | succ k=>rw [Nat.pow_succ'];exact Nat.dvd_mul_right ..
  have eb:=evenpow pb;have en:=evenpow (show 0<n by omega)
  have ea : 2∣a:=by omega
  have ec : 2∣c:=by omega
  have et : 2∣P.sum:=by omega
  by_cases long : 1<P.length
  · rcases m.even_prefix_cases A one hd size fam long bn ah ct ep ev cap with ⟨d,rfl⟩|⟨k,pk,rfl⟩|eq
    · exact False.elim (Minimal.not_even_diagonal A one hd size d ea ec m)
    · have pos : 0<2^k:=Nat.pow_pos (by decide)
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at et;omega
    · exact eq
  · cases P with
    | nil=>exact False.elim (Nat.not_lt_zero 0 m.obstruction.prefix_weight)
    | cons s U=>cases U with
      | nil=>
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at et
        obtain ⟨k,ek⟩:=et
        exact False.elim (m.primitive A one hd size ⟨[k],a/2,c/2,by simp [ek],by omega,by omega⟩)
      | cons=>simp at long

end MZV.ThakurVisibility.BinaryShape
