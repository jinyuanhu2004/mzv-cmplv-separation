import ThakurBinaryOrigin
import ThakurCriticalEndpoint

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open OrdinaryGauge WordCuts ThakurVisibility
open MZV.Carlitz.Analytic (Bounded)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R := ambientRing one hd

/-- A monomial residue isolates a unique coefficient attaining the Gauss minimum,
even if the normalizing scalar is initially specified without its valuation. -/
theorem unique_of_monomial {P : Series R} {v s : Int} {b : R} {n : Nat}
    (pv : LeastChart one hd P v) (sc : FractionOrder hd b s)
    (red : Reduction one hd (Lift b*P) (X n)) :
    FractionOrder hd (P.coeff n) v ∧ ∀ i,FractionOrder hd (P.coeff i) v → i=n := by
  have unit : FractionOrder hd ((X n:Series R).coeff n) 0 := by
    change FractionOrder hd (if n=n then (1:R) else (0:R)) 0
    rw [if_pos rfl];exact fracOrder_one one hd
  have ns:=order_respects_layer one hd (agree_symm one hd red.same) n unit
  rw [lift_coeff] at ns
  have nz : P.coeff n≠0 := fun z=>fracOrder_nonzero one hd ns (by rw [z,mul_zero])
  obtain ⟨t,nt⟩:=fracOrder_exists one hd nz
  have eq:=order_unique (fracOrder_mul one hd sc nt) ns
  have low:=exact_le_lower one hd nt (pv.bound n)
  obtain ⟨j,jv⟩:=pv.attained
  have hp:=red.actual one hd j
  rw [lift_coeff] at hp
  have ls:=exact_le_lower one hd (fracOrder_mul one hd sc jv) hp
  have matchv:t=v:=by omega
  subst t
  refine ⟨nt,fun i iv=>?_⟩
  have value:=fracOrder_mul one hd sc iv
  rw [eq] at value
  have r:=order_respects_layer one hd red.same i (by rwa [lift_coeff])
  by_cases e : i=n
  · exact e
  · exact False.elim (fracOrder_nonzero one hd r (if_neg e))

/-- A product of a shifted head with another factor having monomial reduction:
its first possible minimal exponent is M+n, and its last is M+u. -/
theorem shifted_isolated_width {h G : Series R} {v β : Int} {b c : R} {M m n u : Nat}
    (cv : FractionOrder hd c β) (hn : FractionOrder hd (h.coeff n) v)
    (onlyN : ∀i,FractionOrder hd (h.coeff i) v→i=n) (hb : ChartBound one hd h v)
    (nu : n<u)
    (gb : ChartBound one hd G (v+β))
    (close : AgreeAt one hd G (monomial (M+u) b-monomial M c*h) (v+β))
    (root : ∃T : Series R, ∃B, Bounded T B ∧ G=powK (nodeFactor 1 (1:R)) m*T) : n+m≤u := by
  let F:=monomial (M+u) b-monomial M c*h
  change AgreeAt one hd G F (v+β) at close
  have cf (i : Nat) (ne : i≠M+u) :
      F.coeff i= -(if M≤i then c*h.coeff (i-M) else 0) := by
    change (if i=M+u then b else 0)-(monomial M c*h).coeff i=_
    rw [if_neg ne,monomial_mul_coeff,sub_eq_add_neg,zero_add]
  have inner : FractionOrder hd (F.coeff (M+n)) (v+β) := by
    rw [cf _ (by omega),if_pos (by omega),show M+n-M=n by omega,Int.add_comm]
    exact fracOrder_neg one hd (fracOrder_mul one hd cv hn)
  have gs : LeastChart one hd G (v+β) :=
    ⟨gb,M+n,order_respects_layer one hd (agree_symm one hd close) _ inner⟩
  obtain ⟨T,B,bt,eq⟩:=root
  have refl : AgreeAt one hd G (powK (nodeFactor 1 (1:R)) m*T) (v+β) := by
    unfold AgreeAt;rw [←eq,sub_eq_add_neg,add_neg];exact fun _=>Or.inl rfl
  obtain ⟨l,r,ol,orr,span⟩:=multiplicity_width one hd gs bt refl
  have pos (i : Nat) (oi : FractionOrder hd (F.coeff i) (v+β)) : i=M+u ∨ i=M+n := by
    by_cases endp : i=M+u
    · exact Or.inl endp
    right
    rw [cf i endp] at oi
    by_cases le : M≤i
    · rw [if_pos le] at oi
      rcases hb (i-M) with z|⟨t,ot,vt⟩
      · exact False.elim (fracOrder_nonzero one hd oi (by rw [z,mul_zero,neg_zero]))
      · have vv:=order_unique oi (fracOrder_neg one hd (fracOrder_mul one hd cv ot))
        have e:t=v:=by omega
        have j:=onlyN _ (e ▸ ot)
        omega
    · rw [if_neg le,neg_zero] at oi
      exact False.elim (fracOrder_nonzero one hd oi rfl)
  have ll:=pos _ (order_respects_layer one hd close _ ol)
  have rr:=pos _ (order_respects_layer one hd close _ orr)
  omega

include one hd in
/-- The refined round-packet bound for the actual binary Thakur mixed series,
including the empty-prefix (strict Eulerian word) specialization. -/
theorem binary_critical_endpoint (A : Alphabet K) (size : A.elems.length=2)
    (P I : Word) (a c : Nat) (pp : Positive P) (pt : Positive (a::(I++[c])))
    (all : ∀u T,I++[c]=u++T →T≠[]→Thakur.Weak.Eulerian A T)
    (prefixPeriods : Thakur.Weak.PrefixPeriods A P) (mixed : Thakur.Weak.MixedPeriod A P a (I++[c])) :
    c+1≤Terminal.terminalOrder 2 2 (BinaryShape.after a (I.length+1)) := by
  let d:=I.length+1
  let k:=a-1
  have a0:=pt a (List.mem_cons_self ..)
  have eq:k+1=a:=by dsimp [k];omega
  have hq : 1<A.elems.length:=by omega
  have dvd (n : Nat) : A.elems.length-1∣n:=by rw [size];exact Nat.one_dvd _
  have sz : A.elems.length=2^1:=by simpa using size
  obtain ⟨r⟩:=critical_root one hd A BinaryShape.prime_two sz hq P I a c pp pt all prefixPeriods mixed (dvd _) (dvd _)
  obtain ⟨e,n,j,gap,term,red⟩:=BinaryChart.higher_monomial one hd A size d k (by dsimp [d];omega)
  have red' : Reduction one hd (Lift (BinaryFactors.xpower one hd e)*chart one hd hq d k) (X n) := by
    simpa only [size] using red
  have se : FractionOrder hd (BinaryFactors.xpower one hd e) (e:Int) :=
    ⟨X e,1,seriesOne one,e,0,(mono_initial one e).ord,one_order one,rfl,by omega⟩
  have ga:=(all_charts_exact one hd A BinaryShape.prime_two sz hq d k).1
  obtain ⟨nval,onlyN⟩:=unique_of_monomial one hd ga se red'
  have top:=r.topIndex
  rw [size] at top
  change 1*r.u=2*(k+1) at top
  rw [Nat.one_mul] at top
  have ppow : 0<2^j:=Nat.pow_pos (by decide)
  have width:=shifted_isolated_width one hd r.factorOrder nval onlyN ga.bound (by omega : n<r.u)
    r.bound r.close r.root
  have bound:r.multiplicity≤2^j:=by omega
  have lo:=r.lower
  change c+1≤A.elems.length^d*r.multiplicity at lo
  rw [size] at lo;rw [eq] at term
  exact term ▸ Nat.le_trans lo (Nat.mul_le_mul_left _ bound)

end MZV.ThakurGauss
