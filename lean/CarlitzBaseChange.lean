import CarlitzAnalyticFamilies
import CarlitzAnalyticGeometric
import FiniteFieldAverage

namespace MZV.Carlitz.BaseChange
open Thakur CutoffRing FiniteFieldAverage FieldMoments PacketCoefficients Analytic
variable {K : Type u} {L : Type v} [CutoffRing K] [CutoffRing L] (C : ScalarMap K L)

def coeffMap (F : Series K) : Series L := ⟨fun n => C.cast (F.coeff n)⟩

def seriesMap (C : ScalarMap K L) : ScalarMap (Series K) (Series L) where
  cast := coeffMap C
  zero := Series.ext (funext (fun _ => C.zero))
  one := by
    apply Series.ext; funext n
    change C.cast (if n=0 then 1 else 0)=(if n=0 then 1 else 0)
    split <;> first | exact C.zero | exact C.one
  add F G := Series.ext (funext (fun n => C.add (F.coeff n) (G.coeff n)))
  mul F G := by
    have sums (n : Nat) (g : Fin n→K) : C.cast (sumBelow n g)=sumBelow n (fun i => C.cast (g i)) := by
      induction n with
      | zero => exact C.zero
      | succ n ih => rw [sumBelow,C.add,ih,sumBelow]
    apply Series.ext; funext n
    have eq := sums (n+1) (fun i => F.coeff i.val*G.coeff (n-i.val))
    simp only [C.mul] at eq
    exact eq

theorem mono (n : Nat) (a : K) : (seriesMap C).cast (monomial n a)=monomial n (C.cast a) := by
  apply Series.ext; funext j
  change C.cast (if j=n then a else 0)=if j=n then C.cast a else 0
  split <;> first | rfl | exact C.zero

theorem map_node {Q : Nat} (hQ : 2≤Q) :
    (seriesMap C).cast (nodeInverse Q)=nodeInverse (K:=L) Q := by
  let D := denominator (nodeDenominator (K:=L) Q)
  let J : Series L := ⟨inverseCoeff (nodeDenominator Q)⟩
  have inv : J*D=1 := (mul_comm ..).trans (denominator_mul_inverse _)
  have c := congrArg (seriesMap C).cast (nodeInverse_identity (K:=K) hQ)
  rw [(seriesMap C).mul,(seriesMap C).add,(seriesMap C).one,mono,mono,C.neg,C.one] at c
  have er : D*(seriesMap C).cast (nodeInverse Q)=D*nodeInverse Q := by
    dsimp only [D]
    rw [nodeDenominator_eq hQ,c,nodeInverse_identity hQ]
  simpa only [←mul_assoc,inv,one_mul] using congrArg (fun F => J*F) er

theorem map_factor {q : Nat} (hq : 1<q) (d a : Nat) :
    (seriesMap C).cast (degreeFactor q d a)=degreeFactor q d a := by
  have inv (i : Nat) : (seriesMap C).cast (invEll q i)=invEll q i := by
    induction i with
    | zero => exact (seriesMap C).one
    | succ i ih =>
      have hz : q≤q^(i+1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      rw [invEll,(seriesMap C).mul,ih,map_node C (by omega),invEll]
  induction a with
  | zero => exact (seriesMap C).one
  | succ a ih =>
    change (seriesMap C).cast (invEll q d*degreeFactor q d a)=_
    rw [(seriesMap C).mul,inv,ih]; rfl

theorem map_li {q : Nat} (hq : 1<q) (w : WordCuts.Word) :
    (seriesMap C).cast (li q w)=li q w := by
  have finite (d : Nat) (u : WordCuts.Word) :
      (seriesMap C).cast (cutoff (degreeFactor q) d u)=cutoff (degreeFactor q) d u := by
    induction d generalizing u with
    | zero => cases u with
              | nil => exact (seriesMap C).one
              | cons => exact (seriesMap C).zero
    | succ d ih =>
      cases u with
      | nil => exact (seriesMap C).one
      | cons a t => rw [cutoff_succ_cons,(seriesMap C).add,(seriesMap C).mul,ih,ih,map_factor C hq,cutoff_succ_cons]
  apply Series.ext; funext n
  have eq:=congrArg (fun F : Series L => F.coeff n) (finite (n+1) w)
  exact eq

theorem map_pow (F : Series K) (k : Nat) :
    (seriesMap C).cast (seriesPow F k)=seriesPow ((seriesMap C).cast F) k := by
  induction k with
  | zero => exact (seriesMap C).one
  | succ k ih => rw [seriesPow,(seriesMap C).mul,ih,seriesPow]

private def digit (b : Fin 2) : L := if b=0 then 0 else 1

private theorem dichotomy : ∀ b : Fin 2, b=0 ∨ b=1 := by decide

def binaryCast (ch : HasCharacteristic 2 L) : ScalarMap (Fin 2) L where
  cast := digit
  zero := rfl
  one := rfl
  add a b := by
    have oneone : (1:L)+1=0 := by simpa only [natScalar,zero_add] using ch.vanishes
    rcases dichotomy a with rfl|rfl <;> rcases dichotomy b with rfl|rfl
    · exact (zero_add (0:L)).symm
    · exact (zero_add (1:L)).symm
    · exact (add_zero (1:L)).symm
    · exact oneone.symm
  mul a b := by
    rcases dichotomy a with rfl|rfl <;> rcases dichotomy b with rfl|rfl
    · exact (zero_mul (0:L)).symm
    · exact (zero_mul (1:L)).symm
    · exact (mul_zero (1:L)).symm
    · exact (mul_one (1:L)).symm

theorem binary_family (ch : HasCharacteristic 2 L) {i n : Nat} {w : List Nat} (sh : Family 2 2 i n w) :
    Geometric.Eulerian L 2 w := by
  let C := binaryCast ch
  obtain ⟨D,P,d,b,db,pb,hc,he⟩ := BinaryFamilies.binary_family_euler sh
  have bound (F : Series (Fin 2)) (m : Nat) (hf : Bounded F m) : Bounded ((seriesMap C).cast F) m :=
    fun j hj => (congrArg C.cast (hf j hj)).trans C.zero
  refine ⟨by simp,?_⟩
  simp only [Nat.reduceSub,Nat.div_one]
  change Geometric.RationalMultiple (li (K:=L) 2 w) (seriesPow (li 2 [1]) w.sum)
  refine ⟨(seriesMap C).cast D,(seriesMap C).cast P,d,b,bound D d db,bound P b pb,(congrArg C.cast hc).trans C.one,?_⟩
  have eq := congrArg (seriesMap C).cast he
  change (seriesMap C).cast (D*li 2 w)=(seriesMap C).cast (P*seriesPow (li 2 [1]) w.sum) at eq
  rw [(seriesMap C).mul,(seriesMap C).mul,map_li C (by decide),map_pow,map_li C (by decide)] at eq
  exact eq

theorem family_euler (A : Alphabet K) {p f i n : Nat} {w : List Nat}
    (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length) (one : (1:K)≠0)
    (hd : ∀ a b : K, a≠0 → b≠0 → a*b≠0) (sh : Family p A.elems.length i n w) :
    Geometric.Eulerian K A.elems.length w := by
  by_cases gt : 2<A.elems.length
  · exact Geometric.family_euler_of_two_lt A hp gt size one hd sh
  have q2 : A.elems.length=2 := by omega
  have p2 : p=2 := by
    have pbig := hp.1
    cases f with
    | zero => simp at size;omega
    | succ k =>
      have le : p≤p^(k+1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      omega
  subst p
  have ch := characteristic_of_prime_power A one hd hp size
  rw [q2] at sh ⊢
  exact binary_family ch sh

end MZV.Carlitz.BaseChange
