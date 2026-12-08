import ThakurBinaryOddJet
import ThakurBinaryReciprocity
import CarlitzBaseChange

namespace MZV.Carlitz.BaseChange
open Thakur CutoffRing Joint FiniteFieldAverage FieldMoments CarlitzSubspace
open ThakurVisibility.BinaryShape (prime_two)
variable {K : Type u} {T : Type v} [CutoffRing K] [CutoffRing T]

theorem map_denominator (C : ScalarMap K T) (l : List K) :
    (seriesMap C).cast (denominator l)=denominator (l.map C.cast) := by
  apply Series.ext;funext n
  cases n with
  | zero=>exact C.one
  | succ n=>
    change C.cast (l[n]?.getD 0)=((l.map C.cast)[n]?).getD 0
    rw [List.getElem?_map];cases e:l[n]? with
    | none=>exact C.zero
    | some a=>rfl

theorem map_inverse (C : ScalarMap K T) (l : List K) :
    (seriesMap C).cast ⟨inverseCoeff l⟩=⟨inverseCoeff (l.map C.cast)⟩ := by
  let D:=denominator (l.map C.cast)
  let J:Series T:=⟨inverseCoeff (l.map C.cast)⟩
  let U:Series T:=(seriesMap C).cast ⟨inverseCoeff l⟩
  have unit:D*J=1:=denominator_mul_inverse _
  have iu:=congrArg (seriesMap C).cast (denominator_mul_inverse l)
  rw [(seriesMap C).mul,(seriesMap C).one,map_denominator] at iu
  change D*U=1 at iu
  calc U=(D*J)*U := by rw [unit,one_mul]
       _=J*(D*U) := by rw [mul_comm D J,mul_assoc]
       _=J := by rw [iu,mul_one]

theorem map_reciprocal (C : ScalarMap K T) (l : List K) (s : Nat) :
    (seriesMap C).cast (reciprocalPower l s)=reciprocalPower (l.map C.cast) s := by
  apply Series.ext;funext n
  change C.cast (if l.length*s≤n then (seriesPow ⟨inverseCoeff l⟩ s).coeff (n-l.length*s) else 0)=
    if (l.map C.cast).length*s≤n then (seriesPow ⟨inverseCoeff (l.map C.cast)⟩ s).coeff (n-(l.map C.cast).length*s) else 0
  rw [List.length_map];split
  · exact congrArg (fun t:Series T=>t.coeff _) ((map_pow C _ _).trans (congrArg (fun y=>seriesPow y s) (map_inverse C l)))
  · exact C.zero

private theorem trace_mapped {α : Type w} (C : ScalarMap K T) (ls : List α) (f : α→K) :
    C.cast (trace ls f)=trace ls (fun i=>C.cast (f i)) := by
  induction ls with
  | nil=>exact C.zero
  | cons a ls ih=>change C.cast (f a+trace ls f)=_;rw [C.add,ih];rfl

private theorem binary_monics {V : Type w} [CutoffRing V] (A : Alphabet K) (one : (1:K)≠0)
    (size : A.elems.length=2) (C : ScalarMap (Fin 2) K) (d : Nat) (f : List K→V) :
    trace (monics Thakur.Binary.alphabet d) (fun l=>f (l.map C.cast))=trace (monics A d) f := by
  induction d generalizing f with
  | zero=>rfl
  | succ d ih=>
    rw [monics_front,monics_front,ThakurVisibility.BinaryPlace.trace_binary (by decide : (1:Fin 2)≠0)
      Thakur.Binary.alphabet (by decide),ThakurVisibility.BinaryPlace.trace_binary one A size]
    simp only [List.map_cons,C.zero,C.one];rw [ih (fun l=>f (0::l)),ih (fun l=>f (1::l))]

private theorem idtrace {L : Type w} [CutoffRing L] (s : Nat) (w : List (List L)) :
    seriesSum (w.map (fun a=>reciprocalPower a s))=trace w (fun a=>reciprocalPower a s) := by
  induction w with
  | nil=>rfl
  | cons a w ih=>change _+seriesSum _=_+trace _ _;rw [ih]

theorem map_binary_powerSum (A : Alphabet K) (one : (1:K)≠0) (size : A.elems.length=2)
    (C : ScalarMap (Fin 2) K) (d s : Nat) :
    (seriesMap C).cast (powerSum Thakur.Binary.alphabet d s)=powerSum A d s := by
  rw [powerSum,powerSum,idtrace,idtrace,trace_mapped]
  simp only [map_reciprocal]
  exact binary_monics A one size C d (fun a=>reciprocalPower a s)

theorem map_binary_cutoff (A : Alphabet K) (one : (1:K)≠0) (size : A.elems.length=2)
    (C : ScalarMap (Fin 2) K) (d : Nat) (w : List Nat) :
    (seriesMap C).cast (cutoff (powerSum Thakur.Binary.alphabet) d w)=cutoff (powerSum A) d w := by
  induction d generalizing w with
  | zero=>cases w with
    | nil=>exact (seriesMap C).one
    | cons=>exact (seriesMap C).zero
  | succ d ih=>cases w with
    | nil=>exact (seriesMap C).one
    | cons a w=>rw [cutoff_succ_cons,cutoff_succ_cons,(seriesMap C).add,(seriesMap C).mul,
      map_binary_powerSum A one size C,ih,ih]

theorem map_binary_zeta (A : Alphabet K) (one : (1:K)≠0) (size : A.elems.length=2)
    (C : ScalarMap (Fin 2) K) (w : List Nat) :
    (seriesMap C).cast (zeta Thakur.Binary.alphabet w)=zeta A w := by
  apply Series.ext;funext i
  have eq:=congrArg (fun s:Series K=>s.coeff i) (map_binary_cutoff A one size C (i+1) w)
  exact eq

theorem binary_odd_jet (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
    {s l u : Nat} (sp : 0<s) (eq : s+1=2^l*(2*u+1)) (pL : 1<2^l) (d j : Nat) (jl : j<2^l) :
    (powerSum A (d+2) s).coeff (degreeOrder A one dom s (d+2)+j)=(if j=0 ∨ j=2^l-1 then 1 else 0) := by
  let c:=binaryCast (characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size))
  let f:=Thakur.Binary.alphabet
  let V:=degreeOrder f (by decide) (by decide : DomainLaw (Fin 2)) s (d+2)
  have same : V=degreeOrder A one dom s (d+2):=by
    exact (ThakurVisibility.BinaryShape.binary_cost f (by decide) (by decide) (by decide) sp _).trans
      (ThakurVisibility.BinaryShape.binary_cost A one dom size sp _).symm
  have val:=congrArg c.cast (BinaryGrowth.odd_power_sum_jet sp eq pL d j jl)
  change c.cast ((powerSum f (d+2) s).coeff (V+j))=_ at val
  have mapped:=congrArg (fun a:Series K=>a.coeff (V+j)) (map_binary_powerSum A one size c (d+2) s)
  change c.cast ((powerSum f (d+2) s).coeff (V+j))=(powerSum A (d+2) s).coeff (V+j) at mapped
  rw [←same,←mapped,val];split <;> first | exact c.one | exact c.zero

end MZV.Carlitz.BaseChange
