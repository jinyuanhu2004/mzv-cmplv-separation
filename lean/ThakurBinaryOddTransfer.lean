import ThakurBinaryDiagonalDescent

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz Carlitz.Analytic CarlitzResidues CutoffRing Joint WordCuts FieldMoments FiniteFieldAverage
open Thakur.FrobeniusDescent CarlitzInterpolationAmbient ValueAlgebra
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K) (size : A.elems.length=2)
local notation "S" => Series K
local notation "R" => Coefficient one hd
local notation "I" => incl one hd
local instance : CutoffRing R := ambientRing one hd
include one hd size

/-- If a power series is a square in the Laurent fraction field,
all its odd coefficients vanish. -/
theorem supported_of_ambient_square {G : S} {z : R} (eq : (I).cast G=z*z) : supported 2 0 G := by
  induction z using Quotient.inductionOn with
  | _ u=>
    have k:=Quotient.exact eq
    change G*(u.den*u.den)=(u.num*u.num)*1 at k
    rw [mul_one,mul_comm] at k
    have d:=square_supported_even A one hd size u.den
    have m:=square_supported_even A one hd size u.num
    have pr:=congrArg (part 2 1) k
    rw [part_mul_zero d,part_other (by decide : 1%2≠0%2) m] at pr
    have zero : part 2 1 G=0:=by
      apply Classical.byContradiction;intro bad
      exact FieldFrobenius.series_domain hd _ _ (FieldFrobenius.series_domain hd _ _ u.nz u.nz) bad pr
    intro i h
    have atI:=congrArg (fun F:S=>F.coeff i) zero
    change (if i%2=1%2 then G.coeff i else 0)=0 at atI
    rwa [if_pos (by omega)] at atI

/-- Odd coefficient extraction commutes with an even multiplier, so
an odd polynomial times a second even series recovers its period line. -/
theorem extract_even_multiple {Z E G C D : S} (cp : Polynomial C) (dp : Polynomial D)
    (dn : D≠0) (odd : supported 2 1 D) (ev : supported 2 0 E) (eg : supported 2 0 G)
    (gc : G.coeff 0≠0) (rest : supported 2 0 (C*Z+D*E))
    (line : Geometric.RationalMultiple Z G) : Geometric.RationalMultiple E G := by
  have q:=part_other (by decide:1%2≠0%2) rest
  have os : supported 2 1 (D*E):=support_mul odd ev
  rw [part_add,part_support os] at q
  have ch (F:S) : F+F=0:=by
    apply embed_injective one hd
    change (I).cast (F+F)=(I).cast 0
    rw [ScalarMap.add,ScalarMap.zero]
    exact BinaryPlace.char_two one hd A size _
  have z:=congrArg (fun x:S=>x+D*E) q
  change (part 2 1 (C*Z)+D*E)+D*E=0+D*E at z
  rw [add_assoc,ch,add_zero,zero_add] at z
  apply cancel_polynomial_multiple A one hd size dp dn gc
  rw [←z]
  exact part_rational_multiple A one hd size eg (poly_times_multiple cp line) 1

/-- A degreewise parity identity between equal-weight weak prefixes
transfers their actual mixed period when both terminal entries are even. -/
theorem odd_cutoff_transfer {P Q : Word} {a c : Nat} (wt : P.sum=Q.sum) (evenQ : 2∣Q.sum)
    (pq : Positive Q) (pos : Positive [a,c]) (ea : 2∣a) (ec : 2∣c) {C D : S}
    (cp : Polynomial C) (dp : Polynomial D) (dn : D≠0) (odd : supported 2 1 D)
    (sq : ∀n,supported 2 0 (Thakur.Weak.inclusive A n Q))
    (key : ∀n,supported 2 0 (C*Thakur.Weak.inclusive A n P+D*Thakur.Weak.inclusive A n Q))
    (line : Thakur.Weak.MixedPeriod A P a [c]) : Thakur.Weak.MixedPeriod A Q a [c] := by
  let T:=fun n=>powerSum A n a*cutoff (powerSum A) n [c]
  let F:=fun P : Word=>fun N=>degreeSum (fun n=>Thakur.Weak.inclusive A n P*T n) N
  have evT (n : Nat) : supported 2 0 (T n):=even_double_factor A one hd size ea ec n
  have eqn (N : Nat) : supported 2 0 (C*F P N+D*F Q N):=by
    dsimp only [F];rw [←ThakurGauss.ds_times,←ThakurGauss.ds_times,←ThakurGauss.ds_add]
    apply even_degree_sum;intro n
    have h:=support_mul (key n) (evT n)
    simpa only [add_mul,mul_assoc] using h
  obtain ⟨Z,zlim,zper⟩:=line
  let E:=Analytic.Weak.sign Q.length*Thakur.Weak.mixedValue A Q [a,c]
  have elim : Analytic.Weak.Limit (F Q) E:=Thakur.Weak.mixed_limit A Q [c] pq pos
  have ee : supported 2 0 E:=by
    intro i oi;obtain ⟨N,k⟩:=elim i
    rw [←k N (Nat.le_refl _) i (Nat.le_refl _)]
    exact even_degree_sum _ (fun n=>support_mul (sq n) (evT n)) N i oi
  have rest : supported 2 0 (C*Z+D*E):=by
    intro i oi
    obtain ⟨L,l⟩:=zlim i;obtain ⟨M,m⟩:=elim i
    let N:=max L M
    have ar:=Analytic.Weak.agrees_ring (K:=K) i
    have same (G:S) : Analytic.Weak.agrees i G G:=fun _ _=>rfl
    have h:=ar.add (ar.mul (same C) (l N (Nat.le_max_left ..))) (ar.mul (same D) (m N (Nat.le_max_right ..)))
    exact (h i (Nat.le_refl _)).symm.trans (eqn N i oi)
  let w:=Q.sum+a+c
  let G:=seriesPow (li (K:=K) 2 [1]) w
  have ew : 2∣w:=Nat.dvd_add (Nat.dvd_add evenQ ea) ec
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
  have lz : Geometric.RationalMultiple Z G:=by
    rcases zper with z|⟨_,z⟩
    · subst Z;exact ⟨1,0,0,0,fun i h=>if_neg (by omega : i≠0),fun _ _=>rfl,rfl,by rw [mul_zero,zero_mul]⟩
    · simpa only [wt,size,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.reduceSub,Nat.div_one] using z
  refine ⟨E,elim,Or.inr ⟨by simp [size],?_⟩⟩
  simpa only [size,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.reduceSub,Nat.div_one] using
    extract_even_multiple A one hd size cp dp dn odd ee eg (gc ▸ one) rest lz

end MZV.ThakurVisibility.BinaryShape
