import ThakurBinarySelectedDifference

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments WordCuts CarlitzInterpolationAmbient CarlitzSubspace CarlitzCanonical
open ValueAlgebra CarlitzResidues ThakurGauss BinaryPlace
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
include one dom size

/-- Given stability in both minimum slots through the chosen precision, the
actual nonsaturated obstruction identifies their entire low coefficient lists. -/
theorem Obstruction.critical_jet_comparison {s b c i k e r u L : Nat} (o : Obstruction A [s] b c)
    (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e) (ep : 0<e) (strict : s+e<2^i)
    (tr : after c r=3*2^(k+1)) (pu : after s u=2^(k+2))
    (positive : 0<L) (small : L≤2^k) (prefixBound : L≤s)
    (csame : ∀j,j<L→(normalizedSum one dom A c r).coeff j=(normalizedSum one dom A c (r+1)).coeff j)
    (psame : ∀j,j<L→(normalizedSum one dom A s u).coeff j=(normalizedSum one dom A s (u+1)).coeff j) :
    ∀j,j<L→(normalizedSum one dom A c r).coeff j=(normalizedSum one dom A s u).coeff j := by
  let h:=2^i;let H:=2^(k+1);let N:=2^(k+2);let w:=s+b+c;let δ:=h-(s+e)
  change b+h=N at head;change c=N+e at tail;change s+e<h at strict
  let E:=adjusted c w r-w;let F:=adjusted s w u
  have sp:=o.data.positive s (by simp);have bp:=o.data.head;have cp:=o.data.terminal
  have cap:h≤H:=Nat.pow_le_pow_right (by decide) dy
  have hh:0<H:=Nat.pow_pos (by decide)
  have N2:N=2*H:=Nat.pow_succ' ..
  have dp:0<δ:=by dsimp[δ];omega
  have ra:after c (r+1)=4*H:=by
    rw [after_succ,tr,next,
    low_exp_eq (show 0<3*2^(k+1) by dsimp[H] at hh;omega) (by decide : ¬2∣3) (show 3*2^(k+1)=2^(k+1)*3 from Nat.mul_comm ..)]
    change 3*H+H=4*H;omega
  have ua:after s (u+1)=2^(k+3):=by rw [after_succ,pu,next_dyadic]
  have up:0<u:=by cases u with
    | zero=>change s=N at pu;omega
    | succ u=>omega
  have isol:=strict_isolation (s:=s) (k:=k) (i:=i) (L:=L) (v:=s) (δ:=δ) dy head tail ep (by change s+e+(h-(s+e))=h;omega)
    dp small (by omega) tr ra (terminal_two_ranks A one dom size o head tail ep (by omega) tr) pu ua
  obtain ⟨⟨cs,ca⟩,⟨ss,sa⟩,away⟩:=isol
  change adjusted c w (r+1)=adjusted c w r+δ at cs
  change adjusted s w (u+1)=adjusted s w u+δ at ss
  have actual:=singleton_packet one dom A size s b c r u w L δ sp bp cp up rfl (by omega) (by omega)
    (by have:=after_lower s 1;omega) cs ca ss sa away o.data.prefixPeriods o.data.mixed
  have cstep:adjusted c w (r+1)-w=E+δ:=by rw [cs];dsimp only [E];omega
  have sstep:adjusted s w (u+1)=F+δ:=ss
  simp only [cstep,sstep,Int.sub_zero] at actual
  exact (paired_jets one dom A size (E:=E) (F:=F) dp positive (norm_order one dom A cp r) (norm_order one dom A sp u)
    (norm_order one dom A cp (r+1)) (norm_order one dom A sp (u+1)) csame psame actual).2

open BinaryGrowth Packets FiniteFieldAverage
theorem mapped_selected_jet (C : ScalarMap (Fin 2) K) {a Q R : Nat} (ap : 0<a) (qr : Q<R) (es : List Nat)
    (sort : es.Pairwise (·<·)) (low : ∀i∈es,i<Q) (budget : a+raw 2 es+2^Q=2^R) (j : Nat) (small : 2*j<2^Q) :
    let U:=normalizedSum one dom A a;let d:=es.length;let v:=C.cast (fullJet (unitsOf es) j)
    (U d).coeff j=v ∧ (U (d+1)).coeff j=v := by
  let d:=es.length;let F:=Thakur.Binary.alphabet
  let v:=degreeOrder F (by decide) (by decide : DomainLaw (Fin 2)) a
  have bridge (u : Nat) : (normalizedSum one dom A a u).coeff j=C.cast ((powerSum F u a).coeff (v u+j)):=by
    have eq:degreeOrder A one dom a u=v u:=(binary_cost A one dom size ap u).trans
      (binary_cost F (by decide) (by decide) (by decide) ap u).symm
    change (powerSum A u a).coeff (degreeOrder A one dom a u+j)=_
    rw [eq];exact (congrArg (fun S:Series K=>S.coeff (v u+j)) (Carlitz.BaseChange.map_binary_powerSum A one size C u a)).symm
  obtain ⟨lo,hi⟩:=selected_jet ap qr es sort low budget j small
  exact ⟨(bridge d).trans (congrArg C.cast lo),(bridge (d+1)).trans (congrArg C.cast hi)⟩

omit dom size in
theorem binary_cast_injective (C : ScalarMap (Fin 2) K) {x y : Fin 2} (eq : C.cast x=C.cast y) : x=y := by
  have split (i : Fin 2) : i=0 ∨ i=1:=by decide +revert
  rcases split x with h|h <;> rcases split y with l|l <;> subst x <;> subst y
  · rfl
  · rw [C.zero,C.one] at eq;exact False.elim (one eq.symm)
  · rw [C.one,C.zero] at eq;exact False.elim (one eq)
  · rfl

/-- Equality forced between the two finite, normalized digit polynomials of
the actual obstruction at every precision up to the scalar cutoff and N/4. -/
theorem Obstruction.selected_jet_equality {p b c i k e L : Nat} (o : Obstruction A [p] b c)
    (dy : i≤k+1) (head : b+2^i=2^(k+2)) (tail : c=2^(k+2)+e) (ep : 0<e) (strict : p+e<2^i)
    (positive : 0<L) (small : L≤2^k) (pb : L≤p)
    (xs ds : List Nat) (sx : xs.Pairwise (·<·)) (sd : ds.Pairwise (·<·))
    (xl : ∀i∈xs,i<k+2) (dl : ∀i∈ds,i<k+1) (xsum : p+raw 2 xs=2^(k+2)) (dsum : c+raw 2 ds=3*2^(k+1)) :
    ∀j,j<L→fullJet (unitsOf xs) j=fullJet (unitsOf ds) j := by
  let H:=2^(k+1);let N:=2^(k+2);let T:=2^(k+3)
  have hh:H=2*2^k:=Nat.pow_succ' ..
  have nh:N=2*H:=Nat.pow_succ' ..
  have tn:T=2*N:=Nat.pow_succ' ..
  have pp:=o.data.positive p (by simp);have cp:=o.data.terminal
  let C:=Carlitz.BaseChange.binaryCast (characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size))
  have rx:after p xs.length=N:=by
    have z:=after_take_multiple pp xs sx xsum (fun j hj=>Nat.pow_dvd_pow 2 (xl j hj)) xs.length (Nat.le_refl _)
    rwa [List.take_length,xsum] at z
  have rd:after c ds.length=3*H:=by
    have z:=after_take_multiple cp ds sd dsum (fun j hj=>Nat.dvd_trans (Nat.pow_dvd_pow 2 (dl j hj)) (Nat.dvd_mul_left _ _)) ds.length (Nat.le_refl _)
    rwa [List.take_length,dsum] at z
  have px (j : Nat) (lo:j<L) := mapped_selected_jet A one dom size C pp (show k+2<k+3 by omega) xs sx xl
    (show p+raw 2 xs+2^(k+2)=2^(k+3) by change p+raw 2 xs=N at xsum;change p+raw 2 xs+N=T;omega)
    j (show 2*j<2^(k+2) by change 2*j<N;omega)
  have dc (j : Nat) (lo:j<L) := mapped_selected_jet A one dom size C cp (show k+1<k+3 by omega) ds sd dl
    (show c+raw 2 ds+2^(k+1)=2^(k+3) by change c+raw 2 ds=3*H at dsum;change c+raw 2 ds+H=T;omega)
    j (show 2*j<2^(k+1) by change 2*j<H;omega)
  have agree:=o.critical_jet_comparison A one dom size dy head tail ep strict rd rx positive small pb
    (fun j h=>(dc j h).1.trans (dc j h).2.symm) (fun j h=>(px j h).1.trans (px j h).2.symm)
  intro j hj;apply binary_cast_injective one C
  exact (px j hj).1.symm.trans ((agree j hj).symm.trans (dc j hj).1)

end MZV.ThakurVisibility.BinaryShape
