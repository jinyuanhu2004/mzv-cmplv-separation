import CarlitzClassification
import CarlitzComparison
import ThakurTerminal
import JointSeparation

namespace MZV.Joint

open WordCuts Thakur CutoffRing

variable {K : Type u} [CutoffRing K]

/-- Data at the first Carlitz chart, in the variable Y=1-X. The order is
given for each individually classified tail. The agreement statement is
the vanishing-pattern consequence of the difference of the complete
head-times-tail summands being divisible by Y^w after nonzero rescaling.
The head is included even when its normalized leading factor equals one. -/
structure CarlitzChart (p q : Nat) (C : CutData (Carlitz.li (K := K) q)) where
  chart : Nat → Word → Series K
  leading {a : Nat} {E : Word} {i n : Nat} : 0<a → Carlitz.Family p q i n E →
    HasXOrder (chart a E) (q*(q^n*p^i))
  agree {u E F : Word} {a b : Nat} :
    0<a → a<b → E≠[] → F≠[] → C.hidden E → C.hidden F →
    Linked (Carlitz.li (K := K) q) (u++a::E) (u++b::F) →
    ∀ k, k<a+E.sum → ((chart a E).coeff k=0 ↔ (chart b F).coeff k=0)

private theorem sum_join (a b : Word) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- Classification, separate leading terms, and congruence below the
residual weight imply the common terminal needed by the moment comparison. -/
theorem sameTerminalShapes_of_chart {p q f : Nat} (hp : 1<p) (hq : 1<q) (hqf : q=p^f)
    (C : CutData (Carlitz.li (K := K) q)) {Euler : Word → Prop}
    (bounds : Carlitz.FamilyDegreeBounds p q Euler)
    (hidden_euler : ∀ E, E≠[] → Positive E → C.hidden E → Euler E)
    (H : CarlitzChart p q C) : SameTerminalShapes C := by
  intro u a b E F ha hab ne nf hE hF link
  have posE : Positive E := fun x hx => link.2.2.1 x
    (List.mem_append_right _ (List.mem_cons_of_mem a hx))
  have posF : Positive F := fun x hx => link.2.2.2.1 x
    (List.mem_append_right _ (List.mem_cons_of_mem b hx))
  obtain ⟨i,n,hi⟩ := Carlitz.family_of_eulerian hp hq hqf bounds ne posE
    (hidden_euler _ ne posE hE)
  obtain ⟨j,m,hj⟩ := Carlitz.family_of_eulerian hp hq hqf bounds nf posF
    (hidden_euler _ nf posF hF)
  have sameWeight := C.weight link
  simp only [sum_join,List.sum_cons] at sameWeight
  have sw : a+E.sum = b+F.sum := by omega
  have scalePower (r s : Nat) : q^r*p^s=p^(f*r+s) := by
    rw [Nat.pow_add,Nat.pow_mul,←hqf]
  have hpq : p ∣ q := by
    cases f with
    | zero => simp_all
    | succ f => rw [hqf,Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have eb := Carlitz.family_terminal_le hi
  have fb := Carlitz.family_terminal_le hj
  rw [scalePower] at eb fb
  have eord := H.leading ha hi
  have ford := H.leading (by omega : 0<b) hj
  rw [scalePower n i] at eord
  rw [scalePower m j] at ford
  have eqScale := Terminal.power_scale_eq_of_jets (w:=a+E.sum) hp hq hpq
    (by omega : (q-1)*p^(f*n+i)<a+E.sum)
    (by omega : (q-1)*p^(f*m+j)<a+E.sum) eord.1 eord.2 ford.1 ford.2
    (H.agree ha hab ne nf hE hF link)
  have tailShape {i n : Nat} {E : Word} (hf : Carlitz.Family p q i n E) :
      Carlitz.Tail q ((q-1)*p^(f*n+i)) E.reverse := by
    have h := Carlitz.family_tail (by omega : 0<p) hq hf
    simpa only [←scalePower, Nat.mul_left_comm, Nat.mul_assoc] using h
  exact ⟨_,tailShape hi,eqScale ▸ tailShape hj⟩

end MZV.Joint

