import ThakurDeepPerturbation

namespace MZV.Thakur.FrobeniusDescent
open Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
variable {K : Type u} [CutoffRing K]

/-- The complete list of terminal shapes after all deeper perturbations are removed.
The depth-two perturbation records the upper bound with its weak-prefix weight. -/
inductive ReducedShape (p q : Nat) : Nat → Nat → Word → Prop where
  | diagonal (b : Nat) : ReducedShape p q 0 ((q-1)*p^b) [(q-1)*p^b]
  | canonical (V b k r : Nat) : ReducedShape p q V (q^r*(q^(k+1)*p^b))
      (word q (q^(k+1)*p^b) (p^b) r)
  | double (V b k delta : Nat) (pos : 0<delta) (bound : V+(q-1)*delta≤p^b) :
      ReducedShape p q V (q^(k+1)*p^b+delta) [q^(k+1)*p^b-p^b]

/-- After suffix inheritance, the only terminal shape with a positive prefix
weight that can fail to be Eulerian is a positively perturbed double. -/
theorem reduce_shape (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f V t : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    {W : Word} (shape : ThakurVisibility.TerminalShape p (f+1) V t W) 
    (all : ∀ a E,W++[(p^(f+1)-1)*t]=a::E →
      ∀ U T : Word,E=U++T → T≠[] → Weak.Eulerian A T) :
    ReducedShape p (p^(f+1)) V t W := by
  have pp : 0<p:=by have :=hp.1;omega
  have qp : 1<p^(f+1):=by omega
  cases shape with
  | diagonal b=>exact .diagonal b
  | perturbed j b k r delta V kp exp bound chart=>
    cases k with
    | zero=>omega
    | succ k=>
      let q:=p^(f+1)
      let B:=q^(k+1)*p^b
      have jb : p^j=B:=by rw [exp,Nat.pow_add,Nat.pow_mul];exact Nat.mul_comm ..
      rw [jb] at all ⊢
      have canonical (z : delta=0) : ReducedShape p q V (q^r*B+delta) (word q B (p^b) r) := by
        rw [z,Nat.add_zero]
        exact .canonical V b k r
      by_cases zero : delta=0
      · exact canonical zero
      cases r with
      | zero=>
        simpa only [Nat.pow_zero,Nat.one_mul,word,suffix] using
          (ReducedShape.double (p:=p) (q:=q) V b k delta (by omega) bound)
      | succ r=>
        apply canonical
        apply deep_perturbation_zero A one hd hp size hq b k r delta (by rw [size];omega)
        simpa only [size] using all (B-p^b) (suffix q B (r+1)++[(q-1)*(q^(r+1)*B+delta)]) rfl

/-- After suffix inheritance, the only terminal shape with a positive prefix
weight that can fail to be Eulerian is a positively perturbed double. -/
theorem shape_alternative (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f V t : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    {W : Word} (shape : ThakurVisibility.TerminalShape p (f+1) V t W) (hv : 0<V)
    (all : ∀ a E,W++[(p^(f+1)-1)*t]=a::E →
      ∀ U T : Word,E=U++T → T≠[] → Weak.Eulerian A T) :
    let q:=p^(f+1);let e:=q-1
    Weak.Eulerian A (W++[e*t]) ∨ ∃ b k delta,0<delta ∧ V+e*delta≤p^b ∧
      t=q^(k+1)*p^b+delta ∧ W=[q^(k+1)*p^b-p^b] := by
  have qp : 1<p^(f+1):=by omega
  have pp : 0<p:=by have :=hp.1;omega
  dsimp only
  cases reduce_shape A one hd hp size hq shape all with
  | diagonal b=>omega
  | double V b k delta pos bound=>exact Or.inr ⟨b,k,delta,pos,bound,rfl,rfl⟩
  | canonical V b k r=>
    left
    let q:=p^(f+1)
    let B:=q^(k+1)*p^b
    have high : 1<q^(k+1):=Nat.lt_of_lt_of_le qp (by
      change q≤q^(k+1)
      rw [Nat.pow_succ' (m:=q) (n:=k)];exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.lt_trans (by decide) qp)))
    have gb : p^b<B:=by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right high (Nat.pow_pos pp : 0<p^b)
    have id : word q B (p^b) r++[(q-1)*(q^r*B)]=word q B (p^b) (r+1):=by
      simp only [word,List.cons_append,suffix_snoc]
    rw [id]
    simpa only [size] using canonical_eulerian one hd A hp size (by omega) ⟨b,rfl⟩ k
      (show B=A.elems.length^(k+1)*p^b by rw [size]) gb (r+1)

end MZV.Thakur.FrobeniusDescent
