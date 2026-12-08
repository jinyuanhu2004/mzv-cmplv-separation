import ThakurDoubleDescent

namespace MZV.Thakur.FrobeniusDescent
open Carlitz Carlitz.Analytic CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
variable {K : Type u} [CutoffRing K]

/-- Explicit candidate families of nonempty Eulerian words for q>2.
The last constructor uses j+1 so that every exceptional exponent is positive. -/
inductive LargerFamily (p q : Nat) : Word → Prop where
  | singleton (n : Nat) : LargerFamily p q [(q-1)*n]
  | canonical (b k r : Nat) : LargerFamily p q (word q (q^(k+1)*p^b) (p^b) (r+1))
  | diagonal (b : Nat) : LargerFamily p q [(q-1)*p^b,(q-1)*((q-1)*p^b)]
  | exceptional (i j : Nat) : LargerFamily p q
      [(q-1)*(q^(j+1)*p^i),(q^(j+1+2)-1-(q-1)*q^(j+1))*p^i]

private theorem exceptional_entries {q h g delta j : Nat} (hq : 1<q)
    (balance : (q-1)*delta+g=h) (hscale : h=q^(j+1)*g) :
    [q*h-h,(q-1)*(q*h+delta)]=
    [(q-1)*(q^(j+1)*g),(q^(j+1+2)-1-(q-1)*q^(j+1))*g] := by
  let e:=q-1
  have eq : e+1=q:=by dsimp [e];omega
  have de (n : Nat) : e*n+n=q*n:=by simpa only [Nat.add_mul,Nat.one_mul] using congrArg (·*n) eq
  have lhs :=de h
  have rhs :=de (q*h)
  have big : q^(j+1+2)*g=q*(q*h):=by rw [hscale,Nat.pow_succ' (m:=q) (n:=j+1+1),Nat.pow_succ' (m:=q) (n:=j+1),Nat.mul_assoc,Nat.mul_assoc]
  have small : (q-1)*q^(j+1)*g=e*h:=by rw [hscale,Nat.mul_assoc]
  change e*delta+g=h at balance
  rw [Nat.sub_mul (q^(j+1+2)-1) ((q-1)*q^(j+1)) g,Nat.sub_mul (q^(j+1+2)) 1 g,Nat.one_mul,big,small,←hscale,Nat.mul_add]
  change [q*h-h,e*(q*h)+e*delta]=[e*h,q*(q*h)-g-e*h]
  simp only [List.cons.injEq,and_true]
  omega

theorem family_from_shape (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f t : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (rigid : NodeRigidity A p) {W : Word} (shape : ReducedShape p A.elems.length 0 t W) :
    let q:=A.elems.length;let e:=q-1;let c:=e*t
    Positive (W++[c]) → Weak.Eulerian A [c] → Weak.Eulerian A (W++[c]) →
    LargerFamily p q (W++[c]) := by
  dsimp only
  intro pos tail full
  cases shape with
  | diagonal b=>exact .diagonal b
  | canonical _ b k r=>
    have id : ∀B g,word A.elems.length B g r++[(A.elems.length-1)*(A.elems.length^r*B)]=
        word A.elems.length B g (r+1):=by intro B g;simp only [word,List.cons_append,suffix_snoc]
    rw [id];exact .canonical b k r
  | double _ b k delta pd bound=>
    let q:=A.elems.length
    let e:=q-1
    let H:=p^b
    let Q:=q^(k+1)*H
    let a:=Q-H
    let c:=e*(Q+delta)
    have hq' : 1<q:=by dsimp[q];omega
    have tiny : 0+e*delta<H:=by
      have cp :=scale_coprime hq' size b
      have ep : 1<e:=by dsimp[e,q];omega
      have ne : e*delta≠H:=by
        intro z
        have dv : e∣H:=z ▸ Nat.dvd_mul_right _ _
        have gg:=Nat.gcd_eq_left_iff_dvd.mpr dv
        change Nat.gcd e H=1 at cp;omega
      change 0+e*delta≤H at bound;omega
    have dat : MixedDouble A [] a c:=⟨by simp [Positive],pos _ (List.mem_cons_self ..),
      pos _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
      fun U _ cut nz=>False.elim (nz (List.append_eq_nil_iff.mp cut.symm).1),
      tail,ThakurGauss.strict_mixed A (pos _ (List.mem_cons_self ..)) full⟩
    obtain ⟨_,k0,i,j,bal,scale⟩:=perturbed_double_parameters A one hd hp size hq rigid [] b k delta pd tiny (Nat.dvd_zero _) dat
    subst k
    change LargerFamily p q [q^(0+1)*H-H,e*(q^(0+1)*H+delta)]
    rw [Nat.pow_one,exceptional_entries hq' bal scale]
    exact .exceptional i j

end MZV.Thakur.FrobeniusDescent
