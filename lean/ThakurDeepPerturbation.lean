import ThakurFrobeniusNormalization

namespace MZV.Thakur.FrobeniusDescent
open Carlitz.Analytic Joint CarlitzCanonical CutoffRing FieldMoments FiniteFieldAverage WordCuts
variable {K : Type u} [CutoffRing K]

theorem suffix_snoc (q B r : Nat) :
    suffix q B (r+1)=suffix q B r++[(q-1)*(q^r*B)] := by
  induction r generalizing B with
  | zero=>simp [suffix,Nat.sub_mul]
  | succ r ih=>
    change (q*B-B)::suffix q (q*B) (r+1)=
      (q*B-B)::(suffix q (q*B) r++[(q-1)*(q^(r+1)*B)])
    rw [ih,Nat.pow_succ,Nat.mul_assoc]

/-- A positive perturbation in a terminal shape of depth at least three
contradicts the mixed two-node bound on its Eulerian last two entries. -/
theorem deep_perturbation_zero (A : Alphabet K) (one : (1:K)≠0) (hd : DomainLaw K)
    {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^(f+1)) (hq : 2<A.elems.length)
    (b k r delta : Nat) (small : (A.elems.length-1)*delta≤p^b) :
    let q:=A.elems.length;let e:=q-1;let B:=q^(k+1)*p^b;let c:=e*(q^(r+1)*B+delta)
    (∀ U T : Word,suffix q B (r+1)++[c]=U++T → T≠[] → Weak.Eulerian A T) → delta=0 := by
  let q:=A.elems.length
  let e:=q-1
  let B:=q^(k+1)*p^b
  let D:=q^r*B
  let d:=e*delta
  let c:=e*(q^(r+1)*B+delta)
  dsimp only
  intro all
  by_cases zero : delta=0
  · exact zero
  have eqp : 1<e:=by dsimp [e,q];omega
  have qp : 1<q:=by dsimp [q];omega
  have pp : 0<p:=by have :=hp.1;omega
  have dp : 0<d:=Nat.mul_pos (by omega) (by omega)
  have exponent : D=p^((f+1)*r+(f+1)*(k+1)+b) := by
    dsimp only [D,B,q]
    rw [size,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
    rw [Nat.add_assoc]
  have Dp : 0<D:=exponent ▸ Nat.pow_pos pp
  have Bbound : q*p^b≤B:=by
    apply Nat.mul_le_mul_right
    rw [Nat.pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have Db : B≤D:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have qd : q*d≤D:=Nat.le_trans (Nat.mul_le_mul_left q small) (Nat.le_trans Bbound Db)
  have dlt : d<D:=Nat.lt_of_lt_of_le (by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right qp dp) qd
  have cs : c=e*(q*D)+d:=by
    dsimp only [c,d,D];rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add]
  have full : Weak.Eulerian A [e*D,c]:=by
    apply all (suffix q B r) _ _ (by simp)
    rw [suffix_snoc,List.append_assoc]
    rfl
  have tail : Weak.Eulerian A [c]:=all (suffix q B (r+1)) [c] rfl (by simp)
  rw [cs,exponent] at full
  rw [cs,exponent] at tail
  have bad:=double_perturbation A one hd hp size hq ((f+1)*r+(f+1)*(k+1)+b) d dp
    (exponent ▸ dlt) tail full
  change e*p^_≤q*d at bad
  rw [←exponent] at bad
  have strict : D<e*D:=by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right eqp Dp
  omega

end MZV.Thakur.FrobeniusDescent
