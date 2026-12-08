import ThakurLargerReduction

namespace MZV.Thakur.FrobeniusDescent
open Carlitz Carlitz.Analytic CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts

/-- The two-node problem left by a shortest hidden word in characteristic p. -/
def PositivePrefixDouble {K : Type u} [CutoffRing K] (A : Alphabet K) (p : Nat) : Prop :=
  ∃ (P : Word) (b k delta : Nat),
    let q:=A.elems.length;let e:=q-1;let h:=p^b;let Q:=q^(k+1)*h
    0<P.sum ∧ 0<delta ∧ P.sum+e*delta<h ∧ e∣P.sum ∧ MixedDouble A P (Q-h) (e*(Q+delta))

theorem snoc_of_nonempty {E : Word} (ne : E≠[]) : ∃ I c,E=I++[c] := by
  induction E with
  | nil=>contradiction
  | cons a E ih=>
    by_cases z : E=[]
    · exact ⟨[],a,by simp [z]⟩
    · obtain ⟨I,c,split⟩:=ih z
      exact ⟨a::I,c,congrArg (List.cons a) split⟩

end MZV.Thakur.FrobeniusDescent

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz Carlitz.Analytic CutoffRing FieldMoments FiniteFieldAverage Joint WordCuts
open Thakur.FrobeniusDescent
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p)
    (size : C.A.elems.length=p^(f+1)) (h : C.Direct) (sp : C.SmallSpan)
    (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)

include h sp zr lr

theorem mzv_hidden_double (hq : 2<C.A.elems.length) {W : Word} (pos : Positive W) (ne : W≠[])
    (hid : (C.mzv hp size).hidden W) (bad : ¬Thakur.Weak.Eulerian C.A W) :
    PositivePrefixDouble C.A p := by
  let q:=C.A.elems.length
  let e:=q-1
  obtain ⟨P,a,E,pp,pt,minimal,fail,tail⟩:=shortest_failing_suffix pos ne bad hid
  have pn : P≠[]:=by
    intro z
    exact fail (C.mzv_local_coinvariant hp size h sp zr lr pt tail (by simpa [z] using minimal.1))
  have hv : 0<P.sum:=by
    cases P with
    | nil=>contradiction
    | cons b P=>have :=pp b (List.mem_cons_self ..);simp only [List.sum_cons];omega
  have en : E≠[]:=by
    intro z;subst E
    exact pn (C.shortest_singleton_empty hp size h sp zr lr pp (pt a (List.mem_cons_self ..)) minimal)
  have pe : Positive E:=fun x hx=>pt x (List.mem_cons_of_mem _ hx)
  have alld (U T : Word) (cut : E=U++T) : Thakur.Weak.Eulerian C.A T:=
    C.mzv_eulerian_suffix hp size h sp zr lr pe cut (tail en)
  obtain ⟨I,c,split⟩:=Thakur.FrobeniusDescent.snoc_of_nonempty en
  have ec:= (alld I [c] split).1
  change C.A.elems.length-1∣[c].sum at ec
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at ec
  obtain ⟨t,ct⟩:=ec
  rw [ct] at split
  subst E
  have shape:=C.mzv_shortest_shape hp size h sp zr lr hq
    (ThakurGauss.origin_endpoint C.one C.domain C.A hp size C.large) P I a t pp pt minimal (tail en)
  have all (a' : Nat) (E' : Word) (eq : (a::I)++[(p^(f+1)-1)*t]=a'::E')
      (U T : Word) (cut : E'=U++T) (_nz : T≠[]) : Thakur.Weak.Eulerian C.A T:=by
    rw [←size] at eq
    exact alld U T ((List.cons.inj eq).2.trans cut)
  rcases shape_alternative C.A C.one C.domain hp size hq shape hv all with eu|alt
  · exact False.elim (fail (by simpa only [←size,List.cons_append] using eu))
  obtain ⟨b,k,delta,di,bound,tt,word⟩:=alt
  rw [←size] at tt word bound
  have wi:=List.cons.inj word
  obtain ⟨head,rfl⟩:=wi
  let Q:=q^(k+1)*p^b
  change a=Q-p^b at head
  change t=Q+delta at tt
  subst a t
  have dv:=C.mzv_weak_divisibilities hp size h sp zr lr pp pt minimal tail
  have strict : P.sum+e*delta<p^b:=by
    have eqd : ¬e∣p^b:=by
      intro divides
      have gcd:=Carlitz.scale_coprime C.large size b
      have qq:=Nat.gcd_eq_left_iff_dvd.mpr divides
      change Nat.gcd e (p^b)=1 at gcd
      have : 1<e:=by dsimp [e,q];omega
      omega
    have ev : e∣P.sum+e*delta:=Nat.dvd_add dv.1 (Nat.dvd_mul_right ..)
    have le : P.sum+e*delta≤p^b:=bound
    exact Nat.lt_of_le_of_ne le (fun z=>eqd (z ▸ ev))
  refine ⟨P,b,k,delta,hv,di,strict,dv.1,pp,pt _ (List.mem_cons_self ..),?_,?_,?_,?_⟩
  · exact pe _ (List.mem_singleton_self _)
  · exact C.mzv_weak_prefix_periods hp size h sp zr lr pp pt minimal
  · exact tail en
  · exact C.mzv_weak_mixed_period hp size h sp zr lr pp pt minimal tail

end MZV.ValueAlgebra.Context
