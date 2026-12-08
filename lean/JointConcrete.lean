import CarlitzMomentSeries
import CarlitzAnalytic
import PrimeSuffix

namespace MZV.Joint
open Thakur CutoffRing WordCuts FieldMoments Carlitz
variable {K : Type u} [CutoffRing K]

private theorem unit_scale (F : Series K) : scale 1 F=F := by
  apply Series.ext; funext n
  change 1*F.coeff n=F.coeff n
  rw [mul_comm,mul_one]

/-- A single proof gives both biconditionals for words with matching degree
factors and a common upper bound on their letters. The depths are arbitrary. -/
theorem joint_bounded_pure (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a b H : Nat} (I J : Word) (pi : Positive (a::I)) (pj : Positive (b::J))
    (ti : ∀ s∈a::I, PureWeight p A.elems.length s) (tj : ∀ s∈b::J, PureWeight p A.elems.length s)
    (bi : ∀ s∈a::I, s≤H) (bj : ∀ s∈b::J, s≤H) (bound : H≤(A.elems.length-1)*min a b)
    (c : K) (hc : c≠0) :
    (zeta A (a::I)=scale c (zeta A (b::J)) ↔ a::I=b::J ∧ c=1) ∧
    (li (K:=K) A.elems.length (a::I)=scale c (li A.elems.length (b::J)) ↔ a::I=b::J ∧ c=1) := by
  rw [CarlitzSubspace.pure_word_values A hOne hd hp size hq _ ti,
    CarlitzSubspace.pure_word_values A hOne hd hp size hq _ tj]
  have main : li (K:=K) A.elems.length (a::I)=scale c (li A.elems.length (b::J)) ↔
      a::I=b::J ∧ c=1 := by
    constructor
    · exact Analytic.bounded_letter_separation hq hOne hd I J pi pj bi bj bound hc
    · rintro ⟨eq,rfl⟩
      rw [eq,unit_scale]
  exact ⟨main,main⟩

private theorem prime_part {p s : Nat} (hp : 1<p) (hs : 0<s) :
    ∃ j b, 0<b ∧ b≤s ∧ ¬p∣b ∧ s=p^j*b := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : p∣s
    · obtain ⟨t,et⟩ := h
      have pt : 0<t := by
        by_cases z : t=0
        · simp_all
        · omega
      have lt : t<s := by rw [et]; simpa using Nat.mul_lt_mul_of_pos_right hp pt
      obtain ⟨j,b,hb,bs,nd,eq⟩ := ih t lt pt
      exact ⟨j+1,b,hb,by omega,nd,by rw [et,eq,Nat.pow_succ',Nat.mul_assoc]⟩
    · exact ⟨0,s,hs,Nat.le_refl _,h,by simp⟩

/-- In particular the two unconditional separation theorems hold simultaneously
at every depth on the alphabet 1,…,q−1. No degree-growth or coaction premise. -/
theorem joint_small_letters (A : Alphabet K) {p f : Nat} (hp : PrimeBase p)
    (size : A.elems.length=p^f) (hq : 1<A.elems.length) (hOne : (1:K)≠0) (hd : DomainLaw K)
    {a b : Nat} (I J : Word) (pi : Positive (a::I)) (pj : Positive (b::J))
    (bi : ∀ s∈a::I, s<A.elems.length) (bj : ∀ s∈b::J, s<A.elems.length)
    (c : K) (hc : c≠0) :
    (zeta A (a::I)=scale c (zeta A (b::J)) ↔ a::I=b::J ∧ c=1) ∧
    (li (K:=K) A.elems.length (a::I)=scale c (li A.elems.length (b::J)) ↔ a::I=b::J ∧ c=1) := by
  have pure (s : Nat) (hs : 0<s) (lt : s<A.elems.length) : PureWeight p A.elems.length s := by
    obtain ⟨j,b,hb,bs,nd,eq⟩ := prime_part hp.1 hs
    exact ⟨j,b,hb,by omega,nd,eq⟩
  apply joint_bounded_pure A hp size hq hOne hd (H:=A.elems.length-1) I J pi pj
    (fun s hs => pure s (pi s hs) (bi s hs)) (fun s hs => pure s (pj s hs) (bj s hs))
    (fun s hs => by have := bi s hs; omega) (fun s hs => by have := bj s hs; omega) _ c hc
  exact Nat.le_mul_of_pos_right _ (Nat.lt_min.mpr ⟨pi a (by simp),pj b (by simp)⟩)

end MZV.Joint
