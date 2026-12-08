import ThakurFamilyTerminals
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint CarlitzCanonical WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include one hd hp size hq

/-- If two tails of equal positive depth have equal staircase orders,
different p-power deficits distinguish the prefixed words whenever
the short head fits the smaller deficit (or its periodic digit window). -/
theorem equal_stair_digit_window {I J : Word} {a b g h : Nat} (hg : ∃i,g=p^i) (hh : ∃i,h=p^i) (less : g<h)
    (pa : 0<a) (room : (a-1)%h<g) (pair : b+g=a+h) (len : I.length=J.length) (pos : 0<I.length)
    (ev : minChainOrder (degreeOrder A one hd) I=minChainOrder (degreeOrder A one hd) J) (P : Word) :
    ¬Linked (zeta A) (P++a::I) (P++b::J) := by
  intro link
  let v:=degreeOrder A one hd
  have ds:=periodic_head_digits hp.1 hg hh less pa room pair
  have ord:=order_lt_of_digits one hd A hp size hq (field_minimum A hp size hq) pa (by omega:a<b) ds pos
  have comp : minChainOrder v (a::I)<minChainOrder v (b::J):=by
    change v a I.length+minChainOrder v I<v b J.length+minChainOrder v J
    rw [ev,←len];exact Nat.add_lt_add_right ord _
  have pre (u : Word) : minChainOrder v (u++a::I)<minChainOrder v (u++b::J) := by
    induction u with
    | nil=>exact comp
    | cons x u ih=>
      change v x (u++a::I).length+minChainOrder v (u++a::I)<v x (u++b::J).length+minChainOrder v (u++b::J)
      simpa only [List.length_append,List.length_cons,len] using Nat.add_lt_add_left ih (v x (u.length+(J.length+1)))
  have grow:=SheatsExchange.degree_growth A hp size hq one hd
  have oi:=zeta_order A one hd grow _ link.1 link.2.2.1
  have oj:=zeta_order A one hd grow _ link.2.1 link.2.2.2.1
  apply Nat.ne_of_lt (pre P)
  rcases link.2.2.2.2 with ⟨_,nz,eq⟩|⟨_,nz,eq⟩
  · exact order_eq_of_scaled hd nz oi oj eq
  · exact (order_eq_of_scaled hd nz oj oi eq).symm

theorem equal_stair_nonpositive {I J : Word} {a b g h V : Nat} (hg : ∃i,g=p^i) (hh : ∃i,h=p^i) (less : g<h)
    (pa : 0<a) (gv : g≤V) (hv : h≤V) (wi : I.sum=V-g) (wj : J.sum=V-h)
    (wt : a+I.sum=b+J.sum) (nonpos : a+I.sum≤V) (len : I.length=J.length) (pos : 0<I.length)
    (ev : minChainOrder (degreeOrder A one hd) I=minChainOrder (degreeOrder A one hd) J) (P : Word) :
    ¬Linked (zeta A) (P++a::I) (P++b::J) := by
  rw [wi,wj] at wt;rw [wi] at nonpos
  have sm : a-1<h:=by omega
  apply equal_stair_digit_window one hd A hp size hq hg hh less pa _ (by omega) len pos ev P
  rw [Nat.mod_eq_of_lt sm];omega

/-- The staircase of a double with first entry (q−1)D is (q−1)qD
whenever D is a p-power. The last entry is arbitrary and positive. -/
theorem special_double_stair {D c : Nat} (power : ∃i,D=p^i) (pc : 0<c) :
    minChainOrder (degreeOrder A one hd) [(q₀-1)*D,c]=(q₀-1)*(q₀*D) := by
  have pd : 0<D:=by obtain ⟨j,rfl⟩:=power;exact Nat.pow_pos (by have:=hp.1;omega)
  have lt : D<q₀*D:=by simpa using Nat.mul_lt_mul_of_pos_right hq pd
  have h:=canonical_order one hd A hp size hq power (show ∃n,q₀*D=q₀^n*D from ⟨1,by simp⟩) lt 1
  change degreeOrder A one hd ((q₀-1)*D) 1+(degreeOrder A one hd c 0+0)=_
  rw [degreeOrder_zero A one hd pc,Nat.zero_add,Nat.add_zero,Nat.sub_mul,Nat.one_mul,h,Nat.pow_one,Nat.sub_mul,Nat.one_mul]

end MZV.ThakurGauss

