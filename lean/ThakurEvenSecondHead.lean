import ThakurRankHeadLaw
import ThakurEvenRankSymbol
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {K:Type u} [CutoffRing K] (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R:=ambientRing one hd

theorem even_second_head_law (A:Alphabet K) {f:Nat} (hp:PrimeBase 2) (size:A.elems.length=2^f) (hq:1<A.elems.length):
    SecondHeadLaw one hd A hq 2:=by
  apply second_head_law_of_rank one hd A hp size hq
  intro b eb
  let q:=A.elems.length
  have pa:0<b+1:=by omega
  have ch:=characteristic_of_prime_power A one hd hp size
  obtain ⟨ls,best⟩:=least_from_finite hp.1 pa (field_minimum A hp size hq) (has_admissible A hp.1 hq ch one hd (b+1) 2 pa)
  have len:=best.len
  cases ls with
  | nil=>simp at len
  | cons n tail=>
    cases tail with
    | nil=>simp at len
    | cons m rest=>
      have zr:rest=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
      subst rest
      let pk:=[n,m]
      let I:=b+pk.sum+1
      let M:=I/q^2
      let v:=degreeOrder A one hd (b+1) 2-(2*(b+1)+gamma q 2)
      let h:=ellDegree q 2*(b+1)-degreeOrder A one hd (b+1) 2
      obtain ⟨div,nz,tr⟩:=even_rank_symbol A hp size one hd hq (by decide:0<2) b best
      have ids:I=b+1+m+n:=by simp [I,pk];omega
      have order:=unique_order (degreeOrder_spec A one hd pa 2) (order_from_least A hp.1 hq ch one hd pa best)
      have vd: q^2*M=I:=Nat.mul_div_cancel' div
      obtain ⟨⟨_,dn⟩,_,⟨⟨_,dm⟩,_,_⟩⟩:=best.good
      have sc:FractionOrder hd (xpower one hd h) (h:Int):=⟨X h,1,seriesOne one,h,0,(mono_initial one h).ord,one_order one,rfl,by omega⟩
      have he:ellDegree q 2*(b+1)=degreeOrder A one hd (b+1) 2+h:=(layer_normalization one hd A hp size hq (by decide) b).2.1
      have sign:(h:Int)= -((degreeOrder A one hd (b+1) 2:Int)-(ellDegree q 2*(b+1):Nat)):=by omega
      refine ⟨⟨m,n,M,chartLayerPoly K q 2 b v,xpower one hd h,?_,vd.trans ids,Nat.dvd_add (Nat.dvd_add eb dm) dn,sign ▸ sc,
        actual_layer_poly one hd A hp size hq (by decide) b,nz,tr⟩⟩
      simp only [offsetCost,Nat.zero_add,Nat.one_mul,Nat.add_zero] at order
      omega
end MZV.ThakurGauss
