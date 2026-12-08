import ThakurBinarySixthCoefficient
import ThakurBinaryQuarticEuler

namespace MZV.ThakurVisibility.BinaryPole.Quartic
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage BinaryPrime CarlitzCanonical CarlitzResidues
variable {K:Type u} [CutoffRing K]
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x+y):=⟨add_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x+y):=⟨add_comm⟩

abbrev Coin:=Nat×Nat

def expandCoin {T:Type v} [CutoffRing T] (u:Coin) (base:Nat→Series T) (i:Nat):Series T:=
  if h:0<u.1 ∧ u.1≤i then base i+X u.2*expandCoin u base (i-u.1) else base i
termination_by i
decreasing_by omega

def coeffs : List Coin→Nat→Series K
  | [],i=>if i=0 then 1 else 0
  | u::L,i=>expandCoin u (coeffs L) i

theorem higher (u:Coin) (L:List Coin) (i:Nat) (pu:0<u.1) (le:u.1≤i) :
    coeffs (K:=K) (u::L) i=coeffs L i+X u.2*coeffs (u::L) (i-u.1):=by
  change expandCoin _ _ i=_;rw [expandCoin,dif_pos ⟨pu,le⟩];rfl

theorem lowerC (u:Coin) (L:List Coin) (i:Nat) (lo:i<u.1) :
    coeffs (K:=K) (u::L) i=coeffs L i:=by
  change expandCoin _ _ i=_;rw [expandCoin,dif_neg (by omega)]

def denominator : List Coin→Series (Series K)
  | []=>1
  | u::L=>bin (X u.2) u.1*denominator L

def Valid (L:List Coin):Prop:=∀u∈L,0<u.1

theorem coeffs_reciprocal (ch:(1:K)+1=0) (L:List Coin) (h:Valid L):
    denominator (K:=K) L*⟨coeffs L⟩=1:=by
  induction L with
  | nil=>rw [denominator,one_mul];rfl
  | cons u L ih=>
    have pu:=h u (by simp);have hh:Valid L:=fun i hi=>h i (by simp [hi])
    have chs:(1:Series K)+1=0:=by change CarlitzSubspace.constants.cast 1+CarlitzSubspace.constants.cast 1=(0:Series K);rw [←CarlitzSubspace.constants.add,ch,CarlitzSubspace.constants.zero]
    have e:bin (X u.2) u.1*(⟨coeffs (u::L)⟩:Series (Series K))=⟨coeffs L⟩:=by
      apply Series.ext;funext i;rw [bin_coeff]
      change coeffs (u::L) i+(if u.1≤i then X u.2*coeffs (u::L) (i-u.1) else 0)=coeffs L i
      by_cases le:u.1≤i
      · rw [if_pos le,higher u L i pu le,add_assoc,twice chs,add_zero]
      · rw [if_neg le,add_zero,lowerC u L i (by omega)]
    rw [denominator,show (bin (X u.2) u.1*denominator L)*(⟨coeffs (u::L)⟩:Series (Series K))=
      denominator L*(bin (X u.2) u.1*⟨coeffs (u::L)⟩) by ac_rfl,e,ih hh]

def mirror (b:Nat) (L:List Coin):=L.map (fun u=>(u.1,b*u.1-u.2))
def Upper (b:Nat) (L:List Coin):Prop:=∀u∈L,u.2≤b*u.1

theorem x_bound (t n:Nat) (S:Series K) (bd:Bounded S n):Bounded (X t*S) (t+n):=bounded_mul (bounded_X t) bd

theorem coeffs_bound (b:Nat) (L:List Coin) (valid:Valid L) (cap:Upper b L) (i:Nat):
    Bounded (coeffs (K:=K) L i) (b*i):=by
  induction L generalizing i with
  | nil=>by_cases eq:i=0
         · subst i;exact bounded_X 0
         · rw [coeffs,if_neg eq];intro _ _;rfl
  | cons u L ih=>
    have up:=valid u (by simp);have wt:=cap u (by simp)
    have f(j:Nat):=ih (fun t ht=>valid t (by simp [ht])) (fun t ht=>cap t (by simp [ht])) j
    induction i using Nat.strongRecOn with
    | ind i leg=>
      by_cases le:u.1≤i
      · rw [higher u L i up le];apply bounded_add (f i)
        intro j hj;apply x_bound _ _ _ (leg _ (by omega))
        have p: b*u.1+b*(i-u.1)=b*i:=by rw [←Nat.mul_add,Nat.add_sub_cancel' le]
        omega
      · rw [lowerC _ _ _ (by omega)];exact f i

theorem rev_X {a b t:Nat} (cap:t≤a) (S:Series K) (bs:Bounded S b):
    reverseAt (a+b) (X t*S)=X (a-t)*reverseAt b S:=by
  apply Series.ext;funext j;rw [Xcoeff]
  change (if j≤a+b then (X t*S).coeff (a+b-j) else 0)=if a-t≤j then (if j-(a-t)≤b then S.coeff (b-(j-(a-t))) else 0) else 0
  by_cases hi:j≤a+b
  · rw [if_pos hi,Xcoeff]
    by_cases lo:a-t≤j
    · rw [if_pos lo];by_cases lef:t≤a+b-j
      · rw [if_pos lef,if_pos (by omega),show a+b-j-t=b-(j-(a-t)) by omega]
      · rw [if_neg lef,if_neg (by omega)]
    · rw [if_neg lo,if_pos (by omega),bs _ (by omega)]
  · rw [if_neg hi,if_pos (by omega),if_neg (by omega)]

private theorem rev_add (m:Nat) (A B:Series K):reverseAt m (A+B)=reverseAt m A+reverseAt m B:=by
  apply Series.ext;funext i
  change (if i≤m then _+_ else 0)=(if i≤m then _ else 0)+(if i≤m then _ else 0)
  split <;> simp [add_zero]

theorem mirror_coeffs (b:Nat) (L:List Coin) (valid:Valid L) (cap:Upper b L) (i:Nat):
    reverseAt (b*i) (coeffs (K:=K) L i)=coeffs (mirror b L) i:=by
  induction L generalizing i with
  | nil=>
    by_cases e:i=0
    · subst i;apply Series.ext;funext j;cases j <;> simp [mirror,coeffs,reverseAt];rfl
    · simp only [mirror,List.map_nil,coeffs,if_neg e];apply Series.ext;funext j
      change (if j≤b*i then (0:K) else 0)=0;simp
  | cons u L ih=>
    let v:Coin:=(u.1,b*u.1-u.2)
    have up:=valid u (by simp);have wt:=cap u (by simp)
    have f(j:Nat):=ih (fun t ht=>valid t (by simp [ht])) (fun t ht=>cap t (by simp [ht])) j
    change reverseAt (b*i) (coeffs (u::L) i)=coeffs (v::mirror b L) i
    induction i using Nat.strongRecOn with
    | ind i leg=>
      by_cases le:u.1≤i
      · rw [higher u L i up le,higher v (mirror b L) i up le,rev_add,f]
        apply congrArg (_+·)
        have sum:b*u.1+b*(i-u.1)=b*i:=by rw [←Nat.mul_add,Nat.add_sub_cancel' le]
        have r:=rev_X (K:=K) (a:=b*u.1) (b:=b*(i-u.1)) wt _ (coeffs_bound b (u::L) valid cap (i-u.1))
        rw [sum,leg _ (by omega)] at r;exact r
      · rw [lowerC u L i (by omega),lowerC v (mirror b L) i (by change i<u.1;omega),f]

end MZV.ThakurVisibility.BinaryPole.Quartic
