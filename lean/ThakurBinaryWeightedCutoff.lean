import ThakurBinaryWeightedSeries
namespace MZV.ThakurVisibility.BinaryPole.Quartic
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage BinaryPrime CarlitzCanonical
variable {K:Type u} [CutoffRing K]
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x+y):=⟨add_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x+y):=⟨add_comm⟩

def Lower (b:Nat) (L:List Coin):Prop:=∀u∈L,b*u.1≤u.2

def pref (L:List Coin) (n:Nat):Series K:=degreeSum (coeffs L) n

theorem coeffs_order (b:Nat) (L:List Coin) (v:Valid L) (low:Lower b L) (i j:Nat) (lt:j<b*i) :
    (coeffs (K:=K) L i).coeff j=0:=by
  induction L generalizing i j with
  | nil=>rw [coeffs,if_neg (by intro z;rw [z,Nat.mul_zero] at lt;omega)];rfl
  | cons u L ih=>
    have up:=v u (by simp);have cost:=low u (by simp)
    have f(i j:Nat) (lt:j<b*i):=(ih (fun t ht=>v t (by simp [ht])) (fun t ht=>low t (by simp [ht])) i j lt)
    induction i using Nat.strongRecOn generalizing j with
    | ind i leg=>
      by_cases le:u.1≤i
      · rw [higher u L i up le]
        change (coeffs (K:=K) L i).coeff j+(X u.2*coeffs (K:=K) (u::L) (i-u.1)).coeff j=0
        rw [f i j lt,zero_add,Xcoeff]
        split
        · apply leg (i-u.1) (by omega)
          have p:b*u.1+b*(i-u.1)=b*i:=by rw [←Nat.mul_add,Nat.add_sub_cancel' le]
          omega
        · rfl
      · rw [lowerC u L i (by omega),f i j lt]

theorem pref_coin (u:Coin) (up:0<u.1) (L:List Coin) (n:Nat):
    pref (K:=K) (u::L) n=pref L n+X u.2*pref (u::L) (n-u.1):=by
  induction n with
  | zero=>rw [Nat.zero_sub];change (0:Series K)=0+X u.2*0;rw [mul_zero,add_zero]
  | succ n ih=>
    change pref (u::L) n+coeffs (u::L) n=(pref L n+coeffs L n)+X u.2*pref (u::L) (n+1-u.1)
    by_cases le:u.1≤n
    · rw [ih,higher u L n up le,show n+1-u.1=(n-u.1)+1 by omega]
      change (_+_)+(_+_)=(pref L n+coeffs L n)+X u.2*(pref (u::L) (n-u.1)+coeffs (u::L) (n-u.1))
      rw [mul_add];ac_rfl
    · rw [ih,lowerC u L n (by omega),show n+1-u.1=0 by omega,show n-u.1=0 by omega]
      change (_+X _*0)+_=(_+_)+X _*0;rw [mul_zero,add_zero,add_zero]

theorem pref_stable (b:Nat) (L:List Coin) (v:Valid L) (low:Lower b L) (N n j:Nat)
    (le:N≤n) (lo:j<b*N): (pref (K:=K) L n).coeff j=(pref L N).coeff j:=by
  induction n with
  | zero=>
    have z:N=0:=by omega
    subst N;rfl
  | succ n ih=>
    by_cases lt:N≤n
    · change _+(coeffs L n).coeff j=_
      rw [coeffs_order b L v low n j (by have:=Nat.mul_le_mul_left b lt;omega),add_zero]
      apply ih lt
    · have z:n+1=N:=by omega
      rw [z]

def along : List Coin→Series K
  | []=>1
  | u::L=>B u.2*along L

theorem clear_prefix (ch:(1:K)+1=0) (b:Nat) (L:List Coin) (v:Valid L) (low:Lower b L) (n:Nat) (np:0<n):
    Low (b*n) (along (K:=K) L*pref L n) 1:=by
  have twiceK (x:K):x+x=0:=twice ch x
  induction L with
  | nil=>
    have h (r:Nat):pref (K:=K) [] (r+1)=1:=by
      induction r with
      | zero=>change 0+(if 0=0 then 1 else 0)=_;rw [if_pos rfl,zero_add]
      | succ r ih=>change pref [] (r+1)+(if r+1=0 then 1 else 0)=_;rw [ih,if_neg (by omega),add_zero]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
    rw [along,h,one_mul];exact Low.refl _ _
  | cons u L ih=>
    let L':=u::L
    have up:=v u (by simp);have cost:=low u (by simp)
    have clos:Low (b*n) (B u.2*pref (K:=K) L' n) (pref L n):=by
      intro j lt
      have off:(X u.2*pref (K:=K) L' n).coeff j=(X u.2*pref (K:=K) L' (n-u.1)).coeff j:=by
        rw [Xcoeff,Xcoeff];split
        · apply pref_stable b L' v low _ _ _ (by omega)
          by_cases le:u.1≤n
          · have p:b*u.1+b*(n-u.1)=b*n:=by rw [←Nat.mul_add,Nat.add_sub_cancel' le]
            omega
          · have p:=Nat.mul_le_mul_left b (show n≤u.1 by omega);omega
        · rfl
      rw [B,add_mul,one_mul]
      change (pref (K:=K) L' n).coeff j+(X u.2*pref (K:=K) L' n).coeff j=(pref (K:=K) L n).coeff j
      rw [off,show pref (K:=K) L' n=pref L n+X u.2*pref L' (n-u.1) from pref_coin u up L n]
      change ((pref L n).coeff j+_)+_=(pref L n).coeff j
      rw [add_assoc,twiceK,add_zero]
    have h:=(Low.refl (along L) (b*n)).mul clos
    rw [along,show B u.2*along L*pref (K:=K) (u::L) n=along L*(B u.2*pref L' n) by ac_rfl]
    exact h.trans (ih (fun x hx=>v x (by simp [hx])) (fun x hx=>low x (by simp [hx])))

end MZV.ThakurVisibility.BinaryPole.Quartic
