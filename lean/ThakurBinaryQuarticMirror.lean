import ThakurBinaryWeightedCutoff
import ThakurBinaryQuarticQuotient
namespace MZV.ThakurVisibility.BinaryPole.Quartic
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage BinaryPrime CarlitzCanonical CarlitzResidues
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} [CutoffRing K]
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x+y):=⟨add_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x+y):=⟨add_comm⟩

def powers : Nat→List Coin
  | 0=>[]
  | l+1=>(2^l,1)::powers l
def Hlist (l:Nat):List Coin:=(1,2)::powers l
def full (l:Nat):List Coin:=(1,8)::(1,4)::Hlist l
def Fstar (n:Nat) (K:Type u) [CutoffRing K]:Series K:=
  reverseAt (8*(2^n-1)) (quarticTest (Polynomial.Z:Poly K) (2^n)).val

private theorem plist (l:Nat) : Valid (powers l) ∧ Upper 2 (powers l):=by
  induction l with
  | zero=>exact ⟨by intro u h;simp [powers] at h,by intro u h;simp [powers] at h⟩
  | succ l ih=>
    have p:0<2^l:=Nat.pow_pos (by decide)
    constructor <;> intro u h <;> rcases List.mem_cons.mp h with rfl|h
    · exact p
    · exact ih.1 _ h
    · change 1≤2*2^l;omega
    · exact ih.2 _ h

theorem H_caps (l:Nat):Valid (Hlist l) ∧ Upper 2 (Hlist l):=by
  constructor <;> intro u h <;> rcases List.mem_cons.mp h with rfl|h
  · decide
  · exact (plist l).1 _ h
  · decide
  · exact (plist l).2 _ h

private theorem full_caps (l:Nat):Valid (full l) ∧ Upper 8 (full l):=by
  constructor <;> intro u h <;> rcases List.mem_cons.mp h with rfl|h <;> try decide
  · rcases List.mem_cons.mp h with rfl|h
    · decide
    · exact (H_caps l).1 _ h
  · rcases List.mem_cons.mp h with rfl|h
    · decide
    · have z:=(H_caps l).2 _ h;omega

theorem full_den (l:Nat):denominator (K:=K) (full l)=quarticFullDenominator (X 1) l:=by
  have eq (r:Nat):denominator (K:=K) (powers r)=eulerProduct (X 1) 0 r:=by
    induction r with
    | zero=>rfl
    | succ r ih=>change bin (X 1) (2^r)*denominator (powers r)=bin (X 1) (2^(0+r))*eulerProduct (X 1) 0 r;rw [Nat.zero_add,ih]
  change bin (X 8) 1*(bin (X 4) 1*(bin (X 2) 1*denominator (powers l)))=_
  rw [eq,quarticFullDenominator,quarticDenominator]
  simp only [show ∀j,powK (X (K:=K) 1) j=X j from fun j=>by change powK (CarlitzSubspace.X 1) j=_;rw [CarlitzSubspace.Xpow,Nat.one_mul];rfl,
    show powK (X (K:=K) 2) 2=X 4 by exact CarlitzSubspace.Xpow 2 2]

theorem reversed_test (ch:(1:K)+1=0) (l:Nat):
    Fstar l K=coeffs (mirror 8 (full l)) (2^l-1):=by
  have cs:(1:Series K)+1=0:=by change CarlitzSubspace.constants.cast 1+CarlitzSubspace.constants.cast 1=(0:Series K);rw [←CarlitzSubspace.constants.add,ch,CarlitzSubspace.constants.zero]
  let D:=quarticFullDenominator (X (K:=K) 1) l
  have dd:D.coeff 0=1:=by dsimp only [D,quarticFullDenominator];rw [mul_constant,bin_zero _ (by decide),quartic_denominator_one,one_mul]
  have e:unitInverse D=⟨coeffs (K:=K) (full l)⟩:=by
    apply cancel_unit dd;rw [unit_inverse dd];dsimp only [D];rw [←full_den,coeffs_reciprocal ch _ (full_caps l).1]
  have v:=map_quartic_test (Polynomial.incl (R:=K)) Polynomial.Z (2^l)
  change (quarticTest (Polynomial.Z:Poly K) (2^l)).val=quarticTest (X 1) (2^l) at v
  rw [quartic_test_reciprocal cs] at v
  change _=(unitInverse D).coeff _ at v;rw [e] at v
  rw [Fstar,v,mirror_coeffs _ _ (full_caps l).1 (full_caps l).2]

private def shear (a:Nat) (L:List Coin):=L.map (fun u=>(u.1,a*u.1+u.2))

private theorem shear_coeff (a:Nat) (L:List Coin) (v:Valid L) (i:Nat):
    coeffs (K:=K) (shear a L) i=X (a*i)*coeffs L i:=by
  induction L generalizing i with
  | nil=>by_cases z:i=0
         · subst i;simp only [shear,List.map_nil,coeffs,if_pos rfl,if_true,Nat.mul_zero,mul_one];rfl
         · simp only [shear,List.map_nil,coeffs,if_neg z,mul_zero]
  | cons u L ih=>
    let u':Coin:=(u.1,a*u.1+u.2)
    have pu:=v u (by simp)
    have ff(j:Nat):=ih (fun s hs=>v s (by simp [hs])) j
    change coeffs (u'::shear a L) i=_
    induction i using Nat.strongRecOn with
    | ind i leg=>
      by_cases le:u.1≤i
      · rw [higher u' _ i pu le,higher u L i pu le,ff,leg _ (by change i-u.1<i;omega),mul_add]
        apply congrArg (X (a*i)*coeffs L i+·)
        change X (a*u.1+u.2)*(X (a*(i-u.1))*coeffs (u::L) (i-u.1))=_
        rw [←mul_assoc,←X_add,←mul_assoc,←X_add]
        congr 2
        have sum:a*u.1+a*(i-u.1)=a*i:=by rw [←Nat.mul_add,Nat.add_sub_cancel' le]
        omega
      · rw [lowerC u' _ i (by change i<u.1;omega),lowerC u L i (by omega),ff]

private theorem head_sums (L:List Coin) (i:Nat) : coeffs (K:=K) ((1,0)::L) i=pref L (i+1):=by
  induction i with
  | zero=>rw [lowerC (1,0) L 0 (by decide)];change coeffs L 0=0+coeffs L 0;rw [zero_add]
  | succ i ih=>
    rw [higher (1,0) L (i+1) (by decide) (by change 1≤i+1;omega)]
    change coeffs L (i+1)+1*coeffs ((1,0)::L) i=pref L (i+1)+coeffs L (i+1)
    rw [one_mul,ih,add_comm]

private theorem four_shift (l:Nat):mirror 8 (Hlist l)=shear 4 (mirror 4 (Hlist l)):=by
  dsimp only [mirror,shear];rw [List.map_map];apply List.map_congr_left
  intro u h;have lo:=(H_caps l).2 u h
  change (u.1,8*u.1-u.2)=(u.1,4*u.1+(4*u.1-u.2))
  congr 1;omega

theorem mirror_valid (b:Nat) (L:List Coin) (v:Valid L):Valid (mirror b L):=by
  intro u h;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h;exact v w hw

theorem scale_partial (ch:(1:K)+1=0) (l m:Nat) (mp:0<m):
    B 4*coeffs (K:=K) (mirror 8 (full l)) (m-1)=
      pref (mirror 8 (Hlist l)) m+X (4*m)*pref (mirror 4 (Hlist l)) m:=by
  let J:=mirror 8 (Hlist l)
  let U:=mirror 4 (Hlist l)
  let G:List Coin:=(1,4)::J
  have form:mirror 8 (full l)=(1,0)::G:=rfl
  have relation:G=shear 4 ((1,0)::U):=by
    change (1,4)::mirror 8 (Hlist l)=(1,4)::shear 4 (mirror 4 (Hlist l))
    rw [four_shift]
  have v:Valid ((1,0)::U):=by
    intro t h;rcases List.mem_cons.mp h with rfl|h
    · decide
    · exact mirror_valid 4 _ (H_caps l).1 t h
  have last:coeffs (K:=K) G (m-1)=X (4*(m-1))*pref U m:=by
    rw [relation,shear_coeff 4 _ v,head_sums,Nat.sub_add_cancel mp]
  rw [form,head_sums,Nat.sub_add_cancel mp]
  have p:=pref_coin (K:=K) (1,4) (by decide) J m
  change pref G m=pref J m+X 4*pref G (m-1) at p
  have s:pref (K:=K) G m=pref G (m-1)+coeffs G (m-1):=by
    conv=>lhs;rw [←Nat.sub_add_cancel mp]
    rfl
  have cs:(1:Series K)+1=0:=by change CarlitzSubspace.constants.cast 1+CarlitzSubspace.constants.cast 1=(0:Series K);rw [←CarlitzSubspace.constants.add,ch,CarlitzSubspace.constants.zero]
  calc
    _ = (pref J m+X 4*pref G (m-1)) + X 4*(pref G (m-1)+coeffs G (m-1)) := by
      change (1+X 4)*pref G m=_;rw [add_mul,one_mul]
      exact (congrArg (·+X 4*pref G m) p).trans (congrArg ((pref J m+X 4*pref G (m-1))+·) (congrArg (X 4*·) s))
    _ = pref J m+X 4*coeffs G (m-1):=by
      rw [mul_add,add_assoc,←add_assoc (X 4*pref G (m-1)),twice cs,zero_add]
    _ = _ := by rw [last,←mul_assoc,←X_add,show 4+4*(m-1)=4*m by omega]

def vprod (s : Nat):Nat→Series K
  | 0=>1
  | l+1=>B (2^(s+l)-1)*vprod s l

def finiteDen8 (l:Nat):Series K:=B 6*vprod 3 l
def finiteDen4 (l:Nat):Series K:=B 2*vprod 2 l

end MZV.ThakurVisibility.BinaryPole.Quartic
