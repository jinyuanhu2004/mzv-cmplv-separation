import ThakurBinarySingletonMinima

namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments WordCuts Packets

theorem after_join (a r j : Nat) : after a (r+j)=after (after a r) j := by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [show r+(j+1)=(r+j)+1 by omega,after_succ,ih,after_succ]

theorem cost_join (a r j : Nat) : cost a (r+j)=cost a r+cost (after a r) j := by
  induction j with
  | zero=>simp [cost]
  | succ j ih=>
    change cost a (r+j)+after a (r+(j+1))=cost a r+(cost (after a r) j+after (after a r) (j+1))
    rw [ih,after_join,Nat.add_assoc]

/-- Sum of successive partial sums of the listed increasing binary units. -/
def rise (es : List Nat) : Nat := (List.range es.length).foldl (fun a n=>a+raw 2 (es.take (n+1))) 0

private theorem take_snoc {α : Type} (es : List α) (a : α) {j : Nat} (small : j≤es.length) :
    (es++[a]).take j=es.take j := by
  exact List.take_append_of_le_length small

theorem rise_snoc (es : List Nat) (b : Nat) : rise (es++[b])=rise es+raw 2 (es++[b]) := by
  have compare (n : Nat) (hn:n≤es.length) :
      (List.range n).foldl (fun a j=>a+raw 2 ((es++[b]).take (j+1))) 0=
      (List.range n).foldl (fun a j=>a+raw 2 (es.take (j+1))) 0:= by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [List.range_succ,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_cons,List.foldl_nil,
                     take_snoc _ _ hn,ih (by omega)]
  unfold rise;rw [List.length_append,show [b].length=1 from rfl,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
    compare es.length (Nat.le_refl _),show es.length+1=(es++[b]).length by simp,List.take_length]

@[elab_as_elim] theorem snocInduction {α : Type} {motive : List α→Prop} (nil : motive [])
    (snoc : ∀xs a,motive xs→motive (xs++[a])) (xs : List α) : motive xs:=by
  have h (ys : List α) : motive ys.reverse:=by
    induction ys with
    | nil=>exact nil
    | cons a ys ih=>rw [List.reverse_cons];exact snoc _ a ih
  simpa using h xs.reverse

theorem rise_bounds (es : List Nat) (sort : es.Pairwise (·<·)) (ne : es≠[]) :
    raw 2 es≤rise es ∧ rise es<2*raw 2 es := by
  induction es using snocInduction with
  | nil=>exact False.elim (ne rfl)
  | snoc es b ih=>
    obtain ⟨ls,_,lo⟩:=List.pairwise_append.mp sort
    have rawlt (xs : List Nat) (m : Nat) (sx:xs.Pairwise (·<·)) (lb:∀k∈xs,k<m) : raw 2 xs<2^m:=by
      induction xs using snocInduction generalizing m with
      | nil=>exact Nat.pow_pos (by decide)
      | snoc xs j ih=>
        obtain ⟨ss,_,sr⟩:=List.pairwise_append.mp sx
        have c:=ih j ss (fun x hx=>sr x hx j (List.mem_singleton_self _))
        have jm:=lb j (List.mem_append_right _ (List.mem_singleton_self _))
        have b:=Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤m by omega)
        rw [Nat.pow_succ] at b
        rw [raw_join];change raw 2 xs+(2^j+0)<2^m;omega
    have thick:=rawlt es b ls (fun x hx=>lo x hx b (List.mem_singleton_self _))
    rw [rise_snoc,raw_join];change raw 2 es+(2^b+0)≤rise es+(raw 2 es+(2^b+0)) ∧ _
    constructor
    · omega
    · by_cases ez:es=[]
      · subst es;change 0+(0+(2^b+0))<2*(0+(2^b+0));have:=Nat.pow_pos (by decide : 0<2) (n:=b);omega
      · have cb:=(ih ls ez).2;change rise es+(raw 2 es+(2^b+0))<2*(raw 2 es+(2^b+0));omega

theorem rise_one {es : List Nat} (len : es.length=1) : rise es=raw 2 es := by
  cases es with
  | nil=>simp at len
  | cons a es=>cases es with
    | nil=>change 0+(2^a+0)=2^a+0;omega
    | cons b t=>simp at len

private theorem cost_budget {T a : Nat} (pa : 0<a) (es : List Nat) (sort : es.Pairwise (·<·))
    (total : a+raw 2 es=T) (div : ∀i∈es,2^(i+1)∣T) :
    cost a es.length=es.length*a+rise es ∧ after a es.length=T := by
  have step:=after_take_multiple pa es sort total div
  have finite (n : Nat) (len:n≤es.length) : cost a n=n*a+
      (List.range n).foldl (fun x j=>x+raw 2 (es.take (j+1))) 0 := by
    induction n with
    | zero=>simp [cost]
    | succ n ih=>rw [cost,ih (by omega),step (n+1) len,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.succ_mul];omega
  exact ⟨finite _ (Nat.le_refl _),by rw [step _ (Nat.le_refl _),List.take_length,total]⟩

private theorem dyadic_chain (i j : Nat) :
    after (2^i) j=2^(i+j) ∧ cost (2^i) j+2*2^i=2*2^(i+j) := by
  induction j with
  | zero=>simp [after,cost]
  | succ j ih=>
    have a:after (2^i) (j+1)=2^(i+(j+1)):=by rw [after_succ,ih.1,next_dyadic];simp [Nat.add_assoc]
    refine ⟨a,?_⟩;rw [cost,a,show i+(j+1)=(i+j)+1 by omega,Nat.pow_succ];omega

private theorem upper_slope {i n : Nat} (big : i<n) : next (2^n+2^i)=2^n+2^(i+1) := by
  obtain ⟨z,e⟩:=Nat.pow_dvd_pow 2 (show i+1≤n by omega)
  rw [Nat.pow_succ,Nat.mul_assoc] at e
  have eq:2^n+2^i=2^i*(2*z+1):=by rw [Nat.mul_add,Nat.mul_one,e]
  have pos:0<2^n+2^i:=Nat.add_pos_left (Nat.pow_pos (by decide)) _
  rw [next,low_exp_eq pos (by omega : ¬2∣2*z+1) eq,Nat.pow_succ];omega

private theorem upper_chain {i n : Nat} (j : Nat) (endp : i+j≤n) :
    after (2^n+2^i) j=2^n+2^(i+j) ∧
      cost (2^n+2^i) j+2*2^i=j*2^n+2*2^(i+j) := by
  induction j with
  | zero=>simp [after,cost]
  | succ j ih=>
    obtain ⟨a,c⟩:=ih (by omega)
    have st:after (2^n+2^i) (j+1)=2^n+2^(i+(j+1)):=by rw [after_succ,a,upper_slope (by omega),Nat.add_assoc]
    refine ⟨st,?_⟩;change cost (2^n+2^i) j+after (2^n+2^i) (j+1)+2*2^i=(j+1)*2^n+2*2^(i+(j+1))
    rw [st,show i+(j+1)=(i+j)+1 by omega,Nat.pow_succ 2 (i+j),Nat.succ_mul j (2^n)];omega

/-- The actual orders at the two finite-place minima in terms of the exact
binary digit sets below the two initial dyadic bounds. -/
theorem budget_profiles {p e i n : Nat} (pp : 0<p) (ep : 0<e) (less : i<n) (pl : p<2^i) (el : e<2^i)
    (xs ds : List Nat) (xsort : xs.Pairwise (·<·)) (dsort : ds.Pairwise (·<·))
    (xsum : raw 2 xs=2^i-p) (dsum : raw 2 ds=2^i-e)
    (xlo : ∀j∈xs,j<i) (dlo : ∀j∈ds,j<i) :
    let h:=2^i;let N:=2^n;let c:=N+e;let k:=n-i
    let s:=xs.length+k;let r:=ds.length+(k-1)
    after p s=N ∧ 2*after c r=3*N ∧
      cost p s+2*h=xs.length*p+rise xs+2*N ∧
      cost c r+2*h=ds.length*c+rise ds+k*N := by
  let h:=2^i;let N:=2^n;let c:=N+e;let k:=n-i
  have cp:0<c:=Nat.add_pos_right _ ep
  have d0:=cost_budget pp xs xsort (T:=h) (by rw [xsum];dsimp[h];omega)
    (fun j m=>Nat.pow_dvd_pow 2 (xlo j m))
  have d1:=cost_budget cp ds dsort (T:=N+h) (by rw [dsum];dsimp[c,h];omega)
    (fun j m=>Nat.dvd_add (Nat.pow_dvd_pow 2 (by have:=dlo j m;omega)) (Nat.pow_dvd_pow 2 (dlo j m)))
  have sum : i+k=n:=by dsimp[k];omega
  have t:=dyadic_chain i k;rw [sum] at t
  have hi:=upper_chain (i:=i) (n:=n) (k-1) (by omega)
  have kpos:0<k:=by dsimp[k];omega
  have ne : N=2*2^(i+(k-1)):=by
    change 2^n=_;rw [show n=(i+(k-1))+1 by omega,Nat.pow_succ']
  have count:(k-1)*N+N=k*N:=by rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  dsimp only
  rw [after_join p,after_join (2^n+e),cost_join p,cost_join (2^n+e)]
  change after (after p xs.length) k=N ∧ 2*after (after c ds.length) (k-1)=3*N ∧
    cost p xs.length+cost (after p xs.length) k+2*h=xs.length*p+rise xs+2*N ∧
    cost c ds.length+cost (after c ds.length) (k-1)+2*h=ds.length*c+rise ds+k*N
  rw [d0.1,d0.2,d1.1,d1.2]
  change after (2^i) k=N ∧ 2*after (2^n+2^i) (k-1)=3*N ∧
    xs.length*p+rise xs+cost (2^i) k+2*h=xs.length*p+rise xs+2*N ∧
    ds.length*c+rise ds+cost (2^n+2^i) (k-1)+2*h=ds.length*c+rise ds+k*N
  rw [t.1,hi.1];change 2^n=N ∧ _
  have a:cost (2^i) k+2*h=2*N:=t.2
  have b:cost (2^n+2^i) (k-1)+2*h=(k-1)*N+2*2^(i+(k-1)):=hi.2
  exact ⟨rfl,by change 2*(N+_)=3*N;omega,by omega,by omega⟩

end MZV.ThakurVisibility.BinaryShape
