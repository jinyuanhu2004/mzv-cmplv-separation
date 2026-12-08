import ThakurBinaryJetStability
import ThakurBinaryBaseChange
import ThakurFrobeniusRational

namespace MZV.BinaryGrowth
open Thakur CutoffRing Carlitz Joint Packets ThakurVisibility.BinaryShape
open Carlitz.BaseChange (binaryCast map_binary_powerSum)

def unitsOf (es : List Nat) := es.map (fun i=>2^i)

theorem units_sum (es : List Nat) : (unitsOf es).sum=raw 2 es := by
  induction es with
  | nil=>rfl
  | cons i es ih=>change 2^i+(unitsOf es).sum=2^i+raw 2 es;rw [ih]

theorem digits_of_exponents (es : List Nat) (a : List B) :
    seriesPow (denominator a) (unitsOf es).sum=digitProduct a (unitsOf es) := by
  induction es with
  | nil=>rfl
  | cons i es ih=>change seriesPow _ (2^i+(unitsOf es).sum)=digitDen a (2^i)*digitProduct a (unitsOf es)
                  rw [pow_add,dyadic_den,ih]

/-- Sorted distinct binary exponents of m below 2^k. -/
theorem sorted_budget (m k : Nat) (lt : m<2^k) :
    ∃es : List Nat,es.Pairwise (·<·) ∧ raw 2 es=m ∧ ∀e∈es,e<k := by
  induction k generalizing m with
  | zero=>exact ⟨[],by simp,by change 0=m;omega,by simp⟩
  | succ k ih=>
    by_cases b:m<2^k
    · obtain ⟨es,sort,r,low⟩:=ih m b
      exact ⟨es,sort,r,fun i hi=>by have:=low i hi;omega⟩
    · have t:=lt;rw [Nat.pow_succ] at t
      obtain ⟨es,sort,r,low⟩:=ih (m-2^k) (by omega)
      refine ⟨es++[k],List.pairwise_append.mpr ⟨sort,by simp,?_⟩,?_,?_⟩
      · intro i hi j hj;simp at hj;exact hj ▸ low i hi
      · rw [raw_join,r];change m-2^k+(2^k+0)=m;omega
      · intro i hi;rcases List.mem_append.mp hi with h|h
        · have:=low i h;omega
        · simp at h;omega

def interval (k : Nat) : Nat→List Nat
  | 0=>[]
  | n+1=>k::interval (k+1) n

theorem interval_mem (k n : Nat) {i : Nat} (h : i∈interval k n) : k≤i := by
  induction n generalizing k with
  | zero=>simp [interval] at h
  | succ n ih=>
    rcases List.mem_cons.mp h with a|a
    · omega
    · have:=ih (k+1) a;omega

theorem interval_sorted (k n : Nat) : (interval k n).Pairwise (·<·) := by
  induction n generalizing k with
  | zero=>simp [interval]
  | succ n ih=>exact List.pairwise_cons.mpr ⟨fun i hi=>interval_mem _ _ hi,ih _⟩

theorem interval_raw (k n : Nat) : 2^k+raw 2 (interval k n)=2^(k+n) := by
  induction n generalizing k with
  | zero=>simp [interval,raw,total]
  | succ n ih=>
    change 2^k+(2^k+raw 2 (interval (k+1) n))=_
    rw [←Nat.add_assoc,←Nat.mul_two,←Nat.pow_succ,ih,show k+1+n=k+(n+1) by omega]

theorem pair_gaps (p : Nat) (ws : List Nat) (sort : ws.Pairwise (·<·)) (low : ∀i∈ws,p≤i) :
    Gaps 0 p ws := by
  induction ws generalizing p with
  | nil=>trivial
  | cons i ws ih=>
    have h:=List.pairwise_cons.mp sort
    exact ⟨low _ (List.mem_cons_self ..),ih i h.2 (fun j hj=>Nat.le_of_lt (h.1 j hj))⟩

theorem interval_gaps (L k n : Nat) (bound : L≤2^k) (p : Nat) (start : p+L≤2^k) :
    Gaps L p (unitsOf (interval k n)) := by
  induction n generalizing p k with
  | zero=>trivial
  | succ n ih=>exact ⟨start,ih (k+1) (by rw [Nat.pow_succ];omega) (2^k) (by rw [Nat.pow_succ];omega)⟩

theorem lastBound (b p : Nat) (ws : List Nat) (hp : p≤b) (all : ∀x∈ws,x≤b) : lastDigit p ws≤b := by
  induction ws generalizing p with
  | nil=>exact hp
  | cons w ws ih=>exact ih w (all w (List.mem_cons_self ..)) (fun x hx=>all x (List.mem_cons_of_mem w hx))

/-- The transition from the last missing unit below H to H itself preserves
every normalized coefficient below H/2. The same rank realizes the explicit
two neighboring values 3H and 4H of the binary valuation slopes. -/
theorem terminal_stability (k e : Nat) (ep : 0<e) (el : e<2^(k+1)) :
    let H:=2^(k+1);let c:=2*H+e
    ∃r,after c r=3*H ∧ after c (r+1)=4*H ∧ ∀j,j<2^k →
      let v:=degreeOrder Thakur.Binary.alphabet (by decide) (by decide : DomainLaw B) c
      (powerSum Thakur.Binary.alphabet r c).coeff (v r+j)=
      (powerSum Thakur.Binary.alphabet (r+1) c).coeff (v (r+1)+j) := by
  let H:=2^(k+1);let c:=2*H+e;let quarter:=2^k
  have hh:H=2*quarter:=Nat.pow_succ' ..
  have cp:0<c:=by dsimp [c];omega
  obtain ⟨es,sort,rval,lo⟩:=sorted_budget (H-e) (k+1) (by dsimp [H] at *;omega)
  let pre:=unitsOf es;let r:=es.length
  have plen:pre.length=r:=by simp [pre,unitsOf,r]
  have atR:after c r=3*H:=by
    have h:=after_take_multiple (T:=3*H) cp es sort (by rw [rval];dsimp[c,H] at *;omega)
      (fun i hi=>Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i+1≤k+1 from lo i hi)) (Nat.dvd_mul_left _ _)) r (Nat.le_refl _)
    rw [show es.take r=es from List.take_length] at h;rw [h,rval];dsimp[c,H] at *;omega
  have nextR:after c (r+1)=4*H:=by
    rw [after_succ,atR,next,low_exp_eq (show 0<3*H by dsimp[H];omega) (by decide : ¬2∣3) (show 3*H=2^(k+1)*3 by rw [Nat.mul_comm])]
    change 3*H+H=4*H;omega
  refine ⟨r,atR,nextR,fun j small=>?_⟩
  let A:=Thakur.Binary.alphabet;let v:=degreeOrder A (by decide) (by decide : DomainLaw B) c
  let t:=v r+v (r+1)+j+c+2;let M:=k+3+t
  have large:t<2^M:=Nat.lt_of_le_of_lt (by dsimp[M];omega) (Nat.lt_two_pow_self (n:=M))
  let tail:=interval (k+3) t
  let E:=es++(k+1)::tail
  let W:=unitsOf E
  have ww:W=pre++H::unitsOf tail:=by simp [W,E,pre,H,unitsOf]
  have scale:2^(k+3)=4*H:=by change 2^((k+1)+1+1)=4*2^(k+1);rw [Nat.pow_succ,Nat.pow_succ];omega
  have sumW:W.sum=2^M-c:=by
    have total:=interval_raw (k+3) t;change 2^(k+3)+raw 2 tail=2^M at total
    rw [units_sum,raw_join,rval];change H-e+(H+raw 2 tail)=_
    rw [scale] at total;dsimp only [c];change e<H at el;omega
  have exps : E.Pairwise (·<·):=List.pairwise_append.mpr ⟨sort,List.pairwise_cons.mpr
    ⟨fun i hi=>by have q:=interval_mem _ _ hi;change k+3≤i at q;omega,interval_sorted _ _⟩,by
      intro i hi z hz;have b:=lo i hi
      rcases List.mem_cons.mp hz with a|a
      · omega
      · have q:=interval_mem _ _ a;change k+3≤z at q;omega⟩
  have pw : ∀i∈W,0<i:=by intro i hi;obtain ⟨z,_,rfl⟩:=List.mem_map.mp hi;exact Nat.pow_pos (by decide)
  have sw:W.Pairwise (·<·):=List.pairwise_map.mpr (exps.imp (fun h=>Nat.pow_lt_pow_of_lt (by decide : 1<2) h))
  have gs:Gaps 0 0 W:=pair_gaps _ _ sw (by simp)
  have endp:lastDigit 0 pre≤quarter:=lastBound quarter 0 pre (Nat.zero_le _) (by
    intro x h;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h;exact Nat.pow_le_pow_right (by decide) (by have:=lo a ha;omega))
  have gap:Gaps quarter (lastDigit 0 pre) (H::unitsOf tail):=⟨by omega,interval_gaps _ _ _ (by rw [scale];omega) _ (by rw [scale];omega)⟩
  have he (a : List B) : seriesPow (denominator a) (2^M-c)=digitProduct a W:=by rw [←sumW];exact digits_of_exponents E a
  have sm:c≤2^M:=by dsimp[t] at large;omega
  have formul (i : Nat) (hv:v i+j<2^M) :
      (powerSum A i c).coeff (v i+j)=(digitSum i W).coeff (cost W (greedy i W.length)+j) := by
    have ord : HasXOrder (powerSum A i c) (v i):=degreeOrder_spec A (by decide) (by decide : DomainLaw B) cp i
    have val:=degree_order_formula sm (by omega : v i<2^M) ord pw sw he
    rw [val,Nat.add_assoc]
    exact powerSum_jet sm W he _ (cost W (greedy i W.length)+j) (by omega)
  change (powerSum A r c).coeff (v r+j)=(powerSum A (r+1) c).coeff (v (r+1)+j)
  rw [formul r (by dsimp[t] at large;omega),formul (r+1) (by dsimp[t] at large;omega),ww,←plen]
  exact stable_digit_jet pre H (unitsOf tail) small (ww ▸ gs) gap

end MZV.BinaryGrowth


namespace MZV.ThakurVisibility.BinaryShape
open Thakur CutoffRing Joint FieldMoments FiniteFieldAverage Carlitz CarlitzCanonical CarlitzSubspace
variable {K : Type u} [CutoffRing K] (A : Alphabet K) (one : (1:K)≠0) (dom : DomainLaw K) (size : A.elems.length=2)
include A one dom size
open Carlitz.Analytic (X)

theorem terminal_jet (k e : Nat) (ep : 0<e) (el : e<2^(k+1)) :
    let H:=2^(k+1);let c:=2*H+e
    ∃r,after c r=3*H ∧ after c (r+1)=4*H ∧ ∀j,j<2^k →
      let v:=degreeOrder A one dom c
      (powerSum A r c).coeff (v r+j)=(powerSum A (r+1) c).coeff (v (r+1)+j) := by
  let H:=2^(k+1);let c:=2*H+e;have cp:0<c:=by dsimp[c];omega
  let F:=Thakur.Binary.alphabet
  let Q:=Carlitz.BaseChange.binaryCast (characteristic_of_prime_power A one dom prime_two (f:=1) (by simpa using size))
  let v:=degreeOrder F (by decide) (by decide : DomainLaw (Fin 2)) c
  have eq (d : Nat) : degreeOrder A one dom c d=v d :=(binary_cost A one dom size cp d).trans
    (binary_cost F (by decide) (by decide) (by decide) cp d).symm
  have coeff (d n : Nat) : (powerSum A d c).coeff n=Q.cast ((powerSum F d c).coeff n) := by
    have h:=congrArg (fun s:Series K=>s.coeff n) (Carlitz.BaseChange.map_binary_powerSum A one size Q d c)
    exact h.symm
  obtain ⟨r,lo,hi,jet⟩:=BinaryGrowth.terminal_stability k e ep el
  refine ⟨r,lo,hi,fun j small=>?_⟩
  change (powerSum A r c).coeff (degreeOrder A one dom c r+j)=_
  rw [eq,coeff,coeff,eq];exact congrArg Q.cast (jet j small)

theorem odd_square_zero (F : Series K) (k : Nat) :
    (powK F 2).coeff (2*k+1)=0 := by
  have sz:A.elems.length=2^1:=by simpa using size
  have h:=FrobeniusDescent.cartier A one dom prime_two sz (by omega) F (Carlitz.Analytic.X 1)
  rw [size] at h
  have z:decimate 2 (Carlitz.Analytic.X 1:Series K)=0:=by
    apply Series.ext;funext i
    change (if 2*i=1 then (1:K) else 0)=0
    exact if_neg (by omega)
  rw [z,mul_zero,mul_comm] at h
  have co:=congrArg (fun t:Series K=>t.coeff (k+1)) h
  change (Carlitz.Analytic.X 1*powK F 2).coeff (2*(k+1))=0 at co
  change (monomial 1 (1:K)*powK F 2).coeff (2*(k+1))=0 at co
  rw [monomial_mul_coeff,if_pos (by omega),one_mul,show 2*(k+1)-1=2*k+1 by omega] at co
  exact co

theorem even_normalized_odd_zero {c : Nat} (cp : 0<c) (ev : 2∣c) (d j : Nat) :
    (powerSum A d c).coeff (degreeOrder A one dom c d+(2*j+1))=0 := by
  obtain ⟨u,eu⟩:=ev
  have pu:0<u:=by omega
  have square:=powerSum_scale_prime_power A one dom prime_two (f:=1) (by simpa using size) d u 1
  change powerSum A d (u*(2*1))=powK (powerSum A d u) (2*1) at square
  simp only [Nat.mul_one] at square
  rw [Nat.mul_comm u 2,←eu] at square
  let n:=degreeOrder A one dom u d
  have ord:=hasXOrder_mul dom (degreeOrder_spec A one dom pu d) (degreeOrder_spec A one dom pu d)
  have value : degreeOrder A one dom c d=n+n:=by
    apply (CarlitzCanonical.unique_order (degreeOrder_spec A one dom cp d))
    rw [square];simpa only [powK,mul_one] using ord
  rw [square,value,show (n+n)+(2*j+1)=2*(n+j)+1 by omega]
  exact odd_square_zero A one dom size _ _

end MZV.ThakurVisibility.BinaryShape
