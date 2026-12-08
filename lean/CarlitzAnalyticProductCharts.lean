import CarlitzAnalyticLeading
import CarlitzClassification

/-! The geometric strict cutoff polynomial at every finite degree and on
every Taylor chart. We use homogeneous evaluation of its explicit product. -/
namespace MZV.Carlitz.Analytic.ProductCharts
open Thakur CutoffRing Kernel FiniteFieldAverage FieldMoments Geometric Multiplicity

variable {K : Type u} [CutoffRing K] {R : Type v} [CutoffRing R]
local instance : Std.Associative (fun a b : R=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : R=>a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : R=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : R=>a+b) := ⟨add_comm⟩
local instance : Std.Associative (fun a b : Series K=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Series K=>a*b) := ⟨mul_comm⟩
local instance : Std.Associative (fun a b : Series K=>a+b) := ⟨add_assoc⟩
local instance : Std.Commutative (fun a b : Series K=>a+b) := ⟨add_comm⟩

abbrev Terms (K : Type u) := List (Nat×Series K)

def degrees (q h : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => q*h::degrees q (q*h) d

def expand (M : Nat) : List Nat → Terms K
  | [] => [(0,1)]
  | s::ss => (expand M ss).map (fun (k,c)=>(s+k,X (M-s)*c)) ++ (expand M ss).map (fun (k,c)=>(k,-c))

def rows : Terms K → Rows K
  | [],_ => 0
  | (s,c)::g,i => (if i=s then c else 0)+rows g i

private theorem support_expand (M : Nat) (l : List Nat) (t : Nat×Series K) (h : t∈expand M l) : t.1≤l.sum := by
  induction l generalizing t with
  | nil => simp [expand] at h; subst t; exact Nat.le_refl 0
  | cons s l ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨⟨i,c⟩,m,rfl⟩:=List.mem_map.mp h
      exact Nat.add_le_add_left (ih (i,c) m) s
    · obtain ⟨⟨i,c⟩,m,rfl⟩:=List.mem_map.mp h
      exact Nat.le_trans (ih (i,c) m) (Nat.le_add_left ..)

private theorem rows_support (g : Terms K) (b : Nat) (hb : ∀t∈g,t.1≤b) (i : Nat) (hi : b<i) :
    rows g i=0 := by
  induction g with
  | nil => rfl
  | cons t gs ih =>
    obtain ⟨s,c⟩:=t
    have h : s≤b := hb (s,c) (List.mem_cons_self ..)
    rw [rows,if_neg (by omega),ih (fun t ht=>hb t (List.mem_cons_of_mem _ ht)),zero_add]

private theorem rows_bounded (g : Terms K) (hg : ∀t∈g, ∃m, Bounded t.2 m) :
    ∃m, ∀i, Bounded (rows g i) m := by
  induction g with
  | nil => exact ⟨0,fun _ _ _=>rfl⟩
  | cons t gs ih =>
    obtain ⟨s,c⟩:=t
    obtain ⟨n,hn⟩:=hg (s,c) (List.mem_cons_self ..)
    obtain ⟨m,hm⟩:=ih (fun t ht=>hg t (List.mem_cons_of_mem _ ht))
    refine ⟨max m n,fun i=>bounded_add ?_ (fun j hj=>hm i j (by omega))⟩
    by_cases e : i=s
    · rw [if_pos e]; exact fun j hj=>hn j (by omega)
    · rw [if_neg e]; intro j _; rfl

private theorem bounded_expand (M : Nat) (l : List Nat) : ∀ t∈expand (K:=K) M l, ∃m, Bounded t.2 m := by
  induction l with
  | nil => intro t ht; simp [expand] at ht; subst t; exact ⟨0,bounded_X 0⟩
  | cons s l ih =>
    intro t ht
    rcases List.mem_append.mp ht with left|right
    · obtain ⟨⟨i,c⟩,m,rfl⟩:=List.mem_map.mp left
      obtain ⟨b,hb⟩:=ih (i,c) m
      exact ⟨_,bounded_mul (bounded_X _) hb⟩
    · obtain ⟨⟨i,c⟩,m,rfl⟩:=List.mem_map.mp right
      obtain ⟨b,hb⟩:=ih (i,c) m
      exact ⟨b,fun n hn=>by change -(c.coeff n)=0; rw [hb n hn,neg_zero]⟩

private def evalList (f : Nat → Series K → R) : Terms K → R
  | [] => 0
  | (s,c)::g => f s c+evalList f g

omit [CutoffRing K] in
private theorem eval_append (f : Nat→Series K→R) (g h : Terms K) :
    evalList f (g++h)=evalList f g+evalList f h := by
  induction g with
  | nil => exact (zero_add _).symm
  | cons t g ih => cases t; rw [List.cons_append,evalList,evalList,ih,add_assoc]

omit [CutoffRing K] in
private theorem eval_map (f : Nat→Series K→R) (v : Nat×Series K → Nat×Series K)
    (g : Terms K) : evalList f (g.map v)=evalList (fun s c=>f (v (s,c)).1 (v (s,c)).2) g := by
  induction g with
  | nil => rfl
  | cons t gs ih =>
    obtain ⟨s,c⟩:=t
    rw [List.map_cons]
    generalize e : v (s,c)=r
    obtain ⟨i,h⟩:=r
    rw [evalList,ih,evalList,e]

omit [CutoffRing K] in
private theorem eval_factor (f g : Nat→Series K→R) (r : R) (l : Terms K)
    (h : ∀t∈l, f t.1 t.2=r*g t.1 t.2) : evalList f l=r*evalList g l := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons t l ih =>
    obtain ⟨s,c⟩:=t
    rw [evalList,evalList,h (s,c) (List.mem_cons_self ..),ih (fun t ht=>h t (List.mem_cons_of_mem _ ht)),mul_add]

private def atom (C : ScalarMap (Series K) R) (T Z : R) (b s : Nat) (c : Series K) :=
  C.cast c*powK Z s*powK T (b-s)

def productEval (C : ScalarMap (Series K) R) (T Z : R) (M : Nat) : List Nat→R
  | []=>1
  | s::l=>(C.cast (X (M-s))*powK Z s-powK T s)*productEval C T Z M l

private theorem product_expansion (C : ScalarMap (Series K) R) (T Z : R) (M : Nat) (l : List Nat) :
    evalList (atom C T Z l.sum) (expand M l)=productEval C T Z M l := by
  induction l with
  | nil => simp only [expand,evalList,atom,List.sum_nil,Nat.sub_zero,powK,C.one,mul_one,add_zero,productEval]
  | cons s l ih =>
    change evalList (atom C T Z (s+l.sum)) ((expand M l).map _++(expand M l).map _)=_
    rw [eval_append,eval_map,eval_map]
    have f (i : Nat) (c : Series K) : atom C T Z (s+l.sum) (s+i) (X (M-s)*c)=
        (C.cast (X (M-s))*powK Z s)*atom C T Z l.sum i c := by
      simp only [atom,C.mul,pow_add,Nat.add_sub_add_left]; ac_rfl
    have h (i : Nat) (c : Series K) (hi : i≤l.sum) : atom C T Z (s+l.sum) i (-c)=
        -powK T s*atom C T Z l.sum i c := by
      rw [atom,atom,C.neg,show s+l.sum-i=s+(l.sum-i) by omega,pow_add,neg_mul,neg_mul,neg_mul]; ac_rfl
    have e1 := eval_factor (fun i c=>atom C T Z (s+l.sum) (s+i) (X (M-s)*c))
      (atom C T Z l.sum) (C.cast (X (M-s))*powK Z s) (expand M l) (fun t _=>f ..)
    have e2 := eval_factor (fun i c=>atom C T Z (s+l.sum) i (-c))
      (atom C T Z l.sum) (-powK T s) (expand M l) (fun t ht=>h _ _ (support_expand _ _ t ht))
    change evalList (fun i c=>atom C T Z (s+l.sum) (s+i) (X (M-s)*c)) (expand M l)+
      evalList (fun i c=>atom C T Z (s+l.sum) i (-c)) (expand M l)=_
    rw [e1,e2,ih,productEval,sub_mul,neg_mul,sub_eq_add_neg]

private def ident : ScalarMap (Series K) (Series K) := ⟨id,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩

private theorem pow_series (c : Series K) (n : Nat) : powK c n=seriesPow c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powK,seriesPow,ih]

private theorem list_term {q w b n : Nat} (g : Terms K) (le : ∀t∈g,t.1≤b) :
    term q w b n (rows g)=evalList (fun s c=>seriesPow (unit q n) w*(X (w*ellDegree q n-s*(q^n-1))*c)) g := by
  induction g with
  | nil => exact term_zero ..
  | cons t gs ih =>
    obtain ⟨s,c⟩:=t
    change term q w b n (fun i=>(if i=s then c else 0)+rows gs i)=_
    rw [term_add,term_monomial _ _ _ _ _ _ (le (s,c) (List.mem_cons_self ..)),evalList,ih (fun t ht=>le t (List.mem_cons_of_mem _ ht))]

private theorem geom_shift {q : Nat} (hq : 1<q) (n : Nat) : (q-1)*ellDegree q n=q*(q^n-1) := by
  have h:=ell_geom hq n
  rw [Nat.pow_succ,Nat.mul_comm (q^n) q] at h
  have e:=Nat.mul_add q (q^n-1) 1
  rw [show q^n-1+1=q^n by have:=Nat.pow_pos (by omega : 0<q) (n:=n); omega,Nat.mul_one] at e
  omega

private theorem balanced_shift {q b w : Nat} (hq : 1<q) (bal : (q-1)*b=q*w) (n : Nat) :
    w*ellDegree q n=b*(q^n-1) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0<q-1 by omega)
  calc
    _ = w*((q-1)*ellDegree q n) := by ac_rfl
    _ = (q*w)*(q^n-1) := by rw [geom_shift hq]; ac_rfl
    _ = _ := by rw [←bal]; ac_rfl

theorem product_term {q w : Nat} (hq : 1<q) (M n : Nat) (l : List Nat) (bal : (q-1)*l.sum=q*w) :
    term q w l.sum n (rows (expand (K:=K) M l)) =
      seriesPow (unit q n) w*productEval ident (X (q^n-1)) 1 M l := by
  rw [list_term _ (support_expand M l),←product_expansion]
  apply eval_factor
  intro t ht
  obtain ⟨s,c⟩:=t
  have hb : s≤l.sum := support_expand M l (s,c) ht
  change seriesPow (unit q n) w*(X (w*ellDegree q n-s*(q^n-1))*c)=
    seriesPow (unit q n) w*(c*powK (1:Series K) s*powK (X (q^n-1)) (l.sum-s))
  rw [balanced_shift hq bal,←Nat.sub_mul,pow_series,pow_one,mul_one,pow_series,X_pow,mul_comm c]

private abbrev B (c : Series K) : Bi K := monomial 0 c
private abbrev Z : Bi K := 1+X 1

private theorem list_norm (q w j b : Nat) (g : Terms K) (le : ∀t∈g,t.1≤b) :
    normalize q w j (rows g) b=evalList (fun s c=>B (X ((q*w-(q-1)*s)*count q j)*c)*seriesPow Z s) g := by
  induction g with
  | nil => exact norm_zero ..
  | cons t gs ih =>
    obtain ⟨s,c⟩:=t
    change normalize q w j (fun i=>(if i=s then c else 0)+rows gs i) b=_
    rw [norm_add,show normalize q w j (fun i=>if i=s then c else 0) b=
        B (X ((q*w-(q-1)*s)*count q j)*c)*seriesPow Z s from
          (norm_mono q w j b s c).trans (if_pos (le (s,c) (List.mem_cons_self ..))),
      ih (fun t ht=>le t (List.mem_cons_of_mem _ ht)),evalList]

theorem product_chart {q w : Nat} (M j b : Nat) (l : List Nat) (cap : l.sum≤b) (bal : (q-1)*l.sum≤q*w) :
    normalize q w j (rows (expand (K:=K) M l)) b=
     B (X ((q*w-(q-1)*l.sum)*count q j))*
       productEval CarlitzSubspace.constants (B (X ((q-1)*count q j))) Z M l := by
  rw [list_norm _ _ _ _ _ (fun t ht=>Nat.le_trans (support_expand M l t ht) cap),←product_expansion]
  apply eval_factor
  intro t ht
  obtain ⟨s,c⟩:=t
  have h : s≤l.sum := support_expand M l (s,c) ht
  have ar : q*w-(q-1)*s=(q*w-(q-1)*l.sum)+(q-1)*(l.sum-s) := by
    rw [Nat.mul_sub]; have := Nat.mul_le_mul_left (q-1) h; omega
  change B (X ((q*w-(q-1)*s)*count q j)*c)*seriesPow Z s=
    B (X ((q*w-(q-1)*l.sum)*count q j))*(B c*powK Z s*powK (B (X ((q-1)*count q j))) (l.sum-s))
  have e : powK (B (X (K:=K) ((q-1)*count q j))) (l.sum-s)=B (X ((l.sum-s)*((q-1)*count q j))) := by
    have z:=CarlitzSubspace.constants.pow (K:=Series K) (X ((q-1)*count q j)) (l.sum-s)
    apply z.symm.trans
    rw [pow_series,X_pow]; rfl
  rw [e,pow_series,ar,Nat.add_mul,X_add,
      show (q-1)*(l.sum-s)*count q j=(l.sum-s)*((q-1)*count q j) by ac_rfl]
  have bm (a b : Series K) : B (a*b)=B a*B b := CarlitzSubspace.constants.mul ..
  simp only [bm]
  letI : Std.Associative (fun a b : Bi K=>a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Bi K=>a*b) := ⟨mul_comm⟩
  ac_rfl

private theorem degrees_balance (q h d : Nat) : (q-1)*(degrees q h d).sum=q*(word q h d).sum := by
  induction d generalizing h with
  | zero => simp [degrees,word]
  | succ d ih =>
    simp only [degrees,word,List.sum_cons,Nat.mul_add,ih]
    congr 1; ac_rfl

private theorem pos_q {q : Nat} (hq : 1<q) (n : Nat) : 0<q^n := Nat.pow_pos (by omega)
private theorem member_degree {q h n d : Nat} (hn : 0<n) (hd : n≤d) : q^n*h∈degrees q h d := by
  induction d generalizing n h with
  | zero => omega
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [degrees,Nat.pow_succ,Nat.mul_assoc]
      by_cases e : n=0
      · subst n; simp
      · exact List.mem_cons_of_mem _ (ih (by omega) (by omega))

private theorem product_zero_of_atom (C : ScalarMap (Series K) R) (T Z : R) (M s : Nat) (l : List Nat)
    (mem : s∈l) (e : C.cast (X (M-s))*powK Z s-powK T s=0) : productEval C T Z M l=0 := by
  induction l with
  | nil => simp at mem
  | cons t l ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · rw [productEval,e,zero_mul]
    · rw [productEval,ih mem,mul_zero]

private theorem n_atom (M n q s : Nat) :
    ident.cast (X (K:=K) (M-s))*powK 1 s-powK (X (q^n-1)) s=X (M-s)-X (s*(q^n-1)) := by
  change X (M-s)*powK (1:Series K) s-powK (X (q^n-1)) s=_
  rw [pow_series,pow_one,mul_one,pow_series,X_pow]

private def gap (M : Nat) : List Nat→Nat
  | []=>0
  | s::l=>(M-s)+gap M l

private theorem value_gap {q : Nat} (hq : 1<q) (d h : Nat) :
    gap (q^d*h) (degrees q h d)=valueOrder q h d := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [degrees,gap,valueOrder,Nat.pow_succ,Nat.mul_assoc,ih]
    have ee:=congrArg (fun s : Nat=>s*h) (ell_geom hq d)
    dsimp only at ee
    rw [Nat.add_mul,Nat.pow_succ,show (q-1)*ellDegree q d*h=
      ellDegree q d*((q-1)*h) by ac_rfl, Nat.mul_assoc (q^d) q h] at ee
    omega

private theorem late_product {q : Nat} (hq : 1<q) (M n h d : Nat) (lo : M≤q^(n+1)*h)
    (hi : q^d*h≤M) :
    productEval ident (X (K:=K) (q^n-1)) 1 M (degrees q h d)=
      X (gap M (degrees q h d))*window q M h n d := by
  induction d generalizing h with
  | zero => exact (mul_one _).symm
  | succ d ih =>
    let s := q*h
    have hs : s≤M := Nat.le_trans (Nat.mul_le_mul_right _ (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<q) (show 1≤d+1 by omega))) hi
    have sm : s*(q^n-1)=q^(n+1)*h-s := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.pow_succ]
      dsimp only [s]; congr 1; ac_rfl
    have z : s*(q^n-1)=(M-s)+(q^(n+1)*h-M) := by omega
    have e : X (K:=K) (M-s)-X (s*(q^n-1))=X (M-s)*(1-X (q^(n+1)*h-M)) := by
      rw [mul_sub,mul_one,←X_add,z]
    have inc : h≤s := Nat.le_mul_of_pos_left _ (by omega)
    have asso : q^d*s=q^(d+1)*h := by dsimp [s]; rw [Nat.pow_succ,Nat.mul_assoc]
    rw [degrees,productEval,n_atom,show q*h=s from rfl,e,
        ih s (Nat.le_trans lo (Nat.mul_le_mul_left _ inc)) (by rwa [asso]),
        window,gap,X_add]
    change _=(_*_)*((1-X (q^(n+1)*h-M))*_)
    ac_rfl

/-- The explicit product represents the strict cutoff of a geometric word
at every n, including the shorter cutoffs which vanish. -/
def geometric_numerator {p q f : Nat} (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (i d : Nat) : Jets.StrictNumerator K q (word q (p^i) d) where
  degree := (degrees q (p^i) d).sum
  balance := degrees_balance ..
  rows := rows (expand (q^d*p^i) (degrees q (p^i) d))
  bounded := rows_bounded _ (bounded_expand _ _)
  support := rows_support _ _ (support_expand _ _)
  denominator := fixed q (q^d*p^i) (p^i) d
  polynomial := ⟨_,fixed_polynomial _ _ _ _⟩
  unit := fixed_constant hq (Nat.pow_pos (by
    cases p with
    | zero => cases f <;> simp_all
    | succ p => omega)) d
  values := by
    intro n
    let h := p^i
    let M := q^d*h
    rw [product_term hq M n _ (degrees_balance ..)]
    by_cases late : d≤n
    · have lo : M≤q^(n+1)*h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      rw [late_product hq M n h d lo (Nat.le_refl _),value_gap hq,
          geometric_cutoff hq eq fr i d n]; dsimp only [M,h]; ac_rfl
    · let r := d-n
      let s := q^r*h
      have rs : 0<r := by dsimp [r]; omega
      have mem : s∈degrees q h d := member_degree rs (by dsimp [r]; omega)
      have v : q^n*s=M := by
        change q^n*(q^r*h)=q^d*h
        rw [←Nat.mul_assoc,←Nat.pow_add,show n+r=d by dsimp [r]; omega]
      have e : s*(q^n-1)=M-s := by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm s, v]
      have z : productEval ident (X (K:=K) (q^n-1)) 1 M (degrees q h d)=0 :=
        product_zero_of_atom _ _ _ _ _ _ mem (by rw [n_atom,e,sub_eq_add_neg,add_neg])
      rw [z,mul_zero,cutoff_eq_zero_of_lt_length _ _ _ (by rw [word_length]; omega),mul_zero]

private abbrev V := Series K
local instance : Std.Associative (fun a b : Bi K=>a*b) := ⟨mul_assoc⟩
local instance : Std.Commutative (fun a b : Bi K=>a*b) := ⟨mul_comm⟩

private theorem count_exp {q : Nat} (hq : 1<q) (j : Nat) : (q-1)*count q j+1=q^j := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    rw [count,Nat.mul_add,Nat.mul_one,Nat.pow_succ,←ih,Nat.add_mul,Nat.one_mul]
    have e : (q-1)*(q*count q j)=((q-1)*count q j)*q := by ac_rfl
    omega

private theorem scalar_power (s r : Nat) : powK (B (X (K:=K) r)) s=B (X (s*r)) := by
  have z:=CarlitzSubspace.constants.pow (K:=Series K) (X r) s
  apply z.symm.trans
  rw [pow_series,X_pow]; rfl

private theorem pfactor (M j q s : Nat) :
    CarlitzSubspace.constants.cast (X (K:=K) (M-s))*powK (Z:Bi K) s-
      powK (B (X ((q-1)*count q j))) s =
    B (X (M-s))*seriesPow Z s-B (X (s*((q-1)*count q j))) := by
  rw [pow_series Z,scalar_power]; rfl

private theorem factor_in_product (C : ScalarMap (Series K) R) (T Z : R) (M s : Nat) (l : List Nat)
    (mem : s∈l) : ∃ V : R, productEval C T Z M l=(C.cast (X (M-s))*powK Z s-powK T s)*V := by
  induction l with
  | nil => simp at mem
  | cons t l ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact ⟨_,rfl⟩
    · obtain ⟨V,e⟩:=ih h
      refine ⟨(C.cast (X (M-t))*powK Z t-powK T t)*V,?_⟩
      rw [productEval,e]; ac_rfl

/-- At every predecessor node of a geometric suffix the normalized forcing
has a root of order at least q^(d−j) p^i. -/
theorem predecessor_roots {p q f i d j b w : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f)
    (ch : PacketCoefficients.HasCharacteristic p K) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    (hj : j<d) (cap : (degrees q (p^i) d).sum≤b) (bal : (q-1)*(degrees q (p^i) d).sum≤q*w)
    (D : Series K) :
    ∃ H : Bi K, normalize q w j (fun s=>D*rows (expand (q^d*p^i) (degrees q (p^i) d)) s) b=
      X (q^(d-j)*p^i)*H := by
  let h:=p^i
  let M:=q^d*h
  let s:=q^(d-j)*h
  have mem : s∈degrees q h d := member_degree (by omega) (by omega)
  have e : q^j*s=M := by
    dsimp [s,M]; rw [←Nat.mul_assoc,←Nat.pow_add,show j+(d-j)=d by omega]
  have z := congrArg (fun t : Nat=>s*t) (count_exp hq j)
  dsimp only at z; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s (q^j),e] at z
  have exponent : s=p^(f*(d-j)+i) := by dsimp [s,h]; rw [Nat.pow_add,Nat.pow_mul,←eq]
  obtain ⟨U,eu⟩:=factor_in_product (K:=K) CarlitzSubspace.constants (B (X ((q-1)*count q j))) Z M s (degrees q h d) mem
  have epart : B (X (K:=K) (M-s))*seriesPow Z s-B (X (s*((q-1)*count q j)))=
      X s*B (X (M-s)) := by
    rw [show s*((q-1)*count q j)=M-s by omega,exponent,
      FieldFrobenius.series_pow_add_prime_power hp (char_series ch) (dom_series hd),
      pow_one,X_pow,Nat.mul_one,mul_add,mul_one,sub_eq_add_neg]
    calc
      _ = (B (X (M-p^(f*(d-j)+i)))+ -B (X (M-p^(f*(d-j)+i))))+
        (X (p^(f*(d-j)+i))*B (X (M-p^(f*(d-j)+i)))) := by ac_rfl
      _ = _ := by rw [add_neg,zero_add]
  change ∃H : Bi K,normalize q w j (fun s=>D*rows (expand M (degrees q h d)) s) b=X s*H
  rw [norm_scalar,product_chart _ _ _ _ cap bal,eu,pfactor,epart]
  refine ⟨B D*(B (X ((q*w-(q-1)*(degrees q h d).sum)*count q j))*(B (X (M-s))*U)),?_⟩
  change B D*(B (X ((q*w-(q-1)*(degrees q h d).sum)*count q j))*(X s*B (X (M-s))*U))=_
  ac_rfl

theorem slice0_mul (F G : Bi K) : Leading.slice 0 (F*G)=Leading.slice 0 F*Leading.slice 0 G := by
  have map (k : Nat) (f : Fin k→Series K) : (sumBelow k f).coeff 0=sumBelow k (fun i=>(f i).coeff 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (f 0).coeff 0+(sumBelow k (fun i=>f i.succ)).coeff 0=(f 0).coeff 0+sumBelow k _
      rw [ih]
  apply Series.ext; funext r
  change (sumBelow (r+1) (fun i=>F.coeff i.val*G.coeff (r-i.val))).coeff 0=
    sumBelow (r+1) (fun i=>(F.coeff i.val).coeff 0*(G.coeff (r-i.val)).coeff 0)
  rw [map]; simp only [mul_constant]

theorem slice0_B (D : Series K) : Leading.slice 0 (B D)=monomial 0 (D.coeff 0) := by
  apply Series.ext; funext r
  cases r <;> rfl

private theorem slice0_power (s : Nat) : Leading.slice 0 (seriesPow (Z:Bi K) s)=seriesPow (1+X (K:=K) 1) s := by
  have h:=Leading.slice_mono (1:Series K) s 0
  simpa only [show B (1:Series K)=(1:Bi K) from rfl,one_mulS,show monomial 0 ((1:Series K).coeff 0)=(1:Series K) from rfl] using h

private def lastUnit (q j M : Nat) : List Nat→Bi K
  | []=>1
  | s::l=>(seriesPow Z s-B (X (q^j*s-M)))*lastUnit q j M l

private theorem last_product {q j M : Nat} (hq : 1<q) (l : List Nat)
    (bounds : ∀ s∈l,s≤M ∧ M<q^j*s) :
    productEval CarlitzSubspace.constants (B (X ((q-1)*count q j))) Z M l=
      B (X (K:=K) (gap M l))*lastUnit q j M l := by
  induction l with
  | nil => exact (mul_one _).symm
  | cons s l ih =>
    obtain ⟨ls,hs⟩:=bounds s (List.mem_cons_self ..)
    have e := congrArg (fun t : Nat=>s*t) (count_exp hq j)
    dsimp only at e; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s (q^j)] at e
    have ex : s*((q-1)*count q j)=(M-s)+(q^j*s-M) := by omega
    have bm (a b : Series K) : B (a*b)=B a*B b := CarlitzSubspace.constants.mul ..
    rw [productEval,pfactor,ex,X_add,bm,←mul_sub,ih (fun t ht=>bounds t (List.mem_cons_of_mem _ ht)),
      gap,X_add,bm,lastUnit]; ac_rfl

private theorem lastUnit_const (q j M : Nat) (l : List Nat) (bound : ∀ s∈l,M<q^j*s) :
    Leading.slice 0 (lastUnit (K:=K) q j M l)=seriesPow (1+X 1) l.sum := by
  induction l with
  | nil => exact slice0_B (1:Series K)
  | cons s l ih =>
    have gt := bound s (List.mem_cons_self ..)
    rw [lastUnit,slice0_mul,show ∀ A B : Bi K, Leading.slice 0 (A-B)=Leading.slice 0 A-Leading.slice 0 B from fun _ _=>rfl,
      slice0_power,slice0_B,show (X (K:=K) (q^j*s-M)).coeff 0=0 from if_neg (by omega),
      show monomial 0 (0:K)=0 from CarlitzSubspace.constants.zero,sub_eq_add_neg,neg_zero,add_zero,
      ih (fun t ht=>bound t (List.mem_cons_of_mem _ ht)),List.sum_cons,pow_sum]

private theorem degrees_bounds {q : Nat} (hq : 1<q) (h d : Nat) {s : Nat} (hs : s∈degrees q h d) :
    q*h≤s ∧ s≤q^d*h := by
  induction d generalizing h with
  | zero => simp [degrees] at hs
  | succ d ih =>
    rcases List.mem_cons.mp hs with e|m
    · subst s
      have le:=Nat.pow_le_pow_right (by omega : 0<q) (show 1≤d+1 by omega)
      rw [Nat.pow_one] at le
      exact ⟨Nat.le_refl _,Nat.mul_le_mul_right _ le⟩
    · obtain ⟨lo,hi⟩:=ih (q*h) m
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) lo,hi⟩

/-- The terminal product chart has a single leading monomial Z^deg at
some x-order v. Both the lower vanishing and the exact coefficient are
computed from the actual geometric polynomial. -/
theorem terminal_product_chart {q h d w b : Nat} (hq : 1<q) (hh : 0<h)
    (cap : (degrees q h d).sum≤b) (bal : (q-1)*(degrees q h d).sum≤q*w)
    (D : Series K) (unit : D.coeff 0=1) :
    let l:=degrees q h d
    let N:=normalize q w d (fun s=>D*rows (expand (q^d*h) l) s) b
    ∃ v, (∀n,n<v → Leading.slice n N=0) ∧ Leading.slice v N=seriesPow (1+X 1) l.sum := by
  intro l N
  let M:=q^d*h
  have lo (s : Nat) (hs : s∈l) : s≤M ∧ M<q^d*s := by
    obtain ⟨low,upper⟩:=degrees_bounds hq h d hs
    have hqh : h<q*h := by simpa using Nat.mul_lt_mul_of_pos_right hq hh
    exact ⟨upper,Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hqh low) (pos_q hq d)⟩
  let A:=(q*w-(q-1)*l.sum)*count q d
  let v:=A+gap M l
  let J:=B D*lastUnit q d M l
  have spec : N=B (X v)*J := by
    change normalize q w d (fun s=>D*rows (expand M l) s) b=_
    rw [norm_scalar,product_chart M d b l cap bal,last_product hq l lo]
    have bm : B (X (K:=K) v)=B (X A)*B (X (gap M l)) := by
      dsimp only [v]; rw [X_add]; exact CarlitzSubspace.constants.mul ..
    rw [bm]
    change B D*(B (X A)*(B (X (gap M l))*lastUnit q d M l))=_ 
    dsimp only [J]; ac_rfl
  refine ⟨v,fun n hn=>?_,?_⟩
  · rw [spec,Leading.slice_x,if_neg (by omega)]
  · rw [spec,Leading.slice_x,if_pos (Nat.le_refl _),Nat.sub_self,show J=B D*lastUnit q d M l from rfl,
        slice0_mul,slice0_B,unit,show monomial 0 (1:K)=(1:Series K) from rfl,one_mulS,
        lastUnit_const _ _ _ _ (fun s hs=>(lo s hs).2)]

theorem all_geometric_suffixes {p q f : Nat} (hp : 1<p) (hq : 1<q) (eq : q=p^f) (fr : Frobenius K p)
    (hOne : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0) (d i : Nat) :
    Jets.EulerianSuffixes K q (word q (p^i) d) := by
  induction d generalizing i with
  | zero => trivial
  | succ d ih =>
    have en:=ordinary_euler hp hq eq fr hOne hd i d
    rw [word_geom] at en
    refine ⟨en,?_⟩
    change Jets.EulerianSuffixes K q (word q (q*p^i) d)
    have e : q*p^i=p^(f+i) := by rw [Nat.pow_add,←eq]
    rw [e]; exact ih (f+i)

private theorem last_word (q h r : Nat) : ∃u,word q h (r+1)=u++[(q-1)*(q^r*h)] := by
  induction r generalizing h with
  | zero => exact ⟨[],by simp [word]⟩
  | succ r ih =>
    obtain ⟨u,hu⟩:=ih (q*h)
    refine ⟨((q-1)*h)::u,?_⟩
    change ((q-1)*h)::word q (q*h) (r+1)=_
    rw [hu,Nat.pow_succ,Nat.mul_assoc]; rfl

theorem first_strict_bound (A : Alphabet K) {p f a i r : Nat} (hp : PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a)
    (he : Eulerian K A.elems.length (a::word A.elems.length (p^i) (r+1))) :
    (a::word A.elems.length (p^i) (r+1)).sum≤A.elems.length^(r+1)*p^i := by
  let q:=A.elems.length
  have ch:=characteristic_of_prime_power A hOne hd hp eq
  have fr:=frobenius_of_characteristic hp.1 ch hd
  obtain ⟨u,hu⟩:=last_word q (p^i) r
  have sc : q^r*p^i=p^(f*r+i) := by rw [Nat.pow_add,Nat.pow_mul,←eq]
  rw [sc] at hu
  have all : Jets.EulerianSuffixes K q (a::word q (p^i) (r+1)) :=
    ⟨he,all_geometric_suffixes hp.1 hq eq fr hOne hd _ _⟩
  have pw:=word_positive hq (Nat.pow_pos (show 0<p by have:=hp.1; omega) (n:=i)) (r+1)
  change ∀ t∈word q (p^i) (r+1), 0<t at pw
  rw [hu] at all pw
  have b:=Jets.strict_weight_bound A hp hq eq hOne hd ha u (fun t ht=>pw t (List.mem_append_left _ ht)) all
  change (a::word q (p^i) (r+1)).sum≤q^(r+1)*p^i
  rw [hu,Nat.pow_succ',Nat.mul_assoc,sc]
  exact b

/-- Both strict numerical bounds in every depth, for an Eulerian extension
of an ordinary geometric suffix. No coaction, classification, or chart
assumption is used in this theorem. -/
theorem geometric_extension_bounds (A : Alphabet K) {p f a i r : Nat} (hp : PrimeBase p)
    (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0) (ha : 0<a)
    (he : Eulerian K A.elems.length (a::word A.elems.length (p^i) (r+1))) :
    ∃ j, A.elems.length-1∣a ∧ p^j∣a ∧
      (a::word A.elems.length (p^i) (r+1)).sum≤A.elems.length^(r+1)*p^i ∧
      (a::word A.elems.length (p^i) (r+1)).sum≤A.elems.length^(r+2)*p^j := by
  let q:=A.elems.length
  let h:=p^i
  let d:=r+1
  let M:=q^d*h
  let E:=word q h d
  let l:=degrees q h d
  let w:=(a::E).sum
  have qpos : 0<q := by change 0<A.elems.length; omega
  have epos : 0<q-1 := by change 0<A.elems.length-1; omega
  have hpos : 0<h := Nat.pow_pos (by have:=hp.1; omega)
  have wpos : 0<w := by change 0<a+E.sum; omega
  have ch:=characteristic_of_prime_power A hOne hd hp eq
  have fr:=frobenius_of_characteristic hp.1 ch hd
  obtain ⟨k,ew⟩:=he.1
  change w=(q-1)*k at ew
  obtain ⟨t,et⟩:=even_weight q h d
  change E.sum=(q-1)*t at et
  have we : a+E.sum=(q-1)*k := ew
  have tk : t<k := Nat.lt_of_mul_lt_mul_left (show (q-1)*t<(q-1)*k by omega)
  have kp : 0<k := by omega
  have ea : a=(q-1)*(k-t) := by rw [Nat.mul_sub]; omega
  obtain ⟨j,u,nu,tu⟩:=Leading.prime_part hp.1 (show 0<k-t by omega)
  have first : w≤M := first_strict_bound A hp hq eq hOne hd ha he
  refine ⟨j,⟨k-t,ea⟩,⟨(q-1)*u,by rw [ea,tu];ac_rfl⟩,first,?_⟩
  have bal : (q-1)*l.sum=q*E.sum := degrees_balance q h d
  have deg : l.sum=q*t := by
    apply Nat.eq_of_mul_eq_mul_left epos
    rw [bal,et]; ac_rfl
  have cap : l.sum<q*k := by rw [deg]; exact Nat.mul_lt_mul_of_pos_left tk qpos
  have smaller : (q-1)*l.sum≤q*w := by rw [bal]; exact Nat.mul_le_mul_left _ (by change E.sum≤a+E.sum; omega)
  let G := geometric_numerator (K:=K) hq eq fr i d
  let F := rows (expand (K:=K) M l)
  have termF (n : Nat) : term q ((q-1)*k) l.sum n F=G.denominator*(degreeFactor q n a*cutoff (degreeFactor q) n E) := by
    rw [←we,term_weight_add hq (Nat.le_of_eq bal)]
    change degreeFactor q n a*term q E.sum G.degree n G.rows=_
    rw [G.values]; ac_rfl
  obtain ⟨D,P,⟨bD,pD⟩,⟨bP,pP⟩,D0,_,rel⟩:=
    Jets.strict_period hq ha hOne hd F G.denominator G.polynomial G.unit ew termF he
  obtain ⟨m,bF⟩:=G.bounded
  have prereq (z : Nat) (hz : z<d) (n : Nat) (hn : q^z*n<(q-1)*k) :
      (normalize q ((q-1)*k) z (fun s=>D*F s) (q*k)).coeff n=0 := by
    have ex : q^z*(q^(d-z)*h)=M := by dsimp [M]; rw [←Nat.mul_assoc,←Nat.pow_add,show z+(d-z)=d by omega]
    have nlt : n<q^(d-z)*h := Nat.lt_of_mul_lt_mul_left (show q^z*n<q^z*(q^(d-z)*h) by rw [ex]; omega)
    obtain ⟨J,Jh⟩:=predecessor_roots hp.1 hq eq ch hd hz (Nat.le_of_lt cap) smaller D
    change (normalize q ((q-1)*k) z (fun s=>D*rows (expand M l) s) (q*k)).coeff n=0
    rw [←ew,Jh,Xcoeff,if_neg (Nat.not_le_of_gt nlt)]
  obtain ⟨g,gs,all,rt⟩:=period_root_transport hp.1 hq eq ch kp hOne hd F D P bF G.support pD pP cap rel
    (by dsimp [d]; omega : 0<d) prereq
  obtain ⟨v,low,top⟩:=terminal_product_chart hq hpos (d:=d) (Nat.le_of_lt cap) smaller D D0
  have polys := all d
  change normalize q ((q-1)*k) d (fun s=>D*F s) (q*k)=_ at polys
  rw [←ew] at polys
  have lowR (n : Nat) (hn : n<v) : Leading.slice n (residual q w d ((k,P)::g))=0 := by
    rw [←polys]; exact low n hn
  have topR : Leading.slice v (residual q w d ((k,P)::g))=monomial 0 (1:K)*seriesPow (1+X 1) l.sum := by
    rw [←polys,show monomial 0 (1:K)=(1:Series K) from rfl,one_mulS]; exact top
  have disp : q*k=l.sum+p^(f+j)*u := by
    rw [deg,Nat.pow_add,←eq]
    change q*k=q*t+q*p^j*u
    rw [Nat.mul_assoc,←tu,←Nat.mul_add,show t+(k-t)=k by omega]
  have hcnt : 0<(q-1)*count q d := by change 0<(q-1)*(q*count q r+1); exact Nat.mul_pos epos (by omega)
  have bg (z : Nat×Series K) (m : z∈g) : (q-1)*z.1<w ∧ z.1≤k := by
    obtain ⟨s,_,_⟩:=gs z m
    rw [←ew] at s
    exact ⟨s,Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (by rwa [←ew] : (q-1)*z.1<(q-1)*k))⟩
  rw [←ew] at rt
  have higher:=Leading.terminal_chart_bound hp.1 hq ch ew wpos hcnt hOne hd P g bg rt lowR 1 hOne topR disp nu
  change w≤q^(r+2)*p^j
  rw [Nat.pow_add p f j,←eq] at higher
  change w≤q^(r+1)*(q*p^j) at higher
  simpa only [Nat.pow_succ q (r+1),Nat.mul_assoc] using higher

theorem all_of_suffix {q : Nat}
    (desc : ∀ {a b : Nat} {W : List Nat}, (∀s∈a::b::W,0<s) →
      Eulerian K q (a::b::W) → Eulerian K q (b::W))
    (W : List Nat) (positive : ∀s∈W,0<s) (e : Eulerian K q W) : Jets.EulerianSuffixes K q W := by
  induction W with
  | nil => trivial
  | cons a W ih =>
    refine ⟨e,?_⟩
    cases W with
    | nil => trivial
    | cons b T => exact ih (fun s hs=>positive s (List.mem_cons_of_mem _ hs)) (desc positive e)

private theorem first_family_of_suffix (A : Alphabet K) {p f a i n : Nat} {E : List Nat}
    (hp : PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    (desc : ∀ {a b : Nat} {W : List Nat}, (∀s∈a::b::W,0<s) →
      Eulerian K A.elems.length (a::b::W) → Eulerian K A.elems.length (b::W))
    (ha : 0<a) (he : Eulerian K A.elems.length (a::E)) (sh : Family p A.elems.length i n E) :
    (a::E).sum≤A.elems.length^(n+1)*p^i := by
  let q:=A.elems.length
  have tf:=family_tail (by have:=hp.1; omega : 0<p) hq sh
  have endpos {t : Nat} {xs : List Nat} (h : Tail q t xs) :
      (∃v,xs=t::v) ∧ (∀z∈xs,0<z) := by
    induction h with
    | single t ht => exact ⟨⟨[],rfl⟩,by simpa using ht⟩
    | duplicate t ht _ => exact ⟨⟨_,rfl⟩,by simpa using ht⟩
    | step h ih =>
      obtain ⟨v,e⟩:=ih.1
      refine ⟨⟨_,rfl⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact Nat.mul_pos (show 0<q by dsimp [q]; omega) (ih.2 _ (e ▸ List.mem_cons_self ..))
      · exact ih.2 z l
  obtain ⟨⟨v,ev⟩,pp⟩:=endpos tf
  change E.reverse=q^n*((q-1)*p^i)::v at ev
  have tt : q^n*((q-1)*p^i)=(q-1)*p^(f*n+i) := by rw [Nat.pow_add,Nat.pow_mul,←eq]; dsimp [q]; ac_rfl
  rw [tt] at ev
  have ee : E=v.reverse++[(q-1)*p^(f*n+i)] := by simpa using congrArg List.reverse ev
  have posE : ∀s∈E, 0<s := fun s m=>pp s (List.mem_reverse.mpr m)
  have all:=all_of_suffix desc (a::E) (fun s m=>(List.mem_cons.mp m).elim (fun e=>e ▸ ha) (posE s)) he
  rw [ee] at posE all ⊢
  have b:=Jets.strict_weight_bound A hp hq eq hOne hd ha v.reverse (fun s m=>posE s (List.mem_append_left _ m)) all
  have r : q*p^(f*n+i)=q^(n+1)*p^i := by rw [Nat.pow_add,Nat.pow_mul,←eq,Nat.pow_succ]; dsimp [q]; ac_rfl
  exact r ▸ b

/-- All strict field bounds in the unrestricted classification now follow
from Eulerian suffix descent. The descent is precisely the part supplied by
the deconcatenation coaction. -/
def degree_bounds_of_suffix (A : Alphabet K) {p f : Nat}
    (hp : PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    (desc : ∀ {a b : Nat} {W : List Nat}, (∀s∈a::b::W,0<s) →
      Eulerian K A.elems.length (a::b::W) → Eulerian K A.elems.length (b::W)) :
    FamilyDegreeBounds p A.elems.length (Eulerian K A.elems.length) where
  suffix := desc
  singleton := Jets.singleton_degree_bound A hp hq eq hOne hd
  extension := by
    intro i n a E ha he sh
    have first:=first_family_of_suffix A hp hq eq hOne hd desc ha he sh
    have last:=family_terminal_le sh
    cases sh with
    | ordinary =>
      rw [word_geom] at he first last ⊢
      obtain ⟨j,e,pd,_,higher⟩:=geometric_extension_bounds A hp hq eq hOne hd ha he
      refine ⟨j,e,pd,first,?_⟩
      rw [word_length]
      exact Nat.le_trans (by change _≤a+(word A.elems.length (p^i) (n+1)).sum; omega) higher
    | binary b =>
      rw [b] at first
      change a+(p^i::geometric 2 (p^i) n).sum≤2^(n+1)*p^i at first
      rw [binary_weight] at first
      omega

/-- Necessity of the full listed classification over any finite field.
Every analytic estimate in the depth induction is proved on actual values. -/
theorem classified_of_eulerian_suffix_descent (A : Alphabet K) {p f : Nat}
    (hp : PrimeBase p) (hq : 1<A.elems.length) (eq : A.elems.length=p^f)
    (hOne : (1:K)≠0) (hd : ∀ x y : K,x≠0→y≠0→x*y≠0)
    (desc : ∀ {a b : Nat} {W : List Nat}, (∀s∈a::b::W,0<s) →
      Eulerian K A.elems.length (a::b::W) → Eulerian K A.elems.length (b::W))
    {W : List Nat} (ne : W≠[]) (positive : ∀s∈W,0<s) (he : Eulerian K A.elems.length W) :
    ∃ i n, Family p A.elems.length i n W :=
  family_of_eulerian hp.1 hq eq (degree_bounds_of_suffix A hp hq eq hOne hd desc) ne positive he

private def coeffs (F : Rows K) : Nat → Terms K
  | 0=>[(0,F 0)]
  | b+1=>(b+1,F (b+1))::coeffs F b

omit [CutoffRing K] in
private theorem coeffs_le (F : Rows K) (b : Nat) (t : Nat×Series K) (m : t∈coeffs F b) : t.1≤b := by
  induction b with
  | zero => simp [coeffs] at m; subst t; exact Nat.le_refl _
  | succ b ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_refl _
    · exact Nat.le_step (ih h)

private theorem rows_coeffs (F : Rows K) (b i : Nat) : rows (coeffs F b) i=if i≤b then F i else 0 := by
  induction b with
  | zero =>
    change (if i=0 then F 0 else 0)+0=_
    by_cases e : i=0 <;> simp [e,show (i≤0)↔i=0 by omega,add_zero]
  | succ b ih =>
    rw [coeffs,rows,ih]
    by_cases e : i=b+1
    · subst i; rw [if_pos rfl,if_neg (by omega),if_pos (Nat.le_refl _),add_zero]
    · rw [if_neg e,zero_add]; by_cases h : i≤b <;> simp [h,show (i≤b+1)↔i≤b by omega]

private def tensorTerms (g h : Terms K) : Terms K :=
  g.flatMap (fun (s,c)=>h.map (fun (t,d)=>(s+t,c*d)))

def rowProduct (F G : Rows K) (b c : Nat) : Rows K := rows (tensorTerms (coeffs F b) (coeffs G c))

private theorem tensor_le {b c : Nat} (g h : Terms K) (bg : ∀t∈g,t.1≤b) (bh : ∀t∈h,t.1≤c) :
    ∀ t∈tensorTerms g h,t.1≤b+c := by
  intro t ht
  obtain ⟨⟨s,z⟩,sg,m⟩:=List.mem_flatMap.mp ht
  obtain ⟨⟨v,x⟩,vh,rfl⟩:=List.mem_map.mp m
  exact Nat.add_le_add (bg _ sg) (bh _ vh)

theorem rowProduct_support (F G : Rows K) (b c i : Nat) (h : b+c<i) : rowProduct F G b c i=0 :=
  rows_support _ _ (tensor_le _ _ (coeffs_le F b) (coeffs_le G c)) _ h

theorem rowProduct_bounded (F G : Rows K) {m n : Nat} (b c : Nat) (f : ∀i,Bounded (F i) m)
    (g : ∀i,Bounded (G i) n) : ∃M,∀i,Bounded (rowProduct F G b c i) M := by
  have cb {R : Rows K} {U : Nat} (h : ∀i,Bounded (R i) U) (B : Nat) (z : Nat×Series K) (mem : z∈coeffs R B) :
      Bounded z.2 U := by
    induction B with
    | zero => simp [coeffs] at mem; subst z; exact h 0
    | succ B ih => rcases List.mem_cons.mp mem with rfl|m; exact h _; exact ih m
  apply rows_bounded
  intro t ht
  obtain ⟨⟨s,z⟩,sg,mh⟩:=List.mem_flatMap.mp ht
  obtain ⟨⟨v,x⟩,vh,rfl⟩:=List.mem_map.mp mh
  exact ⟨m+n,bounded_mul (cb f b _ sg) (cb g c _ vh)⟩

private theorem eval_tensor (F G H : Nat→Series K→R) (g h : Terms K)
    (fact : ∀t∈g,∀s∈h,H (t.1+s.1) (t.2*s.2)=F t.1 t.2*G s.1 s.2) :
    evalList H (tensorTerms g h)=evalList F g*evalList G h := by
  induction g with
  | nil => exact (zero_mul _).symm
  | cons t gs ih =>
    obtain ⟨s,c⟩:=t
    change evalList H (h.map _++tensorTerms gs h)=_
    rw [eval_append,eval_map,ih (fun t ht=>fact t (List.mem_cons_of_mem _ ht)),evalList,add_mul]
    congr 1
    exact eval_factor _ G (F s c) h (fun t ht=>fact (s,c) (List.mem_cons_self ..) t ht)

private theorem safe {q w b : Nat} (hq : 1<q) (bal : (q-1)*b≤q*w) (n : Nat) :
    b*(q^n-1)≤w*ellDegree q n := by
  apply Nat.le_of_mul_le_mul_left (c:=q-1) _ (by omega)
  calc
    _ = ((q-1)*b)*(q^n-1) := by ac_rfl
    _ ≤ (q*w)*(q^n-1) := Nat.mul_le_mul_right _ bal
    _ = w*((q-1)*ellDegree q n) := by rw [geom_shift hq]; ac_rfl
    _ = _ := by ac_rfl

theorem product_term_mul {q u w b c : Nat} (hq : 1<q) (bf : (q-1)*b≤q*u) (bg : (q-1)*c≤q*w)
    (F G : Rows K) (n : Nat) :
    term q (u+w) (b+c) n (rowProduct F G b c)=term q u b n F*term q w c n G := by
  have fe : term q u b n F=term q u b n (rows (coeffs F b)) := term_congr (fun i hi=>by rw [rows_coeffs,if_pos hi])
  have ge : term q w c n G=term q w c n (rows (coeffs G c)) := term_congr (fun i hi=>by rw [rows_coeffs,if_pos hi])
  rw [fe,ge,list_term _ (coeffs_le F b),list_term _ (coeffs_le G c),rowProduct,
      list_term _ (tensor_le _ _ (coeffs_le F b) (coeffs_le G c))]
  apply eval_tensor
  intro t tl s sl
  have a:=safe hq (Nat.le_trans (Nat.mul_le_mul_left (q-1) (coeffs_le F b t tl)) bf) n
  have e:=safe hq (Nat.le_trans (Nat.mul_le_mul_left (q-1) (coeffs_le G c s sl)) bg) n
  have split : (u+w)*ellDegree q n-(t.1+s.1)*(q^n-1)=(u*ellDegree q n-t.1*(q^n-1))+(w*ellDegree q n-s.1*(q^n-1)) := by
    rw [Nat.add_mul,Nat.add_mul]; omega
  rw [pow_sum,split,X_add]; ac_rfl

theorem product_norm_mul {q u w b c B' : Nat} (bf : (q-1)*b≤q*u) (bg : (q-1)*c≤q*w)
    (hi : b+c≤B') (F G : Rows K) (j : Nat) :
    normalize q (u+w) j (rowProduct F G b c) B'=
      normalize q u j F b*normalize q w j G c := by
  have fe : normalize q u j F b=normalize q u j (rows (coeffs F b)) b :=
    Multiplicity.norm_congr _ _ _ _ (fun i hi=>by rw [rows_coeffs,if_pos hi])
  have ge : normalize q w j G c=normalize q w j (rows (coeffs G c)) c :=
    Multiplicity.norm_congr _ _ _ _ (fun i hi=>by rw [rows_coeffs,if_pos hi])
  rw [fe,ge,list_norm _ _ _ _ _ (coeffs_le F b),list_norm _ _ _ _ _ (coeffs_le G c),rowProduct,
      list_norm _ _ _ _ _ (fun t ht=>Nat.le_trans (tensor_le _ _ (coeffs_le F b) (coeffs_le G c) t ht) hi)]
  apply eval_tensor
  intro t tl s sl
  have a:=Nat.le_trans (Nat.mul_le_mul_left (q-1) (coeffs_le F b t tl)) bf
  have e:=Nat.le_trans (Nat.mul_le_mul_left (q-1) (coeffs_le G c s sl)) bg
  have split : q*(u+w)-(q-1)*(t.1+s.1)=(q*u-(q-1)*t.1)+(q*w-(q-1)*s.1) := by
    rw [Nat.mul_add,Nat.mul_add]; omega
  rw [split,Nat.add_mul,X_add,pow_sum]
  have bm (a b : Series K) : B (a*b)=B a*B b := CarlitzSubspace.constants.mul ..
  simp only [bm]; ac_rfl

end MZV.Carlitz.Analytic.ProductCharts
