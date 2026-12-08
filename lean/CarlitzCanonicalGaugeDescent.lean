import CarlitzCanonicalComplement

/-! Deflating the canonical factors by retaining coefficients of q-divisible powers. -/
namespace MZV.CarlitzCanonical
open CutoffRing Thakur Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace CarlitzInterpolation
  CarlitzInterpolationAmbient ValueAlgebra Joint WordCuts
open MZV.Carlitz.Analytic (Bounded bounded_mul bounded_add)

variable {R : Type u} [CutoffRing R]

def decimate (q : Nat) (F : Series R) : Series R := ⟨fun i => F.coeff (q*i)⟩

theorem decimate_spread {q : Nat} (hq : 0<q) (F : Series R) : decimate q (spread q F)=F := by
  apply Series.ext;funext i
  change (if (q*i)%q=0 then F.coeff ((q*i)/q) else 0)=_
  rw [Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ hq]

theorem decimate_node {q : Nat} (hq : 0<q) (k : Nat) (T : R) (F : Series R) :
    decimate q (nodeFactor (q*k) T*F)=nodeFactor k T*decimate q F := by
  apply Series.ext;funext i
  change (nodeFactor (q*k) T*F).coeff (q*i)=_
  rw [node_coeff,node_coeff]
  by_cases h : k≤i
  · rw [if_pos h,if_pos (Nat.mul_le_mul_left q h),←Nat.mul_sub];rfl
  · rw [if_neg h,if_neg (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le h) hq))];rfl

theorem spread_node {q : Nat} (hq : 0<q) (k : Nat) (T : R) (F : Series R) :
    spread q (nodeFactor k T*F)=nodeFactor (q*k) T*spread q F := by
  apply Series.ext;funext n
  by_cases div : n%q=0
  · have split : q*(n/q)=n := by have := Nat.mod_add_div n q;omega
    have eq := congrArg (fun H : Series R => H.coeff (n/q)) (decimate_node hq k T (spread q F))
    rw [decimate_spread hq] at eq
    change (nodeFactor (q*k) T*spread q F).coeff (q*(n/q))=_ at eq
    change (if n%q=0 then (nodeFactor k T*F).coeff (n/q) else 0)=_
    dsimp only at eq
    rw [if_pos div,←eq,split]
  · change (if n%q=0 then _ else 0)=_
    rw [if_neg div,node_coeff]
    have zero : (spread q F).coeff n=0 := if_neg div
    rw [zero,mul_zero]
    by_cases hi : q*k≤n
    · have no : ¬q∣n-q*k := fun h => div (Nat.mod_eq_zero_of_dvd
          ((Nat.sub_add_cancel hi) ▸ Nat.dvd_add h (Nat.dvd_mul_right _ _)))
      rw [if_pos hi,show (spread q F).coeff (n-q*k)=0 from if_neg (fun h => no (Nat.dvd_of_mod_eq_zero h)),
        sub_eq_add_neg,add_neg]
    · rw [if_neg hi,sub_eq_add_neg,add_neg]

theorem cancel_node_unit {k : Nat} (pk : 0<k) {T : R} (inv : ∃ w,w*T=1) {F G : Series R}
    (eq : nodeFactor k T*F=nodeFactor k T*G) : F=G := by
  obtain ⟨w,hw⟩ := inv
  apply Series.ext;funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := congrArg (fun Z : Series R => Z.coeff n) eq
    dsimp only at h;rw [node_coeff,node_coeff] at h
    have same : (if k≤n then F.coeff (n-k) else 0)=(if k≤n then G.coeff (n-k) else 0) := by
      by_cases le : k≤n <;> simp only [le,if_false,if_true]
      exact ih (n-k) (by omega)
    rw [same,sub_eq_add_neg,sub_eq_add_neg] at h
    have v := congrArg (w*·) (add_cancel h)
    change w*(T*F.coeff n)=w*(T*G.coeff n) at v
    simpa only [←mul_assoc,hw,one_mul] using v

abbrev isPoly (F : Series R) := ∃ n,Bounded F n

theorem isPoly_add {F G : Series R} (f : isPoly F) (g : isPoly G) : isPoly (F+G) := by
  obtain ⟨a,ba⟩ := f;obtain ⟨b,bb⟩ := g
  exact ⟨a+b,bounded_add (fun i hi => ba i (by omega)) (fun i hi => bb i (by omega))⟩

theorem isPoly_mul {F G : Series R} (f : isPoly F) (g : isPoly G) : isPoly (F*G) := by
  obtain ⟨a,ba⟩ := f;obtain ⟨b,bb⟩ := g;exact ⟨a+b,bounded_mul ba bb⟩

theorem isPoly_node (B : Nat) (T : R) : isPoly (nodeFactor B T) := by
  have h := bound_node B T (1:Series R) (MZV.Carlitz.Analytic.bounded_X 0)
  rw [mul_one] at h;exact ⟨_,h⟩

theorem isPoly_decimate {q : Nat} (qpos : 0<q) {F : Series R} (h : isPoly F) : isPoly (decimate q F) := by
  obtain ⟨d,bd⟩ := h;exact ⟨d,fun i hi => bd (q*i) (Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left _ qpos))⟩

theorem drop_degree {m k : Nat} (pk : 0<k) (T : R) {F : Series R} (pF : isPoly F)
    (bd : Bounded (nodeFactor k T*F) (m+k)) : Bounded F m := by
  by_cases z : F=0
  · rw [z];intro n _;rfl
  obtain ⟨d,bf⟩ := pF
  obtain ⟨l,_,bound,nz⟩ := last_nonzero F d bf z
  have le : l≤m := Nat.le_of_not_gt (fun h => last_node pk T F bound nz (bd _ (by omega : m+k<l+k)))
  exact fun n hn => bound n (by omega)

def tower (q B : Nat) (T : R) : Nat → Series R
  | 0 => 1
  | n+1 => nodeFactor (B*q^(n+1)) T*tower q B T n

def removed (q B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => removed q B n+B*q^n

theorem canonical_gauge_descent {q B : Nat} (hq : 0<q) (pB : 0<B) (T : R) (unit : ∃ w,w*T=1)
    (A D : Series R) (polyA : isPoly A) (polyD : isPoly D) (r m : Nat) (F : Series R)
    (bd : Bounded F (m+removed q B r))
    (eq : spread q F=nodeFactor (B*q^r) T*(A*F)+tower q B T r*D) :
    ∃ b : Series R,Bounded b m ∧ spread q b=nodeFactor B T*(A*b)+D := by
  letI : Std.Associative (fun a b : Series R => a*b) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun a b : Series R => a*b) := ⟨mul_comm⟩
  induction r generalizing F with
  | zero => exact ⟨F,bd,by simpa only [Nat.pow_zero,Nat.mul_one,tower,one_mul] using eq⟩
  | succ r ih =>
    let k := B*q^r
    let P := nodeFactor (q*k) T
    let H := A*F+tower q B T r*D
    let f := decimate q H
    have pow : B*q^(r+1)=q*k := by dsimp [k];rw [Nat.pow_succ];ac_rfl
    have old : spread q F=P*H := by
      rw [tower,pow] at eq
      rw [eq];change P*(A*F)+(P*tower q B T r)*D=P*(A*F+tower q B T r*D)
      rw [mul_assoc,mul_add]
    have quotient : F=nodeFactor k T*f := by
      calc
        _ = decimate q (spread q F) := (decimate_spread hq F).symm
        _ = decimate q (P*H) := congrArg (decimate q) old
        _ = _ := decimate_node hq k T H
    have pt (n : Nat) : isPoly (tower q B T n) := by
      induction n with
      | zero => exact ⟨0,MZV.Carlitz.Analytic.bounded_X 0⟩
      | succ n ih => exact isPoly_mul (isPoly_node _ _) ih
    have pf := isPoly_decimate hq (isPoly_add (isPoly_mul polyA ⟨_,bd⟩) (isPoly_mul (pt r) polyD))
    have bdf : Bounded f (m+removed q B r) := by
      apply drop_degree (Nat.mul_pos pB (Nat.pow_pos hq)) T pf
      rw [←quotient];change ∀ n,m+removed q B r+k<n → F.coeff n=0
      intro n hn;apply bd n;change m+(removed q B r+k)<n;omega
    apply ih f bdf
    apply cancel_node_unit (Nat.mul_pos hq (Nat.mul_pos pB (Nat.pow_pos hq))) unit
    change P*spread q f=P*(nodeFactor k T*(A*f)+tower q B T r*D)
    calc
      _ = spread q F := by rw [quotient,spread_node hq]
      _ = P*(A*F+tower q B T r*D) := old
      _ = _ := by rw [quotient,show A*(nodeFactor k T*f)=nodeFactor k T*(A*f) by ac_rfl]

theorem tower_window (q B : Nat) (T : R) (r : Nat) :
    tower q B T r=window q (q*B) (Lift T) (X 1) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [tower,ih,window_last,Xpow,Nat.one_mul,
      show q*B*q^r=B*q^(r+1) by rw [Nat.pow_succ];ac_rfl,mul_comm]
    rfl

theorem removed_weight {q : Nat} (hq : 1<q) (B r : Nat) : (q-1)*removed q B r+B=B*q^r := by
  induction r with
  | zero => simp [removed]
  | succ r ih =>
    rw [removed,Nat.mul_add,Nat.pow_succ]
    calc
      _ = ((q-1)*removed q B r+B)+(q-1)*(B*q^r) := by omega
      _ = q*(B*q^r) := by rw [ih,Nat.add_comm,←Nat.succ_mul];congr 1;omega
      _ = _ := by ac_rfl

theorem node_power {p : Nat} (F : Frobenius (Series R) p) (t : R) {h : Nat} (power : ∃ j,h=p^j) :
    powK (nodeFactor 1 t) h=nodeFactor h (powK t h) := by
  obtain ⟨j,rfl⟩ := power
  change powK (Lift t-X 1) (p^j)=Lift (powK t (p^j))-X (p^j)
  rw [←iterate_power,iter_sub F,iterate_power,iterate_power,Xpow,Nat.one_mul,←constants.pow]

variable {K : Type v} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local instance : CutoffRing (Coefficient one dom) := ambientRing one dom

/-- The canonical suffix weight and finite cutoffs identify the common
ordinary polynomial used in the unreduced mixed lifting equation. -/
theorem suffix_polynomial (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B : Nat} (powB : ∃ j,B=p^j) (r : Nat) :
    let q := A.elems.length; let N := nodes one dom hq; let V := B*q^r; let T := powK N.t V;
    ∃ c, fixedProduct q B T N.t r*c=1 ∧ ∀ n,
      powK (ell N n) (V-B)*(incl one dom).cast (cutoff (powerSum A) n (suffix q B r))=
      c*window q (q*B) T (iterate q N.t n) r := by
  let q := A.elems.length
  let N := nodes one dom hq
  let T := powK N.t (B*q^r)
  let d := fixedProduct q B T N.t r
  obtain ⟨c,unit⟩ := fixed_unit one dom A hp size hq powB r
  refine ⟨c,unit,?_⟩
  intro n
  have eq := suffix_cutoff one dom A hp size hq powB r n
  let U := powK (ell N n) (B*q^r-B)*(incl one dom).cast (cutoff (powerSum A) n (suffix q B r))
  change d*powK (ell N n) (B*q^r-B)*_=window q (q*B) T (iterate q N.t n) r at eq
  rw [mul_assoc] at eq
  change d*c=1 at unit
  change U=c*window q (q*B) T (iterate q N.t n) r
  rw [←eq,←mul_assoc,mul_comm c,unit,one_mul]

/-- From the ordinary, unreduced complementary lifting equation to
separation. The moving root-product descent is proved by decimation. -/
theorem separated_of_unreduced_mixed (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length) {B g h m t : Nat} (hg : ∃ s,g=p^s) (hh : ∃ s,h=p^s)
    (k l : Nat) (sg : B=A.elems.length^(k+1)*g) (sh : B=A.elems.length^(l+1)*h) (gh : g<h) (hb : h<B)
    (r j i : Nat) (headG : j+1=t+g) (headH : i+1=t+h) (evenG : A.elems.length-1∣j+1)
    (evenH : A.elems.length-1∣i+1) (pt : 0<t) (mB : m<B) (balance : A.elems.length*m=m+t+B)
    (u : Word) (pu : Positive u)
    (gauge : let q := A.elems.length;let θ := theta one dom;let N := nodes one dom hq;
      let V := B*q^r; let T := powK θ V;
      ∃ c : Coefficient one dom,fixedProduct q B T θ r*c=1 ∧
      ∃ F : Series (Coefficient one dom),Bounded F ((V+t)/(q-1)) ∧
        spread q F=powK (nodeFactor 1 θ) (V+t)*F+(Lift c*window q (q*B) (Lift T) (X 1) r)*
        (complementaryPolynomial N k l g h j i).val) :
    zeta A (u++(j+1)::word A.elems.length B g r)≠zeta A (u++(i+1)::word A.elems.length B h r) := by
  let q := A.elems.length
  let θ := theta one dom
  let N := nodes one dom hq
  let V := B*q^r
  let T := powK θ V
  let D := (complementaryPolynomial N k l g h j i).val
  let d := fixedProduct q B T θ r
  let H := powK (nodeFactor 1 θ) t
  let I := incl one dom
  have pB : 0<B := by omega
  have pv : ∃ e,V=p^e := by
    obtain ⟨a,ha⟩ := hg
    exact ⟨f*(k+1)+a+f*r,by dsimp [V,q];rw [sg,ha,size,Nat.pow_add p (f*(k+1)+a) (f*r),
      Nat.pow_add p (f*(k+1)) a,Nat.pow_mul,Nat.pow_mul]⟩
  have primeF : Frobenius (Series (Coefficient one dom)) p := ⟨hp.1,FieldFrobenius.pow_add_prime hp.1
    (FieldFrobenius.series_characteristic (scalar_characteristic one dom (characteristic_of_prime_power A one dom hp size)))
    (FieldFrobenius.series_domain (ambient_domain one dom))⟩
  have scaleWindow := tower_window q B T r
  have b : powK (nodeFactor 1 θ) V=nodeFactor V T := node_power primeF θ pv
  have cost : (V+t)/(q-1)=m+removed q B r := by
    have mstat : (q-1)*m+m=q*m := by rw [←Nat.succ_mul];congr 1;dsimp [q];omega
    have dstat := removed_weight hq B r
    change (q-1)*removed q B r+B=V at dstat
    have vEq : V+t=(q-1)*(m+removed q B r) := by rw [Nat.mul_add];change q*m=m+t+B at balance;omega
    rw [vEq,Nat.mul_div_cancel_left _ (by dsimp [q];omega)]
  obtain ⟨c,inv,F,bF,eq⟩ := gauge
  change d*c=1 at inv
  have unit : ∃ a,a*T=1 := ⟨I.cast (X V),(mul_comm ..).trans (theta_exponents one dom V)⟩
  have pH : isPoly H := by
    obtain ⟨d,bd⟩ := isPoly_node 1 θ
    exact ⟨t*d,by change Bounded (powK (nodeFactor 1 θ) t) _;rw [←series_pow];exact MZV.Carlitz.Analytic.bounded_pow bd t⟩
  let G := Lift d*F
  have bg : Bounded G (m+removed q B r) := by
    change Bounded F ((V+t)/(q-1)) at bF
    rw [cost] at bF
    exact fun n hn => by change (Lift d*F).coeff n=0;rw [lift_coeff,bF n hn,mul_zero]
  have lifted : spread q G=nodeFactor V T*(H*G)+tower q B T r*D := by
    change spread q F=powK (nodeFactor 1 θ) (V+t)*F+(Lift c*window q (q*B) (Lift T) (X 1) r)*D at eq
    rw [FieldMoments.pow_add,b,←scaleWindow] at eq
    letI : Std.Associative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun a b : Series (Coefficient one dom) => a*b) := ⟨mul_comm⟩
    have cancel : Lift d*Lift c=1 := by change constants.cast d*constants.cast c=_;rw [←constants.mul,inv,constants.one]
    rw [show G=Lift d*F from rfl,spread_scale,eq,mul_add]
    change _+_ = nodeFactor V T*(H*(Lift d*F))+_
    congr 1
    · dsimp only [H];ac_rfl
    · calc
        _ = (Lift d*Lift c)*(tower q B T r*D) := by ac_rfl
        _ = _ := by rw [cancel,one_mul]
  apply separated_of_mixed_gauge one dom A hp size hq hg hh k l sg sh gh hb r j i headG headH evenG evenH pt mB balance u pu
  exact canonical_gauge_descent (q:=q) (by dsimp [q];omega) pB T unit H D pH (complementaryPolynomial N k l g h j i).property r m G bg lifted

end MZV.CarlitzCanonical
