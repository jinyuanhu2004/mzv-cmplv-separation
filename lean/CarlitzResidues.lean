import CarlitzInterpolation

namespace MZV.CarlitzResidues
open Thakur CutoffRing Carlitz CarlitzSubspace CarlitzInterpolation FiniteFieldAverage FieldMoments
variable {R : Type u} [CutoffRing R]

private theorem below_eq (n : Nat) (a b : Fin n → R) (eq : ∀ i,a i=b i) : sumBelow n a=sumBelow n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow,sumBelow,eq 0,ih _ _ (fun i => eq i.succ)]

private theorem below_zero (n : Nat) (a : Fin n → R) (az : ∀ i,a i=0) : sumBelow n a=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow,az,ih _ (fun i => az i.succ),add_zero]

private theorem below_mul (n : Nat) (a : Fin n → R) (c : R) :
    c*sumBelow n a=sumBelow n (fun i => c*a i) := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih => rw [sumBelow,sumBelow,mul_add,ih]

/-- Substitution Z ↦ c Z on formal power series. -/
def dilate (c : R) : ScalarMap (Series R) (Series R) where
  cast F := ⟨fun k => powK c k*F.coeff k⟩
  zero := by apply Series.ext;funext n;exact mul_zero _
  one := by
    apply Series.ext;funext n
    cases n with
    | zero => exact mul_one _
    | succ n => exact mul_zero _
  add _ _ := by apply Series.ext;funext n;exact mul_add .. 
  mul F G := by
    apply Series.ext;funext n
    change powK c n*sumBelow (n+1) (fun i => F.coeff i.val*G.coeff (n-i.val))=sumBelow (n+1)
      (fun i => (powK c i.val*F.coeff i.val)*(powK c (n-i.val)*G.coeff (n-i.val)))
    rw [below_mul]
    apply below_eq
    intro i
    have e : i.val+(n-i.val)=n := by omega
    change powK c n*(F.coeff _*G.coeff _)=(_*_)*(_*_)
    rw [show powK c n=powK c i.val*powK c (n-i.val) from
      (congrArg (powK c) e.symm).trans (FieldMoments.pow_add ..)]
    letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
    letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
    ac_rfl

theorem dilate_lift (c v : R) : (dilate c).cast (Lift v)=Lift v := by
  apply Series.ext;funext n
  cases n with
  | zero => exact one_mul _
  | succ n => exact mul_zero _

theorem dilate_x (c : R) : (dilate c).cast (X 1)=Lift c*X 1 := by
  apply Series.ext;funext n
  change powK c n*((X 1 : Series R).coeff n)=(monomial 0 c*X 1).coeff n
  rw [monomial_mul_coeff,
    if_pos (Nat.zero_le _),Nat.sub_zero]
  change powK c n*(if n=1 then 1 else 0)=c*(if n=1 then 1 else 0)
  by_cases e : n=1
  · subst n;rw [powK,powK,mul_one]
  · simp only [if_neg e,mul_zero]

def supported (e r : Nat) (a : Series R) := ∀ k, k%e≠r%e → a.coeff k=0

def part (e r : Nat) (a : Series R) : Series R := ⟨fun k => if k%e=r%e then a.coeff k else 0⟩

theorem support_mul {e i j : Nat} {a b : Series R} (ha : supported e i a) (hb : supported e j b) :
    supported e (i+j) (a*b) := by
  intro k nk
  apply below_zero
  intro t
  by_cases h : t.val%e=i%e
  · have nh : (k-t.val)%e≠j%e := by
      intro he
      have v : t.val+(k-t.val)=k := by omega
      apply nk
      calc
        _ = (t.val+(k-t.val))%e := congrArg (·%e) v.symm
        _ = _ := by rw [Nat.add_mod,h,he,←Nat.add_mod]
    rw [hb _ nh,mul_zero]
  · rw [ha _ h,zero_mul]

theorem support_one (e : Nat) : supported e 0 (1:Series R) := by
  intro k h
  exact if_neg (fun z => h (congrArg (·%e) z))

theorem support_pow {e : Nat} {a : Series R} (ha : supported e 1 a) (k : Nat) :
    supported e k (powK a k) := by
  induction k with
  | zero => exact support_one _
  | succ k ih => simpa only [Nat.add_comm 1 k] using support_mul ha ih

theorem support_add {e r : Nat} {a b : Series R} (ha : supported e r a) (hb : supported e r b) :
    supported e r (a+b) := fun k hk => by change a.coeff k+b.coeff k=0;rw [ha k hk,hb k hk,add_zero]

theorem part_support {e r : Nat} {a : Series R} (ha : supported e r a) : part e r a=a := by
  apply Series.ext;funext k
  change (if _ then _ else _)=_
  split
  · rfl
  · rename_i n;exact (ha k n).symm

theorem part_other {e r s : Nat} (ne : r%e≠s%e) {a : Series R} (ha : supported e s a) :
    part e r a=0 := by
  apply Series.ext;funext k;change (if k%e=r%e then a.coeff k else 0)=0
  split
  · rename_i h;exact ha k (fun z => ne (h.symm.trans z))
  · rfl

theorem part_add (e r : Nat) (a b : Series R) : part e r (a+b)=part e r a+part e r b := by
  apply Series.ext;funext k;change (if _ then _+_ else _)=((if _ then _ else _)+(if _ then _ else _))
  by_cases h : k%e=r%e <;> simp only [h,if_true,if_false,add_zero]

theorem part_mul_zero {e r : Nat} {a : Series R} (ha : supported e 0 a) (b : Series R) :
    part e r (a*b)=a*part e r b := by
  apply Series.ext;funext k
  by_cases h : k%e=r%e
  · change (if _ then _ else _)=_
    rw [if_pos h]
    apply below_eq (k+1) (fun i => a.coeff i.val*b.coeff (k-i.val)) (fun i => a.coeff i.val*(part e r b).coeff (k-i.val))
    intro t
    change a.coeff t.val*b.coeff (k-t.val)=a.coeff t.val*(if _ then _ else _)
    by_cases z : t.val%e=0%e
    · have rel : (k-t.val)%e=k%e := by
        have ad := congrArg (·%e) (show t.val+(k-t.val)=k by omega)
        simpa only [Nat.add_mod t.val (k-t.val) e,z,Nat.zero_mod,Nat.zero_add,Nat.mod_mod] using ad
      rw [if_pos (rel.trans h)]
    · rw [ha _ z,zero_mul,zero_mul]
  · change (if _ then _ else _)=_
    rw [if_neg h]
    symm
    apply below_zero
    intro t
    change a.coeff t.val*(if _ then _ else _)=0
    by_cases z : t.val%e=0%e
    · have rel : (k-t.val)%e=k%e := by
        have ad := congrArg (·%e) (show t.val+(k-t.val)=k by omega)
        simpa only [Nat.add_mod t.val (k-t.val) e,z,Nat.zero_mod,Nat.zero_add,Nat.mod_mod] using ad
      rw [if_neg (fun eq => h (rel.symm.trans eq)),mul_zero]
    · rw [ha _ z,zero_mul]

theorem q_mod {q : Nat} (hq : 1<q) (i : Nat) : q^i%(q-1)=1%(q-1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : q=1+(q-1)*1 := by rw [Nat.mul_one];omega
    have h : q%(q-1)=1%(q-1) := (congrArg (·%(q-1)) eq).trans (Nat.add_mul_mod_self_left ..)
    rw [Nat.pow_succ,Nat.mul_mod,ih,h,←Nat.mul_mod,Nat.one_mul]

theorem support_E {q : Nat} (hq : 1<q) (N : Nodes R q) (y : R) (r : Nat) :
    supported (q-1) 1 (linear q (g (mapNodes constants N) (Lift y)) (X 1) r) := by
  induction r with
  | zero => exact fun k _ => rfl
  | succ r ih =>
    apply support_add ih
    intro k bad
    change (g (mapNodes constants N) (Lift y) r*iterate q (X 1) r).coeff k=0
    rw [←map_g constants N y r,iterate_power,Xpow,Nat.one_mul]
    change (monomial 0 (g N y r)*monomial (q^r) (1:R)).coeff k=0
    rw [monomial_mul_coeff,if_pos (Nat.zero_le _),Nat.sub_zero]
    change _*(if k=q^r then 1 else 0)=0
    rw [if_neg (fun eq => bad ((congrArg (·%(q-1)) eq).trans (q_mod hq r))),mul_zero]

def geometric (s : Series R) (n : Nat) := degreeSum (powK s) n

theorem geometric_identity (s : Series R) (n : Nat) : (1-s)*geometric s n=1-powK s n := by
  induction n with
  | zero => change (1-s)*0=1-1;rw [mul_zero,sub_eq_add_neg,add_neg]
  | succ n ih =>
    change (1-s)*(geometric s n+powK s n)=_
    rw [mul_add,ih,sub_mul,one_mul,sub_chain] ; rfl

private theorem part_geom_low {e : Nat} (he : 0<e) {s : Series R} (hs : supported e 1 s) (m : Nat)
    (hm : m≤e-1) : part e (e-1) (geometric s m)=0 := by
  induction m with
  | zero => apply Series.ext;funext k;change (if _ then (0:R) else 0)=0;split <;> rfl
  | succ m ih =>
    change part e (e-1) (geometric s m+powK s m)=0
    rw [part_add,ih (by omega),part_other _ (support_pow hs m),add_zero]
    rw [Nat.mod_eq_of_lt (by omega : e-1<e),Nat.mod_eq_of_lt (by omega : m<e)]
    omega

private theorem part_geom {e : Nat} (he : 0<e) {s : Series R} (hs : supported e 1 s) :
    part e (e-1) (geometric s e)=powK s (e-1) := by
  have eq : geometric s e=geometric s (e-1)+powK s (e-1) := by
    have h : e-1+1=e := by omega
    exact (congrArg (geometric s) h.symm).trans rfl
  rw [eq,part_add,part_geom_low he hs _ (Nat.le_refl _),part_support (support_pow hs _),zero_add]

theorem projected_reciprocal {e : Nat} (he : 0<e) {s M : Series R} (hs : supported e 1 s)
    (unit : (1-s)*M=1) :
    (1-powK s e)*part e (e-1) M=powK s (e-1) := by
  letI : Std.Associative (fun x y : Series R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Series R => x*y) := ⟨mul_comm⟩
  have eq : (1-powK s e)*M=geometric s e := by
    rw [←geometric_identity]
    calc
      _ = geometric s e*((1-s)*M) := by ac_rfl
      _ = _ := by rw [unit,mul_one]
  have sp : supported e 0 ((1:Series R)-powK s e) := by
    intro k ne
    change (1:Series R).coeff k-(powK s e).coeff k=0
    rw [support_one e k ne,support_pow hs e k (by simpa using ne),sub_eq_add_neg,neg_zero,add_zero]
  rw [←part_mul_zero sp,eq,part_geom he hs]

def unitInverseCoeff (a : Series R) (n : Nat) : R :=
  match n with
  | 0 => 1
  | j+1 => -sumBelow (j+1) (fun i => a.coeff (i.val+1)*unitInverseCoeff a (j-i.val))
termination_by n
decreasing_by omega

def unitInverse (a : Series R) : Series R := ⟨unitInverseCoeff a⟩

theorem unit_inverse {a : Series R} (ha : a.coeff 0=1) : a*unitInverse a=1 := by
  apply Series.ext;funext n
  cases n with
  | zero => rw [mul_constant,ha,one_mul];exact unitInverseCoeff.eq_1 a
  | succ n =>
    change a.coeff 0*unitInverseCoeff a (n+1)+sumBelow (n+1)
      (fun i => a.coeff (i.val+1)*unitInverseCoeff a (n+1-(i.val+1)))=0
    rw [ha,one_mul,unitInverseCoeff]
    simp only [Nat.add_sub_add_right,left_neg]

theorem cancel_unit {a b c : Series R} (ha : a.coeff 0=1) (eq : a*b=a*c) : b=c := by
  have h := congrArg (unitInverse a*·) eq
  change unitInverse a*(a*b)=unitInverse a*(a*c) at h
  simpa only [←mul_assoc,mul_comm (unitInverse a) a,unit_inverse ha,one_mul] using h

end MZV.CarlitzResidues

