import CarlitzSubspace

namespace MZV.CarlitzSubspace

open CutoffRing Thakur FieldMoments FiniteFieldAverage
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]

theorem trace_append {α : Type s} (I J : List α) (f : α → R) :
    trace (I++J) f=trace I f+trace J f := by
  induction I with
  | nil => exact (zero_add _).symm
  | cons a I ih => change f a+trace (I++J) f=(f a+trace I f)+trace J f; rw [ih,add_assoc]

theorem trace_flat {α : Type s} {β : Type w} (I : List α) (L : α → List β) (f : β → R) :
    trace (I.flatMap L) f=trace I (fun a => trace (L a) f) := by
  induction I with
  | nil => rfl
  | cons a I ih => simp only [List.flatMap_cons,trace_append,ih];rfl

theorem trace_swap {α : Type s} {β : Type w} (I : List α) (J : List β) (f : α → β → R) :
    trace I (fun a => trace J (f a))=trace J (fun b => trace I (fun a => f a b)) := by
  induction I with
  | nil => exact (trace_zero J).symm
  | cons a I ih =>
    change trace J (f a)+trace I (fun a => trace J (f a))=_
    rw [ih,←trace_add]
    rfl

omit [CutoffRing K] in
theorem monics_front (A : Alphabet K) (d : Nat) (f : List K → R) :
    trace (monics A (d+1)) f=trace A.elems (fun a => trace (monics A d) (fun l => f (a::l))) := by
  rw [monics,trace_flat]
  apply trace_congr
  intro a _
  exact trace_map _ _ _

omit [CutoffRing K] in
theorem monics_end (A : Alphabet K) (d : Nat) (f : List K → R) :
    trace (monics A (d+1)) f=trace A.elems (fun a => trace (monics A d) (fun l => f (l++[a]))) := by
  induction d generalizing f with
  | zero => rw [monics_front];rfl
  | succ d ih =>
    rw [monics_front]
    have g (a : K) := ih (fun l => f (a::l))
    simp only [g]
    rw [trace_swap A.elems A.elems]
    apply trace_congr
    intro a _
    exact (monics_front A d (fun l => f (l++[a]))).symm

def coeffPoly (C : ScalarMap K R) (t : R) : List K → R
  | [] => 0
  | a::l => C.cast a+t*coeffPoly C t l

theorem coeffPoly_snoc (C : ScalarMap K R) (t : R) (l : List K) (a : K) :
    coeffPoly C t (l++[a])=coeffPoly C t l+powK t l.length*C.cast a := by
  induction l with
  | nil => simp only [List.nil_append,coeffPoly,List.length_nil,powK,mul_zero,add_zero,zero_add,one_mul]
  | cons b l ih => simp only [List.cons_append,coeffPoly,ih,List.length_cons,powK,mul_add,add_assoc,mul_assoc]

/-- Cleared logarithmic derivative of every finite affine subspace, on the
actual enumeration of monic coefficient lists. Scalars may live inside
any commutative coefficient ring to which the finite field maps. -/
theorem partial_fractions (A : Alphabet K) (hOne : (1:K)≠0)
    (hd : ∀ x y : K, x≠0 → y≠0 → x*y≠0) (F : Frobenius R A.elems.length)
    (C : ScalarMap K R) (t : R) (d : Nat) (b c : R) (f : List K → R)
    (hinv : ∀ l∈monics A d, (b+c*coeffPoly C t l)*f l=1) :
    P A.elems.length t d b c*trace (monics A d) f=deriv A.elems.length t c d := by
  let q := A.elems.length
  letI : Std.Associative (fun x y : R => x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : R => x*y) := ⟨mul_comm⟩
  induction d generalizing b f with
  | zero =>
    have h := hinv [] (by simp [monics])
    simpa only [P,trace,monics,List.foldr_cons,List.foldr_nil,coeffPoly,deriv,mul_zero,add_zero] using h
  | succ d ih =>
    let x := P q t d b c
    let v := iterate q c d*D q t d
    let G (a : K) := trace (monics A d) (fun l => f (l++[a]))
    let b' (a : K) := b+C.cast a*(c*powK t d)
    have inner (a : K) : (x+C.cast a*v)*G a=deriv q t c d := by
      have fixeda : powK (C.cast a) q=C.cast a := by rw [←C.pow, fixed A F.size hOne hd]
      have shift : P q t d (b' a) c=x+C.cast a*v := by
        dsimp only [b']
        rw [P_add F,P_scalar _ _ _ _ _ fixeda,P_scale q F.size]
        rfl
      rw [←shift]
      apply ih
      intro l hl
      have len := (mem_monics ..).1 hl
      have H := hinv (l++[a]) ((mem_monics ..).2 (by simp [len]))
      rw [coeffPoly_snoc,len,mul_add] at H
      have e : b+(c*coeffPoly C t l+c*(powK t d*C.cast a))=b' a+c*coeffPoly C t l := by
        dsimp [b']
        rw [show c*(powK t d*C.cast a)=C.cast a*(c*powK t d) by ac_rfl]
        rw [add_comm (c*coeffPoly C t l),←add_assoc]
      rw [e] at H
      exact H
    obtain ⟨T,hT,hs⟩ := finite_field_line C A F.size hOne hd x v
    rw [monics_end,←trace_mul]
    change trace A.elems (fun a => (powK x q-powK v (q-1)*x)*G a)=_
    calc
      _ = trace A.elems (fun a => deriv q t c d*T a) := by
        apply trace_congr
        intro a _
        rw [←hT a,←inner a]
        ac_rfl
      _ = _ := by rw [trace_mul,hs,mul_comm]; rfl

end MZV.CarlitzSubspace

