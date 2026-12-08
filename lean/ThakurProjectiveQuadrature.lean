import ThakurTwoNodeObstruction
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

private theorem cancel_monomial (hd : DomainLaw K) {s a b : K} (nz:s≠0) (eq:s*a=s*b) : a=b:=by
  by_cases e:a-b=0
  · rw [←sub_plus a b,e,zero_add]
  · exact False.elim (hd _ _ nz e (by rw [mul_sub,eq,sub_eq_add_neg,add_neg]))

private theorem trace_scaled (A : Alphabet K) (hd : DomainLaw K) {s:K} (nz:s≠0) (n:Nat) (f:List K→R) :
    trace (monics A n) (fun l=>f (l.map (s*·)))=trace (monics A n) f := by
  induction n generalizing f with
  | zero=>rfl
  | succ n ih=>
    rw [monics_front,monics_front]
    let v:=fun a=>trace (monics A n) (fun l=>f (a::l))
    have e (a : K) : trace (monics A n) (fun l=>f ((a::l).map (s*·)))=v (s*a):=ih (fun l=>f (s*a::l))
    rw [trace_congr _ _ _ (fun a _=>e a),←trace_map]
    exact trace_perm (map_perm A (s*·) (cancel_monomial hd nz)) v

private theorem coeff_scaled (C : ScalarMap K R) (t:R) (s:K) (l:List K) :
    coeffPoly C t (l.map (s*·))=C.cast s*coeffPoly C t l := by
  induction l with
  | nil=>exact (mul_zero _).symm
  | cons a l ih=>
    rw [List.map_cons,coeffPoly,coeffPoly,C.mul,ih,mul_add];congr 1;ac_rfl

private theorem on_zero (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length)
    (C : ScalarMap K R) (F:K→R) (u v:R) (z:F 0=u) (nz:∀a:K,a≠0→F a=v) :
    trace A.elems F=u-v := by
  classical
  let e:=A.elems.length-1
  let delta:=fun a:K=>if a=0 then u else (0:R)
  have de (ls:List K) (nd:ls.Nodup) (m:(0:K)∈ls) : trace ls delta=u := by
    induction ls with
    | nil=>simp at m
    | cons a ls ih=>
      obtain ⟨nm,nn⟩:=List.nodup_cons.mp nd
      rcases List.mem_cons.mp m with eq|im
      · subst a;change delta 0+trace ls delta=u
        have zz:trace ls delta=0:=(trace_congr ls _ _ (fun b mem=>by have ne:b≠0:=fun h=>nm (h ▸ mem);exact if_neg ne)).trans (trace_zero ls)
        rw [zz,add_zero];exact if_pos rfl
      · have ne:a≠0:=fun h=>nm (h ▸ im)
        change delta a+trace ls delta=u
        rw [show delta a=0 from if_neg ne,zero_add,ih nn im]
  have eq (a:K) : F a=delta a+v*C.cast (powK a e) := by
    by_cases ca:a=0
    · subst a;rw [z,show delta 0=u from if_pos rfl,pow_zero_base (by dsimp only [e];omega),C.zero,mul_zero,add_zero]
    · rw [nz a ca,show delta a=0 from if_neg ca,fermat A one hd ca,C.one,mul_one,zero_add]
  rw [trace_congr _ _ _ (fun a _=>eq a),trace_add,de _ A.nodup (A.complete 0),trace_mul,trace_cast]
  change u+v*C.cast (moment A e)=u-v
  rw [moment_formula A hq one hd,if_pos ⟨by dsimp only [e];omega,Nat.dvd_refl _⟩,C.neg,C.one,mul_neg,mul_one,sub_eq_add_neg]

/-- A scale-invariant function on a finite vector space is determined on
each nonzero line by its monic representative; the q−1 copies sum to −1. -/
theorem projective_trace (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (hq:1<A.elems.length)
    (C : ScalarMap K R) (t:R) (F:R→R) (inv:∀s:K,s≠0→∀y:R,F (C.cast s*y)=F y) (n:Nat) :
    trace (monics A n) (fun l=>F (coeffPoly C t l)) =
      F 0-degreeSum (fun d=>trace (monics A d) (fun l=>F (powK t d+coeffPoly C t l))) n := by
  induction n with
  | zero=>change F 0+0=F 0-0;rw [add_zero,sub_eq_add_neg,neg_zero,add_zero]
  | succ n ih=>
    rw [monics_end]
    let u:=trace (monics A n) (fun l=>F (coeffPoly C t l))
    let v:=trace (monics A n) (fun l=>F (powK t n+coeffPoly C t l))
    have h:=on_zero A one hd hq C (fun z=>trace (monics A n) (fun l=>F (coeffPoly C t (l++[z])))) u v (by
      apply trace_congr;intro l _;rw [coeffPoly_snoc,C.zero,mul_zero,add_zero]) (by
      intro s ns
      change trace (monics A n) (fun l=>F (coeffPoly C t (l++[s])))=v
      rw [←trace_scaled A hd ns n (fun l=>F (coeffPoly C t (l++[s])))]
      apply trace_congr;intro l hl
      have len: l.length=n:=(mem_monics ..).1 hl
      rw [coeffPoly_snoc,List.length_map,len,coeff_scaled,mul_comm (powK t n),←mul_add,inv s ns,add_comm])
    rw [h,degreeSum];change u-v=F 0-(_+v)
    dsimp only [u];rw [ih,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
    rw [add_assoc];congr 1;apply neg_unique
    letI : Std.Associative (fun a b:R=>a+b):=⟨add_assoc⟩
    letI : Std.Commutative (fun a b:R=>a+b):=⟨add_comm⟩
    have elim (a b:R) : (-a+ -b)+(a+b)=0:=by
      calc _ = (a+ -a)+(b+ -b) := by ac_rfl
           _ = 0 := by rw [add_neg,add_neg,add_zero]
    exact elim .. 

/-- Summing a polynomial of degree below q^n−1 over the whole
finite vector space annihilates it, including the constant term. -/
theorem low_degree_trace (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (fs:Frobenius (Series R) A.elems.length) (N:Nodes R A.elems.length) (C:ScalarMap K R)
    (n d:Nat) (lo:d<A.elems.length^n-1) (P:Poly R) (bd:Bounded P.val d) :
    trace (monics A n) (fun l=>(Polynomial.evaluate (coeffPoly C N.t l)).cast P)=0 := by
  have exch {X : Type u} (L:List X) (m:Nat) (f:Nat→X→R) : trace L (fun a=>degreeSum (fun i=>f i a) m)=degreeSum (fun i=>trace L (f i)) m:=by
    induction m with
    | zero=>exact trace_zero L
    | succ m ih=>change trace L (fun a=>degreeSum (fun i=>f i a) m+f m a)=degreeSum (fun i=>trace L (f i)) m+trace L (f m);rw [trace_add,ih]
  calc
    _ = trace (monics A n) (fun l=>valueAt (coeffPoly C N.t l) P.val d):=by
      apply trace_congr;intro l _;exact Polynomial.value_eq _ P bd
    _ = degreeSum (fun i=>trace (monics A n) (fun l=>P.val.coeff i*powK (coeffPoly C N.t l) i)) (d+1) :=exch .. 
    _ = degreeSum (fun _=>0) (d+1):=by
      apply same_sum;intro i hi;rw [trace_mul]
      have v:=positive_affine_moment_zero A one hd fs N C 0 n i (by omega)
      simp only [zero_add] at v;rw [v,mul_zero]
    _ = 0:=by
      have z (m:Nat) : degreeSum (fun _=>(0:R)) m=0:=by induction m with | zero=>rfl | succ m ih=>rw [degreeSum,ih,add_zero]
      exact z _

end MZV.ThakurGauss
