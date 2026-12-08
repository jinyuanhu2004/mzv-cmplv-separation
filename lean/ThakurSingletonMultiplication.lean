import ThakurProjectiveRatios
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open CarlitzCanonical.Polynomial (Poly)
open Carlitz.Analytic (Bounded)
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b : T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b : T=>a*b) := ⟨mul_comm⟩

/-- Projective quadrature, over all monics of degree <n. -/
theorem projective_quadrature (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (fs:Frobenius (Series R) A.elems.length) (N:Nodes R A.elems.length) (B:ScalarMap K R)
    (n D:Nat) (P:Poly R) (bd:Bounded P.val D) (lo:D<A.elems.length^n-1)
    (inv:∀s:K,s≠0→∀y:R,(Polynomial.evaluate (B.cast s*y)).cast P=(Polynomial.evaluate y).cast P) :
    degreeSum (fun d=>trace (monics A d) (fun l=>(Polynomial.evaluate (monic N B d l)).cast P)) n=(Polynomial.evaluate 0).cast P := by
  have eq:=projective_trace A one hd fs.size B N.t (fun y=>(Polynomial.evaluate y).cast P) inv n
  rw [low_degree_trace A one hd fs N B n D lo P bd] at eq
  change 0=(Polynomial.evaluate 0).cast P-degreeSum _ n at eq
  rw [←sub_plus ((Polynomial.evaluate 0).cast P) _,←eq,zero_add];rfl

theorem projectiveRatio_specialized (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K)
    (F:Frobenius R A.elems.length) (N:Nodes R A.elems.length) (B:ScalarMap K R)
    (k u n d:Nat) (hu:u≤k) (hn:d<n) (l:List K) (len:l.length=d) :
    let Nk:=mapNodes (frobMap F k) N
    (Polynomial.evaluate (monic Nk B d l)).cast (projectiveRatio Nk (iterate A.elems.length N.t u) n)=
      powK (reciprocal N d (monic N B d l)) (A.elems.length^k-A.elems.length^u) := by
  subst d
  let q:=A.elems.length
  let m:=monic N B l.length l
  let v:=reciprocal N l.length m
  let Nk:=mapNodes (frobMap F k) N
  let mk:=monic Nk B l.length l
  have fix (a:K):powK (B.cast a) q=B.cast a:=by rw [←B.pow,fixed A F.size one hd]
  have hmap (i:Nat) : monic (mapNodes (frobMap F i) N) B l.length l=powK m (q^i):=by
    rw [←monic_map F N B fix];exact iterate_power ..
  have unit:m*v=1:=(times_reciprocal F N _ _).trans (monic_one A one hd F N B _ rfl)
  have ux : mk*powK v (q^k)=1:=by rw [show mk=powK m (q^k) from hmap k,←pow_mul,unit,pow_one_base]
  have tr:=projectiveRatio_monic A one hd F Nk B (iterate q N.t u) l n hn
  have tr':mk*(Polynomial.evaluate mk).cast (projectiveRatio Nk (iterate q N.t u) n)=powK m (q^u):=
    tr.trans (hmap u)
  change (Polynomial.evaluate mk).cast _=powK v (q^k-q^u)
  have le:=Nat.pow_le_pow_right (show 0<q by have:=F.size;omega) hu
  have rhs:mk*powK v (q^k-q^u)=powK m (q^u):=by
    rw [show mk=powK m (q^k) from hmap k,show q^k=q^u+(q^k-q^u) from by omega] <;> try done
    rw [FieldMoments.pow_add,show q^u+(q^k-q^u)-q^u=q^k-q^u by omega,mul_assoc,←pow_mul,unit,pow_one_base,mul_one]
  have h:=congrArg (powK v (q^k)*·) (tr'.trans rhs.symm)
  simpa only [←mul_assoc,mul_comm (powK v (q^k)) mk,ux,one_mul] using h

section
variable (one:(1:K)≠0) (hd:DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

private theorem ratio_cutoff (A:Alphabet K)
    {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f) (hq:1<A.elems.length)
    (n:Nat) (g:Nat→List K→Coefficient one hd) (s:Nat)
    (eq:∀d,d<n→∀l∈monics A d,g d l=powK (reciprocal (nodes one hd hq) d (monic (nodes one hd hq) (base one hd) d l)) s) :
    degreeSum (fun d=>trace (monics A d) (g d)) n=(incl one hd).cast (cutoff (powerSum A) n [s]) := by
  change _=(incl one hd).cast (degreeSum (fun d=>powerSum A d s*1) n)
  rw [projective_map_sum]
  apply same_sum;intro d lt
  rw [mul_one,←trace_reciprocals one hd A hp size hq]
  exact trace_congr _ _ _ (eq d lt)

include one hd in
/-- Multiplication of finite strict singleton cutoffs with a common Frobenius
denominator, the repeated-parameter form of Lara Rodríguez–Thakur (8). -/
theorem singleton_cutoff_product (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (n k u v r:Nat) (hu:u≤k) (hv:v≤k) (hr:r+1≤A.elems.length) :
    let a:=A.elems.length^k-A.elems.length^u
    let b:=A.elems.length^k-A.elems.length^v
    cutoff (powerSum A) n [r*a+b]=powK (cutoff (powerSum A) n [a]) r * cutoff (powerSum A) n [b] := by
  let q:=A.elems.length
  let a:=q^k-q^u
  let b:=q^k-q^v
  cases n with
  | zero=>change 0=_*0;rw [mul_zero]
  | succ n=>
    obtain ⟨F,fs⟩:=ambient_frobenius one hd A hp size hq
    let N:=nodes one hd hq
    let Nk:=mapNodes (frobMap F k) N
    let B:=base one hd
    let P:=fun i=>projectiveRatio Nk (iterate q N.t i) (n+1)
    let D:=q^n-1
    let ev:=fun (y:Coefficient one hd) (T:Poly (Coefficient one hd))=>(Polynomial.evaluate y).cast T
    have bd (i:Nat):Bounded (P i).val D:=projectiveRatio_bound hq Nk _ n 
    have inv (i:Nat) (s:K) (ns:s≠0) (y:Coefficient one hd):ev (B.cast s*y) (P i)=ev y (P i):=
      projectiveRatio_invariant A one hd hq Nk B _ _ _ ns y
    have qpos:0<q^n:=Nat.pow_pos (by omega)
    have Dlo:q*D<q^(n+1)-1:=by
      have eq:q*(D+1)=q*q^n:=by congr 1;dsimp only [D];omega
      rw [Nat.mul_add,Nat.mul_one] at eq
      rw [Nat.pow_succ,Nat.mul_comm (q^n)];omega
    have d_le:D≤q*D:=Nat.le_mul_of_pos_left _ (by omega)
    let G:=powK (P u) r*P v
    have gd:Bounded G.val ((r+1)*D):=by
      rw [Nat.succ_mul]
      apply Analytic.bounded_mul _ (bd v)
      change Bounded (Polynomial.incl.cast (powK (P u) r)) (r*D)
      rw [Polynomial.incl.pow,←CarlitzSubspace.series_pow]
      exact Analytic.bounded_pow (bd u) r
    have gi (s:K) (ns:s≠0) (y:Coefficient one hd):ev (B.cast s*y) G=ev y G:=by
      dsimp only [ev,G];simp only [ScalarMap.mul,ScalarMap.pow]
      change powK (ev _ (P u)) r*ev _ (P v)=powK (ev _ (P u)) r*ev _ (P v)
      rw [inv u s ns y,inv v s ns y]
    let sample:=fun (T:Poly (Coefficient one hd))=>degreeSum (fun d=>trace (monics A d) (fun l=>ev (monic Nk B d l) T)) (n+1)
    have sampleP (i:Nat) : sample (P i)=ev 0 (P i):=
      projective_quadrature A one hd fs Nk B _ D _ (bd i) (Nat.lt_of_le_of_lt d_le Dlo) (inv i)
    have sampleG:sample G=ev 0 G:=projective_quadrature A one hd fs Nk B _ ((r+1)*D) G gd
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right D hr) Dlo) gi
    have term (i d:Nat) (hi:i≤k) (hn:d<n+1) (l:List K) (hl:l∈monics A d):
        ev (monic Nk B d l) (P i)=powK (reciprocal N d (monic N B d l)) (q^k-q^i):=
      projectiveRatio_specialized A one hd F N B k i _ d hi hn l ((mem_monics ..).1 hl)
    have cp (i:Nat) (hi:i≤k) : sample (P i)=(incl one hd).cast (cutoff (powerSum A) (n+1) [q^k-q^i]):=
      ratio_cutoff one hd A hp size hq _ _ _ (fun d lt l mem=>term i d hi lt l mem)
    have cg: sample G=(incl one hd).cast (cutoff (powerSum A) (n+1) [r*a+b]):=by
      apply ratio_cutoff one hd A hp size hq;intro d lt l mem
      dsimp only [ev,G];rw [ScalarMap.mul,ScalarMap.pow]
      change powK (ev _ (P u)) r*ev _ (P v)=_
      rw [term u d hu lt l mem,term v d hv lt l mem,pow_iters,←FieldMoments.pow_add]
      congr 1;rw [Nat.mul_comm]
    apply embed_injective one hd
    change (incl one hd).cast (cutoff (powerSum A) (n+1) [r*a+b])=(incl one hd).cast _
    rw [(incl one hd).mul,(incl one hd).pow,←cg,←cp u hu,←cp v hv,sampleG,sampleP,sampleP]
    exact ((Polynomial.evaluate _).mul _ _).trans (congrArg (·*_) ((Polynomial.evaluate _).pow _ _))

end
end MZV.ThakurGauss
