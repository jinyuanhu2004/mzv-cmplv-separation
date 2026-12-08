import ThakurBinaryPlaces

namespace MZV.ThakurVisibility.BinaryPlace
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint ThakurGauss
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (dom : DomainLaw K)
local notation "R" => Coefficient one dom
local notation "θ" => theta one dom
local notation "x₀" => BinaryFactors.xpower one dom 1
local instance : CutoffRing R := ambientRing one dom
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩

noncomputable def inverse₀ (z : R) : R :=
  by classical exact if h:z=0 then 0 else (inverse_exists one dom z h).choose

theorem inverse₀_zero : inverse₀ one dom (0:R)=0 := dif_pos rfl

theorem inverse₀_unit {z : R} (nz:z≠0) : z*inverse₀ one dom z=1 := by
  rw [inverse₀,dif_neg nz];exact (inverse_exists one dom z nz).choose_spec

theorem inverse₀_unique {z t : R} (unit : z*t=1) : inverse₀ one dom z=t := by
  have nz:z≠0:=by intro e;rw [e,zero_mul] at unit;exact fracOrder_nonzero one dom (fracOrder_one one dom) unit.symm
  calc inverse₀ one dom z=inverse₀ one dom z*(z*t) := by rw [unit,mul_one]
       _=(z*inverse₀ one dom z)*t := by ac_rfl
       _=t := by rw [inverse₀_unit one dom nz,one_mul]

theorem inverse₀_mul (z t : R) : inverse₀ one dom (z*t)=inverse₀ one dom z*inverse₀ one dom t := by
  by_cases ze:z=0
  · rw [ze,zero_mul,inverse₀_zero,zero_mul]
  by_cases te:t=0
  · rw [te,mul_zero,inverse₀_zero,mul_zero]
  apply inverse₀_unique
  calc _ = (z*inverse₀ one dom z)*(t*inverse₀ one dom t) := by ac_rfl
       _ = 1 := by rw [inverse₀_unit one dom ze,inverse₀_unit one dom te,mul_one]

theorem Star.inverse₀ {u v : R} (h : Star one dom u v) : Star one dom (inverse₀ one dom u) (inverse₀ one dom v) := by
  by_cases uz:u=0
  · subst u;have e:=h.functional one dom (Star.zeroV one dom);rw [e,BinaryPlace.inverse₀_zero];exact Star.zeroV one dom
  have vz:v≠0:=by
    obtain ⟨a,b,nb,hx,hy⟩:=h
    intro z;rw [z,zero_mul] at hy
    have nz:a.val≠0:=fun az=>(ambient_domain one dom _ _ uz
      (fun zz=>nb (embed_injective one dom zz))) (hx.trans (by rw [az,(incl one dom).zero]))
    exact atInfinity_nonzero one dom a nz hy.symm
  exact h.inv one dom (inverse₀_unit one dom uz) (inverse₀_unit one dom vz)

theorem Star.list_sum {α : Type v} (xs : List α) {f g : α→R} (h : ∀i∈xs,Star one dom (f i) (g i)) :
    Star one dom (trace xs f) (trace xs g) := by
  induction xs with
  | nil=>exact Star.zeroV one dom
  | cons i xs ih=>exact (h i (List.mem_cons_self ..)).add one dom (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem Star.vector (l : List K) : Star one dom (coeffPoly (base one dom) θ l) (coeffPoly (base one dom) x₀ l) := by
  induction l with
  | nil=>exact Star.zeroV one dom
  | cons b l ih=>exact (Star.constant one dom b).add one dom ((Star.thetaV one dom).mul one dom ih)

noncomputable def lattice (A : Alphabet K) (t : R) (n s : Nat) : R :=
  trace (monics A n) (fun l=>powK (inverse₀ one dom (coeffPoly (base one dom) t l)) s)

theorem lattice_star (A : Alphabet K) (n s : Nat) : Star one dom (lattice one dom A θ n s) (lattice one dom A x₀ n s) :=
  Star.list_sum one dom _ (fun l _=>((Star.vector one dom l).inverse₀ one dom).pow one dom s)

include one in
theorem trace_binary {T : Type v} [CutoffRing T] (A : Alphabet K) (size : A.elems.length=2) (f : K→T) :
    trace A.elems f=f 0+f 1 := by
  have hz:=A.complete 0;have ho:=A.complete 1
  cases z:A.elems with
  | nil=>simp [z] at size
  | cons b l=>
    cases l with
    | nil=>simp [z] at size
    | cons c l=>
      have ln:=size;rw [z] at ln;simp at ln;subst l
      rw [z] at hz ho
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ho
      change f b+(f c+0)=_
      rw [add_zero]
      rcases hz with hz|hz <;> rcases ho with ho|ho
      · exact False.elim (one (ho.trans hz.symm))
      · rw [←hz,←ho]
      · rw [←hz,←ho,add_comm]
      · exact False.elim (one (ho.trans hz.symm))

/-- Over F₂ every nonzero coefficient vector has unique leading coefficient
one, so the trace over the full finite lattice is the original singleton cutoff. -/
theorem lattice_cutoff (A : Alphabet K) (size : A.elems.length=2) (n s : Nat) (sp : 0<s) :
    lattice one dom A θ n s=(incl one dom).cast (cutoff (powerSum A) n [s]) := by
  let B:=base one dom
  have hq:1<A.elems.length:=by omega
  have sz:A.elems.length=2^1:=by simpa using size
  have fr:=(ambient_frobenius one dom A BinaryShape.prime_two sz hq).1
  let N:=nodes one dom hq
  induction n with
  | zero=>
    obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    change powK (inverse₀ one dom (0:R)) (s+1)+0=(incl one dom).cast 0
    rw [inverse₀_zero,powK,zero_mul,add_zero,(incl one dom).zero]
  | succ n ih=>
    rw [lattice,monics_end,trace_binary one A size,cutoff_succ_cons]
    change _=(incl one dom).cast (_+powerSum A n s*1)
    rw [mul_one,(incl one dom).add,←ih,←trace_reciprocals one dom A BinaryShape.prime_two sz hq n s]
    congr 1
    · apply trace_congr;intro l hl
      rw [coeffPoly_snoc,(base one dom).zero,mul_zero,add_zero]
    · apply trace_congr;intro l hl
      have len: l.length=n:=(mem_monics ..).1 hl
      rw [coeffPoly_snoc,len,(base one dom).one,mul_one,add_comm]
      congr 1
      apply inverse₀_unique
      exact (times_reciprocal fr N n (monic N B n l)).trans (monic_one A one dom fr N B n len)

theorem reversed_vector (l : List K) :
    coeffPoly (base one dom) x₀ l.reverse=powK x₀ (l.length-1)*coeffPoly (base one dom) θ l := by
  induction l with
  | nil=>simp [coeffPoly,mul_zero]
  | cons b l ih=>
    rw [List.reverse_cons,coeffPoly_snoc,List.length_reverse,ih,List.length_cons,Nat.add_sub_cancel,
      coeffPoly,mul_add,add_comm]
    congr 1
    cases l with
    | nil=>rw [coeffPoly,mul_zero,mul_zero,mul_zero]
    | cons c l=>
      rw [List.length_cons,Nat.add_sub_cancel,powK,mul_assoc]
      have unit:x₀*θ=1:=by rw [mul_comm];exact theta_x one dom
      calc _=(x₀*θ)*(powK x₀ l.length*coeffPoly (base one dom) θ (c::l)) := by rw [unit,one_mul]
           _=_ := by ac_rfl

omit [CutoffRing K] in
private theorem reverse_vectors {S : Type v} [CutoffRing S] (A : Alphabet K) (d : Nat) (v : List K→S) :
    trace (monics A d) (fun l=>v l.reverse)=trace (monics A d) v := by
  induction d generalizing v with
  | zero=>rfl
  | succ d ih=>
    rw [monics_front,monics_end A d v];apply trace_congr;intro a _
    simpa only [List.reverse_cons] using ih (fun l=>v (l++[a]))

theorem lattice_reversal (A : Alphabet K) (n s : Nat) :
    lattice one dom A x₀ n s=powK θ ((n-1)*s)*lattice one dom A θ n s := by
  rw [lattice,lattice,←reverse_vectors A n (fun l=>powK (inverse₀ one dom (coeffPoly (base one dom) x₀ l)) s),←trace_mul]
  apply trace_congr;intro l il
  have len: l.length=n:=(mem_monics ..).1 il
  have unit : powK x₀ (n-1)*powK θ (n-1)=1 := by
    rw [←pow_mul,mul_comm x₀,show θ*x₀=1 from theta_x one dom,pow_one_base]
  rw [reversed_vector,len,inverse₀_mul,inverse₀_unique one dom unit,pow_mul,pow_iters]

/-- The reversal identity for actual finite singleton cutoffs. The image under
exchange of the two places is fixed by a single explicit monomial factor. -/
theorem singleton_reversal (A : Alphabet K) (size : A.elems.length=2) (n s : Nat) (sp : 0<s) :
    let F:=(incl one dom).cast (cutoff (powerSum A) n [s])
    Star one dom F (powK θ ((n-1)*s)*F) := by
  have h:=lattice_star one dom A n s
  rwa [lattice_reversal,lattice_cutoff one dom A size n s sp] at h

end MZV.ThakurVisibility.BinaryPlace
