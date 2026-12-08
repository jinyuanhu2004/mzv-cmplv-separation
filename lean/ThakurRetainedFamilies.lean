import ThakurRetainedHead
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size:A.elems.length=p^f) (hq:1<A.elems.length)
local notation "q₀" => A.elems.length
def TerminalFactor (W : Word) (t : Nat) : Prop:=∀Q : Poly R,
  Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) Q→HasRoot Q θ t
theorem TerminalFactor.lower {W:Word} {c t:Nat} (h:TerminalFactor one hd A hq W t) (le:c≤t):TerminalFactor one hd A hq W c:=
  fun Q rep=>root_lower (h Q rep) le
include hp size hq
theorem canonical_terminal_factor {B g:Nat} (power:∃i,g=p^i) (k r:Nat) (bg:B=q₀^(k+1)*g) (gb:g<B) :
    TerminalFactor one hd A hq (word q₀ B g r) (B*q₀^r) := by
  intro Q rep
  rw [canonical_word_sum (by omega:0<q₀) (Nat.le_of_lt gb)] at rep
  obtain ⟨T,eq,_⟩:=canonical_first_factor one hd A hp size hq power k bg r Q rep;exact ⟨T,eq⟩

theorem exceptional_terminal_factor (i j:Nat) :
    let q:=q₀;let e:=q-1;let J:=p^i;let D:=q^(j+1)
    TerminalFactor one hd A hq [e*(D*J),(q^(j+1+2)-1-e*D)*J] (q*(q^(j+2)*J)):=by
  dsimp only
  let q:=q₀;let e:=q-1;let J:=p^i;let D:=q^(j+1);let B:=q^(j+2)
  let a:=e*D;let w:=q*B-1;let W:=[e*(D*J),(q^(j+1+2)-1-e*D)*J]
  have ar:=exceptional_arithmetic hq (j+1)
  change B-D=a ∧ e*a+(B-1)=w-a ∧ a+(w-a)=w ∧ 0<a ∧ 0<w-a at ar
  have qs:q^(j+1+2)=q*B:=Nat.pow_succ' ..
  have mc : [a,w-a].map (J*·)=W:=by
    simp only [List.map_cons,List.map_nil,W,qs]
    rw [show J*a=e*(D*J) by dsimp[a];ac_rfl,show J*(w-a)=(q*B-1-e*D)*J by change J*(w-a)=(w-a)*J;ac_rfl]
  have ws : W.sum=w*J:=by rw [←mc];simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.mul_add,ar.2.2.1,Nat.mul_comm]
  intro Q rep
  change Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) Q at rep
  rw [ws,←mc] at rep
  obtain ⟨T,te,_⟩:=(scaled_exceptional_models one hd A hp size hq (j+1) i Q rep).2
  exact ⟨T,by rw [te];congr 2;change (q*B)*J=q*(B*J);exact Nat.mul_assoc ..⟩

theorem diagonal_terminal_factor (i:Nat) :
    let q:=q₀;let e:=q-1;let J:=p^i
    TerminalFactor one hd A hq [e*J,e*(e*J)] (q*(e*J)):=by
  dsimp only;let q:=q₀;let e:=q-1;let J:=p^i;let W:=[e*J,e*(e*J)]
  have es:e+1=q:=by dsimp[e,q];omega
  have mc : [e,e*e].map (J*·)=W:=by simp only [List.map_cons,List.map_nil,W];congr 1 <;> first | ac_rfl | congr 1 <;> ac_rfl
  have ws : W.sum=q*e*J:=by change e*J+(e*(e*J)+0)=q*e*J;rw [Nat.add_zero,Nat.add_comm,←Nat.succ_mul,show e.succ=q from es,Nat.mul_assoc]
  intro Q rep
  change Represents one hd hq W.sum (fun n=>cutoff (powerSum A) n W) Q at rep
  rw [ws,←mc] at rep
  obtain ⟨T,te,_⟩:=(scaled_diagonal_models one hd A hp size hq i Q rep).2
  exact ⟨T,by rw [te,Nat.mul_assoc]⟩

/-- Taylor multiplicity of the actual rank-two head at one, after
subtracting its value times the indicated monomial. -/
def SecondHeadMultiplicity (b c:Nat):Prop:=
  let h:=chartPolynomial one hd hq 2 b
  let s:=(degreeOrder A one hd (b+1) 2:Int)-(ellDegree q₀ 2*(b+1):Nat)
  ∃m, c+1≤q₀^2*m ∧ ∀i,i<m→Lower one hd (((reflectPoly one hd).cast
    (h-monoPoly one hd (q₀*((b+1)/(q₀-1))) ((Polynomial.evaluate (1:R)).cast h))).coeff i) (s+1)
end MZV.ThakurGauss

namespace MZV.ValueAlgebra.Context
open Thakur CutoffRing Carlitz FieldMoments Joint WordCuts CarlitzCanonical ThakurGauss
variable {K : Type u} [CutoffRing K] (C : Context K) {p f : Nat} (hp : PrimeBase p) (size : C.A.elems.length=p^f)
    (h : C.Direct) (sp : C.SmallSpan) (zr : (C.mzv hp size).preserves h) (lr : C.carlitz.preserves h)
include hp size h sp zr lr
local notation "q₀" => C.A.elems.length
local instance : CutoffRing (CarlitzInterpolationAmbient.Coefficient C.one C.domain) := ambientRing C.one C.domain

/-- A putative common-prefix equality forces the sharp rank-two
one-letter Taylor condition, with all retained periods supplied by the coaction. -/
theorem double_head_multiplicity (a b c M L:Nat) (J U : Word) (pc:0<M) (len:J.length=2)
    (cm:c=(q₀-1)*M) (pp:Positive U) (ne:U≠[]) (pos:Positive J)
    (all : ∀u T,J=u++T→T≠[]→Thakur.Weak.Eulerian C.A T)
    (eu:∀x∈J,q₀-1∣x)
    (factor:TerminalFactor C.one C.domain C.A C.large J L)
    (profile:TerminalProfile C.A p J L)
    (below:degreeOrder C.A C.one C.domain (b+1) 2+minChainOrder (degreeOrder C.A C.one C.domain) J<
      degreeOrder C.A C.one C.domain (a+1) 1)
    (lam:K) (nz:lam≠0)
    (wt:a+1+[c].sum=b+1+J.sum)
    (rel:zeta C.A (U++[a+1,c])=scale lam (zeta C.A (U++(b+1)::J))) :
    SecondHeadMultiplicity C.one C.domain C.A C.large b c:=by
  subst c
  let c:=(q₀-1)*M
  have cq:=C.large
  have cp:0<c:=Nat.mul_pos (by omega) pc
  have ps:Positive [c]:=fun x hx=>List.mem_singleton.mp hx ▸ cp
  have ss:=singleton_all_euler C.one C.domain C.A hp size C.large pc
  have ej:=all [] J rfl (by intro zz;rw [zz] at len;contradiction)
  have ei:=ss [] [c] rfl (by simp)
  have per:=C.strict_residual_of_euler hp size h sp zr lr (by omega:0<a+1) (by omega:0<b+1) ps pos pp wt ei ej rel
  have pt : TerminalProfile C.A p [c] (Terminal.terminalOrder p q₀ M):=⟨[],M,rfl,rfl,ps,ss⟩
  have matched:=terminal_profiles_equal C.one C.domain C.A hp size C.large pt profile a b wt lam nz per
  have nf:0<f:=by apply Nat.pos_of_ne_zero;intro ff;rw [ff,Nat.pow_zero] at size;omega
  obtain ⟨f0,fe⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:f≠0)
  have dv:p∣q₀:=⟨p^f0,by rw [size,fe,Nat.pow_succ']⟩
  have bound:=Terminal.entry_lt_terminalOrder hp.1 (by omega:0<q₀) dv pc
  rw [matched] at bound
  have rf:=TerminalFactor.lower C.one C.domain C.A C.large factor bound
  have db:=(adjacent_heads_even C.one C.domain C.A hp size C.large (by omega:0<a+1) (by omega:0<b+1) ps pos
    (fun x hx=>List.mem_singleton.mp hx ▸ Nat.dvd_mul_right (q₀-1) M) eu len wt nz per).2
  have last:∃X j,U=X++[j] :=by
    cases ur:U.reverse with
    | nil=>have eq:=congrArg List.reverse ur;simp only [List.reverse_reverse,List.reverse_nil] at eq;exact False.elim (ne eq)
    | cons j X=>exact ⟨X.reverse,j,by have eq:=congrArg List.reverse ur;simpa only [List.reverse_reverse,List.reverse_cons] using eq⟩
  obtain ⟨X,j,spl⟩:=last
  have pj:0<j:=pp j (spl ▸ List.mem_append_right X (List.mem_singleton_self _))
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0)
  have second:=C.strict_period_retained hp size h sp zr lr spl (by omega:0<a+1) (by omega:0<b+1) ps pos pp wt ei ej rel
  exact retained_normalized_head C.one C.domain C.A hp size C.large c a b k J len cp (Nat.dvd_mul_right ..) pos all lam nz
    rf wt per (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero,List.cons_append,List.nil_append] using second) below db
end MZV.ValueAlgebra.Context
