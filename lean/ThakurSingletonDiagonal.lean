import ThakurFamilyTerminals
import ThakurDoubleStairs
import ThakurExceptionalScaling
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues WordCuts OrdinaryGauge TerminalLucas PacketCoefficients
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "C₀" => coefficientMap (base one hd)
local instance : CutoffRing R := ambientRing one hd
variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f) (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include one hd hp size hq

/-- For monomial residues of common Y-order, a head shift by (q−1)m
changes the X-exponent by qm. A remaining discrepancy B=p^k caps the
positive jet through the weight. -/
theorem monomial_shift_cap {a b s u v t m r n B : Nat} (power : ∃j,B=p^j) (shift : a=b+(q₀-1)*m)
    (fit : t≤b+1) (diff : r+q₀*m=n+B) (wt : a+1+s=b+1+u) (excess : a+1+s=v+t)
    (U V : Word) (nu : U≠[]) (nv : V≠[]) (lam c d : K) (nc : c≠0) (P Q : Poly R)
    (rp : Represents one hd hq s (fun j=>cutoff (powerSum A) j U) P)
    (rq : Represents one hd hq u (fun j=>cutoff (powerSum A) j V) Q)
    (rm : Reduction one hd ((dilate θ).cast P.val) ((C₀).cast (tailMonomial c v r)).val)
    (rn : Reduction one hd ((dilate θ).cast Q.val) ((C₀).cast (tailMonomial d v n)).val)
    (per : Analytic.Jets.PeriodLine q₀ (a+1+s) (strictResidual A (a+1) (b+1) U V lam)) : t≤B := by
  have root:=strict_difference_root one hd A hp size hq a b U V lam P Q _ _ rp rq nu nv wt per rm rn
  rw [excess,mapped_tail,mapped_tail] at root
  let y:=powK (lin (1:R)) v
  let Z : Poly R:=Polynomial.Z
  let H : Nat→Poly R:=residueHeadPoly q₀
  let C : ScalarMap R (Poly R):=Polynomial.consts
  let z:=(base one hd).cast c
  let l:=(base one hd).cast lam
  let w:=(base one hd).cast d
  have sn:=fracOrder_nonzero one hd (constant_order one hd nc)
  have sc:=scalar_characteristic one hd (characteristic_of_prime_power A one hd hp size)
  have D:=ambient_domain one hd
  have F : Frobenius (Poly R) p := by
    refine ⟨hp.1,fun x y=>Subtype.ext ?_⟩
    change Polynomial.incl.cast (powK (x+y) p)=Polynomial.incl.cast (powK x p+powK y p)
    rw [Polynomial.incl.pow,Polynomial.incl.add,
      FieldFrobenius.pow_add_prime hp.1 (FieldFrobenius.series_characteristic sc) (FieldFrobenius.series_domain D),
      Polynomial.incl.add,Polynomial.incl.pow,Polynomial.incl.pow]
  have un:=fracOrder_nonzero one hd (fracOrder_one one hd)
  have one' : natScalar (K:=R) 1≠0:=by change 0+1≠(0:R);rw [zero_add];exact un
  have sh:=field_residue_shift one hd A hp size hq b m
  dsimp only at sh;rw [←shift] at sh
  apply unequal_head_cap un D F power one' _ _ (residueHeadPoly_one hq _) (residueHeadPoly_one hq _)
    z (l*w) sn (root_lower sh fit) (Or.inl (by simpa only [Nat.mul_one] using diff))
  letI : Std.Associative (fun x y:Poly R=>x*y):=⟨mul_assoc⟩
  letI : Std.Commutative (fun x y:Poly R=>x*y):=⟨mul_comm⟩
  have eq (A B c d l X Y y : Poly R) :
      y*(c*X*A-l*d*Y*B)=A*(c*(y*X))-l*(B*(d*(y*Y))) := by rw [mul_sub];congr 1 <;> ac_rfl
  change HasRoot (y*(C.cast z*powK Z r*H a-C.cast (l*w)*powK Z n*H b)) 1 (v+t)
  rw [C.mul,eq];exact root


/-- Exact first-chart cap for a singleton opposite a diagonal exceptional
double, including its p-power scale. -/
theorem singleton_diagonal_cap (i C a b : Nat) (pC : 0<C) (large : 2<q₀) (lam : K) (nz : lam≠0) :
    let e:=q₀-1;let J:=p^i;let c:=e*C;let W:=[e*J,e*(e*J)]
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    b+1≤q₀*J ∧ a+1<2*(q₀*J) := by
  dsimp only;intro wt per
  let q:=q₀
  let e:=q-1
  let J:=p^i
  let H:=q*J
  let c:=e*C
  let W:=[e*J,e*(e*J)]
  let v:=e*H
  let D:=Terminal.lucasMaximum p q C
  have qp : 0<q:=by dsimp[q];omega
  have ep : 0<e:=by dsimp[e,q];omega
  have jp : 0<J:=Nat.pow_pos (by have:=hp.1;omega)
  have cp : 0<c:=Nat.mul_pos ep pC
  have pos : Positive [c]:=by intro x hx;rw [List.mem_singleton.mp hx];exact cp
  have full:=singleton_all_euler one hd A hp size hq pC
  have prof : TerminalProfile A p [c] (Terminal.terminalOrder p q C):=⟨[],C,rfl,rfl,pos,full⟩
  have diag:=diagonal_terminal_profile one hd A hp size hq i
  have scale:=terminal_profiles_equal one hd A hp size hq prof diag a b
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) lam nz
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per)
  have ord : Terminal.terminalOrder p q C=v:=scale.trans (by change q*(e*J)=e*(q*J);ac_rfl)
  obtain ⟨P,rp⟩:=strict_cutoffs one hd A hp size hq [c] pos full
  change Represents one hd hq (c+0) _ P at rp;rw [Nat.add_zero] at rp
  obtain ⟨ce,sm,pm⟩:=singleton_diagonal one hd A hp size hq C J ⟨i,rfl⟩ large ord P rp
  obtain ⟨_,_,_,_,pW,wE⟩:=diag
  obtain ⟨U,ru⟩:=strict_cutoffs one hd A hp size hq W pW wE
  have succ (z:Nat) : e*z+z=q*z:=by rw [←Nat.succ_mul,show e.succ=q by dsimp[e];omega]
  have ws : W.sum=v:=by dsimp only [W,List.sum_cons,List.sum_nil,Nat.add_zero,v,H];rw [Nat.add_comm,←Nat.succ_mul,show e.succ=q by dsimp[e];omega];ac_rfl
  have mc : [e,e*e].map (J*·)=W:=by simp only [List.map_cons,List.map_nil,W];congr 1 <;> first | ac_rfl | congr 1;ac_rfl
  have vr : (q*e)*J=v:=by dsimp[v,H];ac_rfl
  rw [ws] at ru
  have aU:=scaled_diagonal_models one hd A hp size hq i U
    (by change Represents one hd hq ((q*e)*J) (fun n=>cutoff (powerSum A) n ([e,e*e].map (J*·))) U;rw [mc,vr];exact ru)
  change a+1+c=b+1+W.sum at wt
  rw [ws] at wt
  let M:=J-D
  change C=e*J+D at ce;change D<J at sm
  have eqc : c+e*M=v:=by
    change e*C+e*(J-D)=e*(q*J)
    rw [←Nat.mul_add,ce,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt sm),succ]
  have shift : a=b+e*M:=by omega
  have diff : q*D+q*M=0+H:=by dsimp[M,H];rw [←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt sm),Nat.zero_add]
  have ppH : ∃j,H=p^j:=⟨f+i,by dsimp[H,J,q];rw [size,Nat.pow_add]⟩
  have nsign (m:Nat) : powK (-1:K) m≠0 :=by
    have ng : (-1:K)≠0:=by intro eq;exact one ((negneg (1:K)).symm.trans ((congrArg Neg.neg eq).trans neg_zero))
    induction m with
    | zero=>exact one
    | succ m ih=>exact hd _ _ ng ih
  have bounded:=monomial_shift_cap one hd A hp size hq ppH shift (Nat.le_refl (b+1)) diff wt (by omega:a+1+c=v+(b+1))
    [c] W (by simp) (by simp[W]) lam _ _ (nsign _) P U rp ru pm (by rw [←vr];exact aU.1.1) per
  have max : e*M≤e*J:=Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have gap : e*J<H:=by have:=succ J;dsimp[H];omega
  change b+1≤H ∧ a+1<2*H
  exact ⟨bounded,by omega⟩


/-- Odd-characteristic packet estimate for a singleton against any
double with staircase eH. The same bound holds in characteristic two
when the short head is at most H. -/
theorem singleton_double_small {C H a b : Nat} (power : ∃j,H=p^j) (pc : 0<C) (pa : 0<a) (pb : 0<b)
    (J : Word) (pos : Positive J) (ev : ∀x∈J,q₀-1∣x) (len : J.length=2)
    (st : minChainOrder (degreeOrder A one hd) J=(q₀-1)*H) (range : a≤H ∨ (3≤p ∧ a≤2*H))
    (bound : a<(q₀-1)*H) (c : K) (nz : c≠0)
    (wt : a+(q₀-1)*C=b+J.sum)
    (per : Analytic.Jets.PeriodLine q₀ (a+(q₀-1)*C) (strictResidual A a b [(q₀-1)*C] J c)) (P : Word) :
    ¬Linked (zeta A) (P++[a,(q₀-1)*C]) (P++b::J) := by
  have cp : 0<(q₀-1)*C:=Nat.mul_pos (by omega) pc
  have ps : Positive [(q₀-1)*C]:=by intro x hx;rw [List.mem_singleton.mp hx];exact cp
  have even:=adjacent_heads_even one hd A hp size hq pa pb ps pos
    (fun x hx=>List.mem_singleton.mp hx ▸ Nat.dvd_mul_right (q₀-1) C) ev len
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using wt) nz
    (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using per)
  have ord:=small_first one hd A hp size hq (field_minimum A hp size hq) power pa even.1 range bound
  exact singleton_double_stair one hd A hp size hq cp pb J len st ord P

theorem singleton_diagonal_of_period (i C a b : Nat) (pC : 0<C) (large : 2<q₀)
    (range : a+1≤q₀*p^i ∨ 3≤p) (lam : K) (nz : lam≠0) :
    let e:=q₀-1;let J:=p^i;let c:=e*C;let W:=[e*J,e*(e*J)]
    a+1+c=b+1+W.sum →
    Analytic.Jets.PeriodLine q₀ (a+1+c) (strictResidual A (a+1) (b+1) [c] W lam) →
    ∀P,¬Linked (zeta A) (P++[a+1,c]) (P++(b+1)::W) := by
  dsimp only;intro wt per P
  let q:=q₀
  let e:=q-1
  let J:=p^i
  let H:=q*J
  let W:=[e*J,e*(e*J)]
  have cap:=singleton_diagonal_cap one hd A hp size hq i C a b pC large lam nz wt per
  change b+1≤H ∧ a+1<2*H at cap
  have ep : 0<e:=by dsimp[e,q];omega
  have jp : 0<J:=Nat.pow_pos (by have:=hp.1;omega)
  have p1 : 0<e*J:=Nat.mul_pos ep jp
  have p2 : 0<e*(e*J):=Nat.mul_pos ep p1
  have pos : Positive W:=by intro x hx;simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with h|h;exact h ▸ p1;exact h ▸ p2
  have even : ∀x∈W,e∣x:=by intro x hx;simp only [W,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with h|h;rw [h];exact Nat.dvd_mul_right ..;rw [h];exact Nat.dvd_mul_right ..
  have hs : minChainOrder (degreeOrder A one hd) W=e*H:=special_double_stair one hd A hp size hq ⟨i,rfl⟩ p2
  have ppH : ∃j,H=p^j:=⟨f+i,by dsimp[H,J,q];rw [size,Nat.pow_add]⟩
  exact singleton_double_small one hd A hp size hq ppH pC (by omega) (by omega) W pos even rfl hs
    (range.imp_right (fun h=>⟨h,Nat.le_of_lt cap.2⟩)) (Nat.lt_of_lt_of_le cap.2 (Nat.mul_le_mul_right H (by omega))) lam nz wt per P

end MZV.ThakurGauss

