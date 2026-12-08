import ThakurExceptionalForcing
import CarlitzCanonicalPeriodComparison
import ThakurBinaryFinitePart

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzPellarin
open ThakurVisibility.BinaryShape WordCuts
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local instance : CutoffRing R := ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y : T=>x*y) := ⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y : T=>x*y) := ⟨mul_comm⟩

private theorem interchange (q B n : Nat) :
    powK (iterate q θ n) B=iterate q (powK θ B) n := by
  simp only [iterate_power,pow_iters];rw [Nat.mul_comm]

private theorem bracket_neg (q n : Nat) : -bracket q θ n=θ-iterate q θ n := by
  symm;apply neg_unique;rw [bracket,sub_chain,sub_eq_add_neg,add_neg]

variable (A : Alphabet K) {p f : Nat} (hp : PrimeBase p) (size : A.elems.length=p^f)
    (hq : 1<A.elems.length)
local notation "q₀" => A.elems.length
include one hd hp size hq

/-- The degree-n power sum of weight B−g after clearing the Carlitz denominator. -/
theorem power_gap_product {B g : Nat} (hg : ∃ i,g=p^i) (rat : ∃k,B=q₀^k*g)
    (gb : g≤B) (n : Nat) :
    powK (ell (nodes one hd hq) n) B*(incl one hd).cast (powerSum A n (B-g))=
      product q₀ (powK θ B) (powK θ g) n := by
  induction n with
  | zero=>rw [powerSum_zero,(incl one hd).one];change powK 1 B*1=1;rw [pow_one_base,mul_one]
  | succ n ih=>
    have step:=denominator_step one hd A hp size hq hg rat gb n
    change powK (θ-iterate q₀ θ (n+1)) B*(incl one hd).cast (powerSum A (n+1) (B-g))=_ at step
    change powK ((-bracket q₀ θ (n+1))*ell (nodes one hd hq) n) B*(incl one hd).cast _=_
    rw [bracket_neg,pow_mul,mul_comm (powK (θ-_) B),mul_assoc,step,product,←ih]
    rw [←interchange one hd];ac_rfl

/-- The finite singleton cutoff at the preceding weight uses exactly the
same product, with the start of the orbit shifted by one Frobenius. -/
theorem cutoff_gap_product {D g : Nat} (hg : ∃ i,g=p^i) (rat : ∃k,D=q₀^k*g)
    (gd : g≤D) (n : Nat) :
    powK (ell (nodes one hd hq) n) D*(incl one hd).cast (cutoff (powerSum A) (n+1) [D-g])=
      product q₀ (powK θ (q₀*D)) (powK θ g) n := by
  have powD : ∃i,D=p^i:=by
    obtain ⟨j,ej⟩:=hg;obtain ⟨k,ek⟩:=rat
    exact ⟨f*k+j,by rw [ek,ej,size,Nat.pow_add,Nat.pow_mul]⟩
  induction n with
  | zero=>
    change powK 1 D*(incl one hd).cast (0+powerSum A 0 (D-g)*1)=1
    simp only [pow_one_base,powerSum_zero,one_mul,zero_add,(incl one hd).one]
  | succ n ih=>
    let z:=powK θ g
    let x:=powK θ D
    let b:=θ-iterate q₀ θ (n+1)
    let L:=ell (nodes one hd hq) n
    let J:=product q₀ (powK θ (q₀*D)) z n
    let F:=(incl one hd).cast (cutoff (powerSum A) (n+1) [D-g])
    let S:=(incl one hd).cast (powerSum A (n+1) (D-g))
    have xp : powK x q₀=powK θ (q₀*D):=by rw [show x=powK θ D from rfl,pow_iters,Nat.mul_comm]
    have sf:=power_gap_product one hd A hp size hq hg rat gd (n+1)
    change powK ((-bracket q₀ θ (n+1))*L) D*S=product q₀ x z (n+1) at sf
    rw [bracket_neg,←shifted_product,xp] at sf
    change powK (b*L) D*S=(z-x)*J at sf
    have fx : powK L D*F=J:=ih
    have bx : powK b D+(z-x)=z-iterate q₀ (powK θ (q₀*D)) n:=by
      have iter : powK (iterate q₀ θ (n+1)) D=iterate q₀ (powK θ (q₀*D)) n:=by
        simp only [iterate_power,pow_iters,Nat.pow_succ'];rw [Nat.mul_assoc,Nat.mul_comm (q₀^n),←Nat.mul_assoc]
      rw [show powK b D=x-powK (iterate q₀ θ (n+1)) D from pow_sub_scale one hd A hp size powD _ _,iter,add_comm,sub_chain]
    rw [cutoff_succ_cons]
    change powK ((-bracket q₀ θ (n+1))*L) D*(incl one hd).cast (cutoff (powerSum A) (n+1) [D-g]+powerSum A (n+1) (D-g)*1)=_
    rw [bracket_neg,mul_one,(incl one hd).add,mul_add]
    change powK (b*L) D*F+powK (b*L) D*S=_
    rw [sf,pow_mul,mul_assoc,fx,←add_mul,bx];rfl

/-- Moving the base from D to qD converts a finite singleton cutoff into
one degree-n power sum, uniformly in the deficit g, including g=D. -/
theorem cutoff_gap_shift {D g : Nat} (hg : ∃i,g=p^i) (rat : ∃k,D=q₀^k*g)
    (gd : g≤D) (n : Nat) :
    (incl one hd).cast (cutoff (powerSum A) (n+1) [D-g])=
      powK (ell (nodes one hd hq) n) (q₀*D-D)*(incl one hd).cast (powerSum A n (q₀*D-g)) := by
  have rat' : ∃k,q₀*D=q₀^k*g:=by obtain ⟨k,e⟩:=rat;exact ⟨k+1,by rw [e,Nat.pow_succ',Nat.mul_assoc]⟩
  have le : D≤q₀*D:=Nat.le_mul_of_pos_left _ (by omega)
  let L:=ell (nodes one hd hq) n
  let V:=invL (nodes one hd hq) n
  have id : powK V D*powK L D=1:=by rw [←pow_mul,mul_comm V L,unit_ell,pow_one_base]
  have same:=(cutoff_gap_product one hd A hp size hq hg rat gd n).trans
    (power_gap_product one hd A hp size hq hg rat' (by omega) n).symm
  change powK L D*_=powK L (q₀*D)*(incl one hd).cast _ at same
  rw [show powK L (q₀*D)=powK L D*powK L (q₀*D-D) by rw [←FieldMoments.pow_add];congr 1;omega,mul_assoc] at same
  have both:=congrArg (powK V D*·) same
  simpa only [←mul_assoc (powK V D) (powK L D),id,one_mul] using both

omit hp size in
/-- The two singleton factors in the binary projective formula have common
denominator 2^k. One factor cancels from the two complementary head terms. -/
theorem binary_complement_heads (card : q₀=2) (k i j u : Nat) (ik : i≤k) (jk : j≤k) (uk : u≤k) (n : Nat) :
    let D:=2^k;let B:=2*D;let g:=2^i;let H:=2^j;let c:=2^u
    powerSum A n (B-g)*cutoff (powerSum A) (n+1) [B-c-H]=
      powerSum A n (B-H)*cutoff (powerSum A) (n+1) [B-c-g] := by
  let D:=2^k
  let B:=2*D
  let c:=2^u
  let Z:=fun j : Nat=>2^j
  let I:=incl one hd
  let L:=ell (nodes one hd hq) n
  have qs : q₀=2^1:=card
  have small (v:Nat) (vk:v≤k) : Z v≤D:=Nat.pow_le_pow_right (by decide) vk
  have ratio (v:Nat) (vk:v≤k) : ∃l,D=q₀^l*Z v:=by
    refine ⟨k-v,?_⟩;change 2^k=q₀^(k-v)*2^v;rw [card,←Nat.pow_add,Nat.sub_add_cancel vk]
  have shift (v:Nat) (vk:v≤k) : I.cast (cutoff (powerSum A) (n+1) [D-Z v])=powK L D*I.cast (powerSum A n (B-Z v)):=by
    have s:=cutoff_gap_shift one hd A prime_two qs hq (g:=Z v) ⟨v,rfl⟩ (ratio v vk) (small v vk) n
    simpa only [show q₀*D=B by rw [card],show B-D=D by dsimp[B];omega] using s
  have prod (v:Nat) (vk:v≤k) :
      cutoff (powerSum A) (n+1) [B-c-Z v]=cutoff (powerSum A) (n+1) [D-c]*cutoff (powerSum A) (n+1) [D-Z v]:=by
    have s:=singleton_cutoff_product one hd A prime_two qs hq (n+1) k u v 1 uk vk (by omega)
    dsimp only at s
    simp only [card,Nat.one_mul,powK,mul_one] at s
    have cD:c≤D:=small u uk
    have vD:=small v vk
    have id:B-c-Z v=(D-c)+(D-Z v):=by dsimp only[B];omega
    rw [id];exact s
  change powerSum A n (B-Z i)*cutoff (powerSum A) (n+1) [B-c-Z j]=
    powerSum A n (B-Z j)*cutoff (powerSum A) (n+1) [B-c-Z i]
  rw [prod j jk,prod i ik]
  apply embed_injective one hd
  change I.cast (_*(_*_))=I.cast (_*(_*_))
  simp only [I.mul,shift j jk,shift i ik]
  ac_rfl

omit hp size in
/-- Separation of arbitrary prefixed, equal-depth canonical binary pairs
whenever the complementary exponent is dyadic. -/
theorem binary_canonical_dyadic_complement (card : q₀=2) (k i j u : Nat) (ij : i<j) (jk : j≤k) (uk : u≤k)
    (r : Nat) (P : Word) (pp : WordCuts.Positive P) (pa : 0<2^(k+1)-2^u-2^j) :
    let B:=2^(k+1);let g:=2^i;let H:=2^j;let c:=2^u
    zeta A (P++(B-c-H)::word q₀ B g r)≠zeta A (P++(B-c-g)::word q₀ B H r) := by
  have gh:=Nat.pow_lt_pow_of_lt (by decide:1<2) ij
  have hb:=Nat.pow_lt_pow_of_lt (by decide:1<2) (show j<k+1 by omega)
  have ratio (v:Nat) (vk:v≤k) : ∃l,2^(k+1)=q₀^l*2^v:=by
    exact ⟨k+1-v,by rw [card,←Nat.pow_add,Nat.sub_add_cancel (by omega)]⟩
  apply separated_of_complement one hd A prime_two (f:=1) card hq ⟨i,rfl⟩ ⟨j,rfl⟩ (ratio i (by omega)) (ratio j jk) gh hb r P pp pa (by omega)
  intro n
  simpa only [Nat.pow_succ' (m:=2) (n:=k)] using binary_complement_heads one hd A hq card k i j u (by omega) jk uk n

end MZV.ThakurGauss
