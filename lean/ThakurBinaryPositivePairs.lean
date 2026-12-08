import ThakurBinaryCanonicalNode
import ThakurJointBinaryComparison

namespace MZV.ThakurVisibility.BinaryShape
open Thakur Carlitz CarlitzCanonical WordCuts

def noncanonicalDouble (q i j : Nat) : Word :=
    [(q-1)*(q^(j+1)*2^i),(q^(j+1+2)-1-(q-1)*q^(j+1))*2^i]

theorem geometric_suffix (B r : Nat) : geometric 2 B r=suffix 2 B (r+1) := by
  induction r generalizing B with
  | zero=>simp only [geometric,suffix];congr 1;omega
  | succ r ih=>rw [geometric,suffix,ih];congr 1;omega

theorem positive_forms {W:Word} (pos : PositiveFamily W) {q:Nat} (size:q=2) :
    (∃ i j r,W=word q (q^(j+1)*2^i) (2^i) (r+1)) ∨ ∃i j,W=noncanonicalDouble q i j := by
  subst q
  rcases pos with ⟨i,k,r,lt,rfl⟩|⟨i,k,lt,rfl⟩
  · left;refine ⟨i,k-i-1,r,?_⟩
    have scale : 2^(k-i-1+1)*2^i=2^k:=by rw [←Nat.pow_add];congr 1;omega
    rw [scale,word,geometric_suffix]
  · right;let j:=k-i-1
    have scale : 2^(j+1)*2^i=2^k:=by rw [←Nat.pow_add];congr 1;dsimp[j];omega
    refine ⟨i,j,?_⟩
    simp only [noncanonicalDouble,Nat.reduceSub,Nat.one_mul,scale]
    congr 1
    have top:2^(j+1+2)=4*2^(j+1):=by rw [Nat.pow_add,Nat.mul_comm]
    have calc': (2^(j+1+2)-1-2^(j+1))*2^i=3*2^k-2^i:=by
      rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,top,Nat.mul_assoc,scale]
      have z:=Nat.pow_pos (by decide:0<2) (n:=i)
      have le:2^i<2^k:=Nat.pow_lt_pow_of_lt (by decide) lt
      omega
    rw [calc']

end MZV.ThakurVisibility.BinaryShape

namespace MZV.ValueAlgebra.Context
open Thakur Carlitz CarlitzCanonical FieldMoments FiniteFieldAverage CutoffRing Joint WordCuts ThakurGauss ThakurVisibility.BinaryShape
variable {K : Type u} [CutoffRing K] (C : Context K) (size : C.A.elems.length=2)
local notation "q₀" => C.A.elems.length
include size

private theorem binary_scalar {c:K} (nz:c≠0) : c=1 := by
  have f:=fermat C.A C.one C.domain nz
  rw [size] at f
  change c*1=1 at f;simpa only [mul_one] using f

private theorem binary_direct {I J:Word} (link : Linked (zeta C.A) I J) : zeta C.A I=scale 1 (zeta C.A J) := by
  have sc (s:Series K) : scale 1 s=s:=by apply Series.ext;funext i;exact one_mul _
  rw [sc]
  rcases link.2.2.2.2 with ⟨c,nz,ev⟩|⟨c,nz,ev⟩ <;> rw [binary_scalar C size nz,sc] at ev
  · exact ev
  · exact ev.symm

private theorem binary_gap (i j:Nat) : 2^i<q₀^(j+1)*2^i := by
  have p:=Nat.pow_pos (by decide:0<2) (n:=i)
  rw [size];simpa only [Nat.pow_zero,Nat.one_mul] using Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_of_lt (by decide:1<2) (show 0<j+1 by omega)) p

private theorem canonical_equal_depth {P:Word} {a b:Nat} (i j k l r s:Nat)
    (lt:a<b) :
    let U:=word q₀ (q₀^(j+1)*2^i) (2^i) (r+1);let W:=word q₀ (q₀^(l+1)*2^k) (2^k) (s+1)
    U.length=W.length → FamilyCollision C P U W a b → False := by
  intro U W len col
  let B:=q₀^(j+1)*2^i
  let D:=q₀^(l+1)*2^k
  have ul:U.length=r+1+1:=word_length .. 
  have wl:W.length=s+1+1:=word_length ..
  have rs:r=s:=by omega
  subst s
  obtain ⟨c,nz,per⟩:=col.forward
  rw [binary_scalar C size nz] at per
  have ui:=canonical_regular C.one C.domain C.A prime_two (f:=1) size C.large ⟨i,rfl⟩ j r rfl (binary_gap C size i j)
  have wi:=canonical_regular C.one C.domain C.A prime_two (f:=1) size C.large ⟨k,rfl⟩ l r rfl (binary_gap C size k l)
  have v:=terminal_profiles_equal C.one C.domain C.A prime_two (f:=1) size C.large ui.profile wi.profile a b col.weight 1 C.one per
  have same:B=D:=Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by have:=C.large;omega)) v
  have bi:2^i<B:=binary_gap C size i j
  have bk:2^k<D:=binary_gap C size k l
  let V:=B*q₀^(r+1)
  have cap:B≤V:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have:=C.large;omega))
  have sw : W.sum=V-2^k:=by change W.sum=B*q₀^(r+1)-2^k;rw [same];exact wi.weight
  have su : U.sum=V-2^i:=ui.weight
  have wt:=col.weight
  rw [su,sw] at wt
  have gh:2^i<2^k:=by omega
  have bh:B=q₀^(l+1)*2^k:=same
  have wrep:W=word q₀ B (2^k) (r+1):=by rw [same]
  have urep:U=word q₀ B (2^i) (r+1):=rfl
  have eq:=binary_direct C size col.link
  by_cases low:a+1≤2^i
  · have cmp:=equal_depth_nonpositive C.one C.domain C.A prime_two (f:=1) size C.large ⟨i,rfl⟩ ⟨k,rfl⟩ gh
      (by omega:2^k<B) ⟨j+1,rfl⟩ ⟨l+1,bh⟩ (by omega:0<a+1) low (by omega:b+1+2^i=a+1+2^k) P (r+1)
    exact cmp (by rw [←urep,←wrep];exact col.link)
  · let t:=a+1-2^i
    have ha:a+1=t+2^i:=by dsimp[t];omega
    have hb:b+1=t+2^k:=by omega
    rw [urep,wrep] at eq
    rw [su,show a+1+(V-2^i)=V+t by omega,urep,wrep] at per
    exact binary_canonical_positive C.one C.domain C.A size C.large ⟨i,rfl⟩ ⟨k,rfl⟩ j l rfl bh gh (by omega) (r+1) a b
      (by omega) ha hb (by dsimp[t];omega) 1 C.one P col.pref per eq

private theorem positive_double {W:Word} (pos:PositiveFamily W) (len:W.length=2) :
    ∃s,ProfiledDouble C.one C.domain C.A (p:=2) C.large W s := by
  rcases positive_forms pos size with ⟨i,j,r,rfl⟩|⟨i,j,rfl⟩
  · rw [word_length] at len
    have eq:r=0:=by omega
    subst r;exact ⟨false,canonical_profiled_double C.one C.domain C.A prime_two (f:=1) size C.large
      ⟨i,rfl⟩ j rfl (binary_gap C size i j)⟩
  · exact ⟨true,exceptional_profiled_double C.one C.domain C.A prime_two (f:=1) size C.large i j⟩

private theorem exceptional_opposing {P W:Word} {a b:Nat} (i j:Nat) (pos:PositiveFamily W) (len:W.length=2)
    (col:FamilyCollision C P (noncanonicalDouble q₀ i j) W a b) : False := by
  obtain ⟨s,pf⟩:=positive_double C size pos len
  obtain ⟨c,nz,line⟩:=col.forward
  have ex:=exceptional_profiled_double C.one C.domain C.A prime_two (f:=1) size C.large i j
  exact profiled_double_disjoint C.one C.domain C.A prime_two (f:=1) size C.large ex pf (Or.inl rfl)
    a b col.unequal col.weight c nz line P col.link

/-- Two positive-deficit binary families of the same depth are separated
after every common prefix. This covers both canonical chains and every
positive-deficit exceptional double in either position. -/
theorem binary_positive_same_depth {P I J:Word} {a b:Nat} (lt:a<b) (pi:PositiveFamily I) (pj:PositiveFamily J)
    (len:I.length=J.length) (col:FamilyCollision C P I J a b) : False := by
  rcases positive_forms pi size with ⟨i,j,r,ei⟩|⟨i,j,ei⟩
  · rcases positive_forms pj size with ⟨k,l,s,ej⟩|⟨k,l,ej⟩
    · rw [ei,ej] at len col;exact canonical_equal_depth C size i j k l r s lt len col
    · rw [ej] at len col
      exact exceptional_opposing C size k l pi len (col.swap C)
  · rw [ei] at len col
    exact exceptional_opposing C size i j pj len.symm col

end MZV.ValueAlgebra.Context
