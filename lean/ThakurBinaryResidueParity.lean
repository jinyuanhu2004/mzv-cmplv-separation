import ThakurBinarySaturatedReduced

namespace MZV.ThakurVisibility.BinaryPole
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzCanonical CarlitzInterpolation CarlitzCutoffInterpolation CarlitzResidues BinaryPrime
open Carlitz.Analytic (Bounded)
variable {R : Type u} [CutoffRing R]
private local instance {U : Type v} [CutoffRing U] : Std.Associative (fun x y:U=>x*y) := ⟨mul_assoc⟩
private local instance {U : Type v} [CutoffRing U] : Std.Commutative (fun x y:U=>x*y) := ⟨mul_comm⟩

private theorem parity_neg (x : R) (ch : (1:R)+1=0) : -x=x:=by
  have t:=congrArg (fun a:R=>a*x) ch
  exact (neg_unique (by simpa only [add_mul,one_mul,zero_mul] using t : x+x=0)).symm

theorem even_spread (F : Series R) : supported 2 0 (spread 2 F):=fun _ hk=>if_neg hk

theorem spread_even_iff (F : Series R) (h : supported 2 0 F) : spread 2 (decimate 2 F)=F:=by
  apply Series.ext;funext i
  change (if i%2=0 then F.coeff (2*(i/2)) else 0)=F.coeff i
  by_cases d:i%2=0
  · rw [if_pos d,show 2*(i/2)=i by omega]
  · rw [if_neg d,h i d]

private theorem mono_even (w : Nat) (x : R) (div : 2∣w) : supported 2 0 (monomial w x):=by
  intro i h;exact if_neg (fun eq=>h (by rw [eq,Nat.mod_eq_zero_of_dvd div]))

theorem even_interpolation (N : Nodes R 2) (k : Nat) :
    let M:=mapNodes constants N
    supported 2 0 (interpolator M (X 1) k) ∧ supported 2 0 (cutoffCoeff M (X 1) k) := by
  let M:=mapNodes constants N
  have zero : supported 2 0 (0:Series R):=fun _ _=>rfl
  have pow2 {f : Series R} (h:supported 2 0 f) : supported 2 0 (powK f 2):=by
    change supported 2 0 (f*(f*1));rw [mul_one];exact support_mul h h
  have numer (i : Nat) : supported 2 0 (numerator 2 M.t (X 1) i):=by
    induction i with
    | zero=>exact support_one _
    | succ i ih=>
      rw [numerator,show M.t=constants.cast N.t from rfl,←map_iter,Xpow,Nat.one_mul,sub_eq_add_neg]
      apply support_mul (i:=0) (j:=0)
      · apply support_add (mono_even 0 _ (Nat.dvd_zero _))
        intro j hj;change -(if j=2 then (1:R) else 0)=0;rw [if_neg (by omega),neg_zero]
      · exact pow2 ih
  have gg (i : Nat) : supported 2 0 (g M (X 1) i):=by
    unfold g;change supported 2 0 (invD (mapNodes constants N) i*_)
    rw [←map_invD];exact support_mul (mono_even 0 _ (Nat.dvd_zero _)) (numer i)
  have sum (f : Nat→Series R) (n : Nat) (all : ∀i,i<n→supported 2 0 (f i)) : supported 2 0 (degreeSum f n):=by
    induction n with
    | zero=>exact zero
    | succ n ih=>exact support_add (ih (fun i hi=>all i (by omega))) (all _ (by omega))
  induction k using Nat.strongRecOn with
  | ind k ih=>
    constructor
    · rw [interpolator];split
      · exact support_one _
      · apply sum;intro i _;split
        · rename_i l;exact support_mul (gg i) (ih (k-2^i) (by omega)).1
        · exact zero
    · rw [cutoffCoeff];split
      · exact support_one _
      · have inner:supported 2 0 (degreeSum (fun i=>if _h:0<2^(i+1)-1 ∧ 2^(i+1)-1≤k then
          g M (X 1) (i+1)*cutoffCoeff M (X 1) (k-(2^(i+1)-1)) else 0) (k+1)):=by
          apply sum;intro i _;split
          · rename_i l;exact support_mul (gg (i+1)) (ih _ (by omega)).2
          · exact zero
        intro t ht;exact (congrArg Neg.neg (inner t ht)).trans neg_zero

def oddSection (F : Series R) : Series R:=⟨fun i=>F.coeff (2*i+1)⟩

theorem even_strip {w : Nat} (a : R) (unit : HasUnitInverse a) (F : Series R)
    (even : supported 2 0 (nodeFactor (2*w) a*F)) (wp : 0<w) : supported 2 0 F:=by
  have bridge : oddSection (nodeFactor (2*w) a*F)=nodeFactor w a*oddSection F:=by
    apply Series.ext;funext i
    change (nodeFactor (2*w) a*F).coeff (2*i+1)=_
    rw [node_coeff,node_coeff]
    by_cases wi:w≤i
    · rw [if_pos wi,if_pos (by omega)];change _-F.coeff _=_-F.coeff _
      rw [show 2*i+1-2*w=2*(i-w)+1 by omega];rfl
    · rw [if_neg wi,if_neg (by omega)];rfl
  have h:oddSection (nodeFactor (2*w) a*F)=0:=by apply Series.ext;funext i;exact even _ (by omega : (2*i+1)%2≠0%2)
  rw [bridge,←mul_zero (nodeFactor w a)] at h
  have o:=cancel_node_unit wp ⟨unit.choose,(mul_comm ..).trans unit.choose_spec⟩ h
  intro i hi;have co:=congrArg (fun f:Series R=>f.coeff (i/2)) o
  change F.coeff (2*(i/2)+1)=0 at co;rw [show 2*(i/2)+1=i by omega] at co;exact co

theorem odd_factor (ch : (1:R)+1=0) (a : R) (F : Series R) (even : supported 2 0 (nodeFactor 1 a*F)) :
    F=nodeFactor 1 a*spread 2 (oddSection F) := by
  apply Series.ext;funext i;rw [node_coeff]
  by_cases par:i%2=0
  · have off:(if 1≤i then (spread 2 (oddSection F)).coeff (i-1) else 0)=0:=by
      by_cases w:1≤i
      · rw [if_pos w];exact if_neg (by omega)
      · rw [if_neg w]
    rw [off,sub_eq_add_neg,neg_zero,add_zero]
    have val:=even (i+1) (by omega)
    rw [node_coeff,if_pos (by omega),Nat.add_sub_cancel] at val
    have eq:F.coeff i=a*F.coeff (i+1):=by
      have z:=congrArg (·+F.coeff i) val
      change (a*F.coeff (i+1)-F.coeff i)+F.coeff i=0+F.coeff i at z
      rw [sub_eq_add_neg,add_assoc,left_neg,add_zero,zero_add] at z;exact z.symm
    change F.coeff i=a*(if i%2=0 then F.coeff (2*(i/2)+1) else 0)
    rw [if_pos par,show 2*(i/2)+1=i+1 by omega,eq]
  · have h:1≤i:=by omega
    rw [show (spread 2 (oddSection F)).coeff i=0 from if_neg par,mul_zero,if_pos h]
    change F.coeff i=0-(if (i-1)%2=0 then F.coeff (2*((i-1)/2)+1) else 0)
    rw [if_pos (by omega),show 2*((i-1)/2)+1=i by omega,sub_eq_add_neg,zero_add]
    exact (parity_neg _ ch).symm

theorem even_remainder {F G H : Series R} (evenF : supported 2 0 F)
    (evenH : supported 2 0 H) (eq : F+G=H) : supported 2 0 G:=by
  intro i hi;have h:=congrArg (fun Z:Series R=>Z.coeff i) eq
  change F.coeff i+G.coeff i=H.coeff i at h
  rwa [evenF i hi,zero_add,evenH i hi] at h

theorem relation_support {S : Type v} [CutoffRing S] {E : S→R→Prop} (zero : E 0 0)
    (fn : ∀{u a b},E u a→E u b→a=b) {r k : Nat} {F : Series S} {G : Series R}
    (fg : EqCoeffs E F G) (s : supported r k F) : supported r k G:=by
  intro i hi;have e:=fg i;rw [s i hi] at e;exact fn e zero

theorem odd_bound {F : Series R} {m : Nat} (bd : Bounded F (2*m+1)) : Bounded (oddSection F) m:=
  fun i hi=>bd (2*i+1) (by omega)

/-- Parity forces a linear factor and removes half the unknown coefficients
of the orbit-reduced gauge. -/
theorem first_parity_descent (ch : (1:R)+1=0) (a : R) (unit : HasUnitInverse a) {m : Nat}
    (pos : 0<m) (S F : Series R) (bd : Bounded S (2*m+1)) (ef : supported 2 0 F)
    (eq : spread 2 S+(nodeFactor 1 a*nodeFactor (2*m) a)*S=F) :
    ∃U:Series R,Bounded U m ∧ S=nodeFactor 1 a*spread 2 U ∧
      nodeFactor 1 a*spread 2 U+(nodeFactor 1 (powK a 2)*nodeFactor m a)*U=decimate 2 F := by
  have even:=even_remainder (even_spread S) ef eq
  rw [show (nodeFactor 1 a*nodeFactor (2*m) a)*S=nodeFactor (2*m) a*(nodeFactor 1 a*S) by ac_rfl] at even
  have f:=odd_factor ch a S (even_strip a unit _ even pos)
  let U:=oddSection S
  have diamond:nodeFactor 1 a*nodeFactor 1 a=nodeFactor 2 (powK a 2):=by
    rw [binary_factor ch (powK a 2),square_factor ch]
  have right:(nodeFactor 1 a*nodeFactor (2*m) a)*(nodeFactor 1 a*spread 2 U)=
      nodeFactor 2 (powK a 2)*(nodeFactor (2*m) a*spread 2 U):=by
    rw [←diamond];ac_rfl
  refine ⟨U,odd_bound bd,f,?_⟩
  have v:=congrArg (decimate 2) eq
  change decimate 2 (spread 2 S)+decimate 2 ((nodeFactor 1 a*nodeFactor (2*m) a)*S)=_ at v
  rw [decimate_spread (by decide : 0<2),f,right,show 2=2*1 from rfl,decimate_node (by decide : 0<2),decimate_node (by decide : 0<2),
    decimate_spread (by decide : 0<2),←mul_assoc] at v
  exact v

end MZV.ThakurVisibility.BinaryPole
