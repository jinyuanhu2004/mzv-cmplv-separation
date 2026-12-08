import ThakurOuterSymbol
import ThakurBinaryChartFactors
import CarlitzCanonicalDepth
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {K:Type u} [CutoffRing K]
private local instance {T:Type v} [CutoffRing T]:Std.Associative (fun a b:T=>a*b) := ⟨mul_assoc⟩
private local instance {T:Type v} [CutoffRing T]:Std.Commutative (fun a b:T=>a*b) := ⟨mul_comm⟩

def symKey (q d k:Nat):=total (tag q (k+2) (d+k) d)
def symWords (q d k:Nat):=wordTable q (d+k+1) k k
noncomputable def symRep (q d k:Nat):=representative (symKey q d k) (symWords q d k)
def symMass (K:Type u) [CutoffRing K] (q d k:Nat):=mass K (symKey q d k) (symWords q d k)
def symSize (q d k:Nat):=room (symKey q d k) (symWords q d k)

/-- Homogeneous leading layer of the finite reciprocal, after collecting
the commutative monomials in the ground field. -/
noncomputable def sym {E:Type v} [CutoffRing E] (C:ScalarMap K E) (q d k v:Nat) (c:Nat→E):E:=
  degreeSum (fun i=>if total (slope q d) (symRep q d k i)=v then C.cast (symMass K q d k i)*wordValue c (symRep q d k i) else 0) (symSize q d k)

theorem table_collect {E:Type v} [CutoffRing E] (C:ScalarMap K E) {q:Nat} (hq:1<q) (d k:Nat) (c:Nat→E) :
    trace (symWords q d k) (wordValue c)=degreeSum (fun i=>C.cast (symMass K q d k i)*wordValue c (symRep q d k i)) (symSize q d k) := by
  apply collect_words
  · exact fun _ h=>has_room _ h
  · intro w hw s hs eq
    obtain ⟨_,lw,bw⟩:=mem_table hq hw
    obtain ⟨_,ls,bs⟩:=mem_table hq hs
    exact tag_separates hq (by omega) (by omega) (by omega) (fun j hj=>by have:=bw j hj;omega) (fun j hj=>by have:=bs j hj;omega) eq

theorem sym_rep_hit {q:Nat} (hq:1<q) {d k i:Nat} (nz:symMass K q d k i≠0):
    total (fun i=>q^i) (symRep q d k i)=k ∧ ∀j∈symRep q d k i,j≤d+k := by
  obtain ⟨r,_,b⟩:=mem_table hq (rep_hit _ _ i (mass_has nz)).1
  exact ⟨r,fun j hj=>by have:=b j hj;omega⟩

theorem sym_account {q:Nat} (hq:1<q) (d:Nat) (w:List Nat):
    total (chartCost q d) w+total (slope q d) w=gamma q d*total (fun i=>q^i) w := by
  induction w with
  | nil=>simp [total]
  | cons i w ih=>simp only [total,Nat.mul_add];have e:=normalized_g_cost hq d i;rw [Nat.mul_comm (q^i) (gamma q d)] at e;omega

variable (one:(1:K)≠0) (hd:DomainLaw K)
local notation "R" => Coefficient one hd
local instance : CutoffRing R:=ambientRing one hd

private theorem symbol_word {q:Nat} (hq:1<q) (d:Nat) (w:List Nat):
    Reduction one hd (Lift (xpower one hd (total (chartCost q d) w))*wordValue (chartCoefficient one hd hq d) w)
      (wordValue (leadG q d) w) := by
  induction w with
  | nil=>
    change Reduction one hd (Lift ((incl one hd).cast 1)*1) 1
    rw [(incl one hd).one,show Lift (1:R)=1 from constants.one,mul_one];exact Reduction.oneR one hd
  | cons i w ih=>
    have r:=(g_chart one hd hq d i).mul one hd ih
    rw [total,x_add,Lift,constants.mul,wordValue,wordValue]
    classical
    have e (a b c e:Series R):(a*b)*(c*e)=(a*c)*(b*e):=by ac_rfl
    rw [e];exact r

theorem actual_layer (A:Alphabet K) {p f:Nat} (hp:PrimeBase p) (size:A.elems.length=p^f)
    (hq:1<A.elems.length) (d k h v:Nat)
    (height:ellDegree A.elems.length d*(k+1)=degreeOrder A one hd (k+1) d+h)
    (cost:gamma A.elems.length d*k=h+v):
    let q:=A.elems.length
    Reduction one hd (Lift (xpower one hd h)*chart one hd hq d k)
      (sym (comp constants (base one hd)) q d k v (leadG q d)) := by
  let q:=A.elems.length
  let V:ScalarMap K (Series R):=comp constants (base one hd)
  let G:=chartCoefficient one hd hq d
  let rep:=symRep q d k
  have rr:chart one hd hq d k=trace (symWords q d k) (wordValue G):=
    interpolator_words hq _ _ _ _ _ (Nat.le_refl _) (by omega)
  change Reduction one hd (Lift (xpower one hd h)*chart one hd hq d k) _
  rw [rr,table_collect V hq,←ds_times];unfold sym
  apply Reduction.sum;intro i _
  change Reduction one hd (Lift (xpower one hd h)*(V.cast (symMass K q d k i)*wordValue G (rep i)))
    (if total (slope q d) (rep i)=v then V.cast (symMass K q d k i)*wordValue (leadG q d) (rep i) else 0)
  by_cases nz:symMass K q d k i=0
  · simp only [nz,V.zero,zero_mul,mul_zero,ite_self];exact Reduction.zero one hd
  · obtain ⟨wt,_⟩:=sym_rep_hit hq nz
    have lb:=packet_monomial_bound A hp size hq one hd d k i nz
    change degreeOrder A one hd (k+1) d≤d*(k+1)+total (slope q d) (rep i)+gamma q d at lb
    have accounted:=sym_account hq d (rep i)
    change total (fun i=>q^i) (rep i)=k at wt
    rw [wt] at accounted
    change total (chartCost q d) (rep i)+total (slope q d) (rep i)=gamma q d*k at accounted
    have e:ellDegree q d*(k+1)=d*(k+1)+gamma q d*k+gamma q d:=by
      rw [←gamma_ellDegree hq,Nat.add_mul,Nat.mul_succ (gamma q d)];omega
    change ellDegree q d*(k+1)=degreeOrder A one hd (k+1) d+h at height
    change gamma q d*k=h+v at cost
    have lower:v≤total (slope q d) (rep i):=by omega
    let diff:=total (slope q d) (rep i)-v
    have diffH:diff+total (chartCost q d) (rep i)=h:=by dsimp only [diff];omega
    have word:=(x_red one hd diff).mul one hd (symbol_word one hd hq d (rep i))
    rw [←mul_assoc,Lift,←constants.mul,←x_add,diffH] at word
    have cr:=Reduction.from_eq one hd (chart_monomial one hd (constant_order one hd nz) 0)
    change Reduction one hd (V.cast (symMass K q d k i)) (V.cast (symMass K q d k i)) at cr
    have all:=cr.mul one hd word
    change Reduction one hd (Lift (xpower one hd h)*(V.cast (symMass K q d k i)*wordValue G (rep i)))
      (if total (slope q d) (rep i)=v then V.cast (symMass K q d k i)*wordValue (leadG q d) (rep i) else 0)
    rw [←mul_assoc,mul_comm (Lift (xpower one hd h)),mul_assoc]
    by_cases same:total (slope q d) (rep i)=v
    · rw [if_pos same];have z:diff=0:=by dsimp only [diff];omega
      simpa only [if_pos z,one_mul] using all
    · rw [if_neg same];have z:diff≠0:=by dsimp only [diff];omega
      simpa only [if_neg z,zero_mul,mul_zero] using all

end MZV.ThakurGauss
