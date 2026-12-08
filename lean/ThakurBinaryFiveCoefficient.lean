import ThakurBinaryFiveJet
import ThakurBinaryPolynomialCertificates
import ThakurDoubleJets

namespace MZV.ThakurGauss.BinaryFive
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra WordCuts OrdinaryGauge
open ThakurVisibility.BinaryShape ThakurVisibility.BinaryPrime
open CarlitzCanonical.Polynomial (Poly)
variable {K : Type u} [CutoffRing K] (one : (1:K)≠0) (hd : DomainLaw K)
local notation "R" => Coefficient one hd
local notation "θ" => theta one hd
local notation "I" => incl one hd
local instance : CutoffRing R:=ambientRing one hd
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y:T=>x*y):=⟨mul_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y:T=>x*y):=⟨mul_comm⟩
private local instance {T : Type v} [CutoffRing T] : Std.Associative (fun x y:T=>x+y):=⟨add_assoc⟩
private local instance {T : Type v} [CutoffRing T] : Std.Commutative (fun x y:T=>x+y):=⟨add_comm⟩

def fiveCoefficient (J:Nat) : Series K:=(1+X (2*J)+X (3*J)+X (5*J))*reciprocalGap (8*J)

private theorem cancel {T:Type v} [CutoffRing T] {a b c d:T} (u:a*b=1) (e:a*c=a*d):c=d:=by
  have h:=congrArg (b*·) e;simpa only [←mul_assoc,mul_comm b a,u,one_mul] using h

private theorem polynomial_identity {S:Type v} [CutoffRing S] (ch:(1:S)+1=0) (x:S):
    powK (1+x) 5*(1+powK x 2+powK x 3+powK x 5)=(1+x+powK x 2)*(1+powK x 8):=by
  open ThakurVisibility.BinaryPole.Certificate in
    have cert:times (power (plus uno varX) 5) (plus (plus (plus uno (power varX 2)) (power varX 3)) (power varX 5))=
      times (plus (plus uno varX) (power varX 2)) (plus uno (power varX 8)):=by decide
    simpa only [times_value ch,power_value ch,plus_value ch,value_uno,value_X] using congrArg (value x) cert

private theorem five_unit (ch:(1:Series K)+1=0) (J:Nat) (p:0<J):
    powK (1+X J) 5*fiveCoefficient (K:=K) J=1+X J+X (2*J):=by
  have unit (n:Nat) (np:0<n):(1+X n:Series K)*reciprocalGap n=1:=by
    have e:=reciprocalGap_unit (K:=K) n np
    rwa [sub_eq_add_neg,show -(X n:Series K)=X n from (neg_unique (twice ch _)).symm] at e
  have id:=polynomial_identity ch (X J)
  simp only [Xpow,Nat.mul_comm J] at id
  rw [fiveCoefficient,←mul_assoc,id,mul_assoc,unit _ (by omega),mul_one]

private theorem normalized {J:Nat} (p:0<J) (ch:(1:Series K)+1=0) (v:R)
    (iv:powK (powK θ (2*J)+powK θ J) 5*v=1+(powK θ (2*J)+powK θ J)):
    powK θ (8*J)*v=(I).cast (fiveCoefficient J):=by
  let t:=powK θ (2*J);let a:=powK θ J
  let L:Series K:=1+X J;let M:Series K:=L+X (2*J)
  have xu:a*(I).cast (X J)=1:=theta_exponents one hd J
  have tu:t*(I).cast (X (2*J))=1:=theta_exponents one hd _
  have au:t*(I).cast (X J)=a:=by
    change powK θ (2*J)*_=_
    rw [show 2*J=J+J by omega,FieldMoments.pow_add,mul_assoc,xu,mul_one]
  have tl:t*(I).cast L=t+a:=by dsimp only [L];rw [(I).add,(I).one,mul_add,mul_one,au]
  have tm:t*(I).cast M=1+(t+a):=by dsimp only [M];rw [(I).add,mul_add,tl,tu,add_comm]
  have eq:t*((I).cast (powK L 5)*(powK θ (8*J)*v))=t*(I).cast M:=by
    rw [tm,←iv,←tl,(I).pow,pow_mul]
    have e:t*powK θ (8*J)=powK t 5:=by
      change powK θ (2*J)*powK θ (8*J)=powK (powK θ (2*J)) 5
      rw [←FieldMoments.pow_add,pow_iters];congr 1;omega
    rw [←e]
    let b:=powK ((I).cast L) 5;let c:=powK θ (8*J)
    change t*(b*(c*v))=((t*c)*b)*v;ac_rfl
  have match₀:=cancel tu eq
  have lu:L*reciprocalGap J=1:=by
    have e:=reciprocalGap_unit (K:=K) J p
    rwa [sub_eq_add_neg,show -(X J:Series K)=X J from (neg_unique (twice ch _)).symm] at e
  have uu:(I).cast (powK L 5)*(I).cast (powK (reciprocalGap J) 5)=1:=by rw [←(I).mul,←pow_mul,lu,pow_one_base,(I).one]
  apply cancel uu
  rw [match₀,←(I).mul,five_unit ch J p]

/-- For the scaled (3,5) and (1,2,5) families, the normalized first-node
coefficient is periodic with residues 0, 2J, 3J and 5J modulo 8J. -/
theorem scaled_five_coefficient (A:Alphabet K) (size:A.elems.length=2) (hq:1<A.elems.length)
    (W:Word) (fam:W=[3,5] ∨ W=[1,2,5]) (i a:Nat) (D:Poly R)
    (all:∀u T,W.map (2^i*·)=u++T→T≠[]→Weak.Eulerian A T)
    (rep:Represents one hd hq (8*2^i) (fun n=>cutoff (powerSum A) n (W.map (2^i*·))) D):
    ((firstChart one hd).cast (headPoly one hd hq a*D)).coeff (8*2^i)=(I).cast (fiveCoefficient (2^i)):=by
  let J:=2^i;let Δ:=powK θ 2+θ
  have wt:W.sum=8:=by rcases fam with rfl|rfl <;> decide
  have pw:Positive W:=by rcases fam with rfl|rfl <;> simp [Positive]
  have sz:A.elems.length=2^1:=by simpa using size
  have sub:∀u T,W=u++T→T≠[]→Weak.Eulerian A T:=by
    intro u T cut ne
    apply (FrobeniusDescent.eulerian_frobenius A one hd prime_two sz hq T (fun z hz=>pw z (cut ▸ List.mem_append_right u hz)) i).mp
    apply all (u.map (2^i*·)) _ (by rw [cut,List.map_append])
    intro e;exact ne (List.map_eq_nil_iff.mp e)
  obtain ⟨Z,rz⟩:=strict_cutoffs one hd A prime_two sz hq W pw sub;rw [wt] at rz
  obtain ⟨H,shape,ev⟩:=exceptional_five_factor one hd A size hq W fam Z rz
  have rd:=numerator_power one hd A prime_two sz hq W 8 i Z rz
  have eq:D=powK Z J:=represents_unique one hd hq rep rd
  let G:=headPoly one hd hq a
  have fac:G*D=powK (lin θ) (8*J)*(G*powK H J):=by rw [eq,shape,pow_mul,pow_iters,←mul_assoc,mul_comm G (powK (lin θ) (8*J)),mul_assoc]
  rw [first_factor_value one hd _ _ _ fac,(Polynomial.evaluate _).mul,chart_head_one one hd A prime_two sz hq a,one_mul,(Polynomial.evaluate _).pow]
  have ch:(1:R)+1=0:=by simpa only using ThakurVisibility.BinaryPlace.char_two one hd A size (1:R)
  have chK:(1:K)+1=0:=by
    have c:=characteristic_of_prime_power A one hd prime_two sz
    simpa only [PacketCoefficients.natScalar,zero_add] using c.vanishes
  have chS:(1:Series K)+1=0:=by rw [←constants.one,←constants.add,chK,constants.zero]
  have fr(x y:R):powK (x+y) J=powK x J+powK y J:=by
    cases i with
    | zero=>simp only [J,Nat.pow_zero,powK,mul_one]
    | succ i=>exact (iter_frobenius (binary_frobenius ch) (Nat.succ_pos i)).add x y
  have powd:powK Δ J=powK θ (2*J)+powK θ J:=by dsimp only [Δ];rw [fr,pow_iters]
  apply normalized one hd (Nat.pow_pos (by decide:0<2)) chS
  have e:=congrArg (fun x:R=>powK x J) ev
  change powK (powK Δ 5*(Polynomial.evaluate θ).cast H) J=powK (1+Δ) J at e
  rwa [pow_mul,pow_swap Δ 5 J,fr 1 Δ,pow_one_base,powd] at e

end MZV.ThakurGauss.BinaryFive
