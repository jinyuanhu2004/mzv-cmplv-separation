import ThakurBinaryMirrorIdentity
import ThakurBinaryQuarticDegree
import ThakurBinarySaturation
namespace MZV.ThakurVisibility.BinaryPole.Quartic
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage BinaryPrime CarlitzCanonical CarlitzResidues Joint
open CarlitzCanonical.Polynomial (Poly)
variable {K:Type u} [CutoffRing K]
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x+y):=⟨add_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x+y):=⟨add_comm⟩

theorem Low.plus {N:Nat} {F G H I:Series K} (fg:Low N F G) (hi:Low N H I):Low N (F+H) (G+I):=
  fun i l=>by change F.coeff i+H.coeff i=G.coeff i+I.coeff i;rw [fg i l,hi i l]

theorem Low.shifted {N M:Nat} {F G:Series K} (z:Low N F G) (j:Nat) (lim:M≤N+j) : Low M (X j*F) (X j*G):=by
  intro i lo;rw [Xcoeff,Xcoeff];by_cases ji:j≤i
  · rw [if_pos ji,if_pos ji,z _ (by omega)]
  · rw [if_neg ji,if_neg ji]

private theorem B_square (ch:(1:K)+1=0) (n:Nat): B (K:=K) n*B n=B (2*n):=by
  have eq:=bin_square ch (1:K) n
  simpa only [bin,B,powK,one_mul] using eq

private theorem bound_B (n:Nat):Bounded (B (K:=K) n) n:=by
  apply bounded_add (F:=1) (G:=X n)
  · intro i hi;exact bounded_X 0 i (by omega)
  · exact bounded_X n

private theorem vfirst (s l:Nat):vprod (K:=K) s (l+1)=B (2^s-1)*vprod (s+1) l:=by
  induction l with
  | zero=>simp [vprod]
  | succ l ih=>
    change B (2^(s+(l+1))-1)*vprod s (l+1)=B (2^s-1)*(B (2^(s+1+l)-1)*vprod (s+1) l)
    rw [ih,show s+(l+1)=s+1+l by omega];ac_rfl

private theorem vbound (r:Nat):Bounded (vprod (K:=K) 3 r) (2^(r+3)-8):=by
  induction r with
  | zero=>exact bounded_X 0
  | succ r ih=>
    have g:=bounded_mul (bound_B (K:=K) (2^(3+r)-1)) ih
    have p:2^3≤2^(r+3):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    have eq:2^(r+1+3)=2*2^(r+3):=by rw [show r+1+3=r+3+1 by omega,Nat.pow_succ,Nat.mul_comm]
    intro i hi;apply g i;rw [Nat.add_comm 3 r];change 8≤2^(r+3) at p;omega

private theorem den_factors (r:Nat) :
    let M:=2^(r+3)-1;let T:=vprod (K:=K) 3 r
    finiteDen8 (r+3)=B 6*(T*den M) ∧
    finiteDen4 (r+3)=B 2*(B 3*(T*(B M*B (2*M+1)))):=by
  let M:=2^(r+3)-1;let T:=vprod (K:=K) 3 r
  have pos:0<2^(r+3):=Nat.pow_pos (by decide)
  have f₁:2^(3+r)-1=M:=by rw [Nat.add_comm]
  have f₂:2^(3+(r+1))-1=2*M+1:=by rw [show 3+(r+1)=r+3+1 by omega,Nat.pow_succ];dsimp[M];omega
  have f₃:2^(3+(r+2))-1=4*M+3:=by rw [show 3+(r+2)=r+3+1+1 by omega,Nat.pow_succ,Nat.pow_succ];dsimp[M];omega
  constructor
  · change B 6*(B (2^(3+(r+2))-1)*(B (2^(3+(r+1))-1)*(B (2^(3+r)-1)*T)))=B 6*(T*den M)
    rw [f₁,f₂,f₃,den];ac_rfl
  · rw [finiteDen4,vfirst 2 (r+2)]
    change B 2*(B 3*(B (2^(3+(r+1))-1)*(B (2^(3+r)-1)*T)))=B 2*(B 3*(T*(B M*B (2*M+1))))
    rw [f₁,f₂];ac_rfl

private theorem poly_shape (M:Nat):poly (K:=K) M numeratorBlocks=B 2*B (4*M+3)+X (4*M+4)*B 3:=by
  simp only [numeratorBlocks,poly,exp,Nat.zero_mul,Nat.zero_add,add_zero,B,mul_add,add_mul,one_mul,mul_one,←X_add]
  change X 0+(_+(_+(_+(_+_))))=_
  rw [show 2+(4*M+3)=4*M+5 by omega,show 4*M+4+3=4*M+7 by omega]
  change 1+(_+(_+(_+(_+_))))=_;ac_rfl

/-- Cancellation of the finite remaining Euler factors yields exactly the
sixth-block congruence. -/
theorem clearing (ch:(1:K)+1=0) (r:Nat) (A C F H8 H4:Series K)
    (quot:B (4*2^(r+3)-1)*A=C*F)
    (mir:B 4*F=H8+X (4*2^(r+3))*H4)
    (lo8:Low (6*2^(r+3)) (finiteDen8 (r+3)*H8) 1)
    (lo4:Low (2*2^(r+3)) (finiteDen4 (r+3)*H4) 1):
    let m:=2^(r+3);let M:=m-1;let T:=vprod (K:=K) 3 r
    Low (6*M+1) (den M*(A*(B 4*(B 6*(T*B 2))))) (poly M numeratorBlocks*C):=by
  let m:=2^(r+3);let M:=m-1;let W:=6*M+1;let T:=vprod (K:=K) 3 r
  let H:=B (K:=K) (4*M+3);let Z:=X (K:=K) (4*m)
  let L:=den M*(A*(B 4*(B 6*(T*B 2))))
  have mp:0<m:=Nat.pow_pos (by decide)
  have id:4*m-1=4*M+3:=by dsimp[M];omega
  change B (4*m-1)*A=C*F at quot;rw [id] at quot
  have factors:=den_factors (K:=K) r
  change finiteDen8 (r+3)=B 6*(T*den M) ∧ finiteDen4 (r+3)=B 2*(B 3*(T*(B M*B (2*M+1)))) at factors
  have cross:finiteDen8 (r+3)*B 2=finiteDen4 (r+3)*(B 3*H):=by
    rw [factors.1,factors.2,←show B (K:=K) 3*B 3=B 6 from B_square ch 3,den]
    dsimp only [H];ac_rfl
  have exactEq:H*L=C*((finiteDen8 (r+3)*B 2)*H8+Z*((B 3*H)*(finiteDen4 (r+3)*H4))):=by
    calc _ = (H*A)*(B 4*(finiteDen8 (r+3)*B 2)):=by rw [factors.1];dsimp only [L];ac_rfl
         _ = C*((finiteDen8 (r+3)*B 2)*(B 4*F)):=by rw [show H*A=C*F from quot];ac_rfl
         _ = _:=by rw [mir,mul_add];change C*((finiteDen8 (r+3)*B 2)*H8+(finiteDen8 (r+3)*B 2)*(Z*H4))=_
                   rw [cross];ac_rfl
  have xl:W≤6*m:=by dsimp[W,M];omega
  have yl:W≤2*m+4*m:=by omega
  have small8:Low W ((finiteDen8 (r+3)*B 2)*H8) (B 2):=by
    have h:=(Low.refl (B (K:=K) 2) W).mul (lo8.mono (by exact xl))
    rw [mul_one] at h
    rw [show (finiteDen8 (r+3)*B 2)*H8=B 2*(finiteDen8 (r+3)*H8) by ac_rfl];exact h
  have small4:=((Low.refl (B 3*H) (2*m)).mul lo4).shifted (4*m) yl
  rw [mul_one] at small4
  have e:Low W (H*L) (C*(B 2+Z*(B 3*H))):=by
    rw [exactEq];exact (Low.refl C W).mul (small8.plus small4)
  have near:Low W (H*H) 1:=by
    dsimp only [H];rw [B_square ch];apply B_low;dsimp[W,M];omega
  have a₀:Low W L (H*(H*L)):=by
    have h:=near.symm.mul (Low.refl L W);simpa only [one_mul,mul_assoc] using h
  have a₁:=a₀.trans ((Low.refl H W).mul e)
  have eliminate:Low W (H*(C*(B 2+Z*(B 3*H)))) (C*(B 2*H+Z*B 3)):=by
    rw [show H*(C*(B 2+Z*(B 3*H)))=C*(B 2*H)+(C*(Z*B 3))*(H*H) by simp only [mul_add];ac_rfl,mul_add C]
    have h:=(Low.refl (C*(Z*B 3)) W).mul near
    rw [mul_one] at h
    exact (Low.refl _ W).plus h
  have out:=a₁.trans eliminate
  have p:poly (K:=K) M numeratorBlocks=B 2*H+Z*B 3:=by rw [poly_shape,show 4*M+4=4*m by dsimp[M];omega]
  change Low W L (poly M numeratorBlocks*C);rw [p,mul_comm];exact out

/-- At every rank at least seven, some exact-degree place detects the
universal obstruction. No assumption on the prefix or on interpolators
enters this arithmetic statement. -/
theorem large_nonzero (A:Alphabet K) (one:(1:K)≠0) (hd:DomainLaw K) (size:A.elems.length=2)
    {n:Nat} (large:7≤n) : ∃P:Place K n,quarticTest P.α (2^(n-2))≠0:=by
  apply Classical.byContradiction;intro no
  have van (P:Place K n):quarticTest P.α (2^(n-2))=0:=by
    apply Classical.byContradiction;intro nz;exact no ⟨P,nz⟩
  let r:=n-5;let m:=2^(r+3);let M:=m-1;let S:=2^(n/2+1)-2;let C:=lowerReversed K (n/2)
  have ln:n-2=r+3:=by dsimp[r];omega
  have N:2^n=4*m:=by
    rw [show n=(n-2)+2 by omega,Nat.pow_add,ln,Nat.mul_comm]
  have margin:S+8<M:=by
    have j:=MZV.ThakurBinarySaturation.binary_margin (n:=n) (H:=S) large (Nat.le_refl _)
    rw [ln] at j;exact j
  have ch:(1:K)+1=0:=by
    have v:=characteristic_of_prime_power A one hd BinaryShape.prime_two (f:=1) (by simpa using size)
    simpa only [PacketCoefficients.natScalar,zero_add] using v.vanishes
  obtain ⟨A₀,bA,quot⟩:=quotient_reversal A one hd size (by omega) van (quartic_test_degree _)
  change B (2^n-1)*A₀=C*Fstar (n-2) K at quot
  rw [ln,N] at quot
  obtain ⟨H8,H4,mir,lo8,lo4⟩:=mirror_identity (K:=K) ch (r+3)
  have cong:=clearing ch r A₀ C _ H8 H4 quot mir lo8 lo4
  let T:=vprod (K:=K) 3 r
  have bt:Bounded T (m-8):=vbound r
  have bW:=bounded_mul bA (bounded_mul (bound_B (K:=K) 4) (bounded_mul (bound_B (K:=K) 6) (bounded_mul bt (bound_B 2))))
  have height:2^n+(2^(n/2+1)-2)-8+(4+(6+(m-8+2)))≤6*M-1:=by
    change 2^n+S-8+(4+(6+(m-8+2)))≤6*M-1
    rw [N];dsimp only [M] at margin ⊢;omega
  have info:=lower_info (K:=K) (n/2)
  exact sixth_contradiction one ch M S margin (A₀*(B 4*(B 6*(T*B 2)))) C info.2 info.1
    (fun i hi=>bW i (by omega)) cong

end MZV.ThakurVisibility.BinaryPole.Quartic
