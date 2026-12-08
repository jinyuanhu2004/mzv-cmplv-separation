import ThakurBinaryPolynomialCertificates
namespace MZV.ThakurVisibility.BinaryPole.Certificate
open BinaryPrime
private def digits : Nat → Nat → Bits
  | 0,_=>[]
  | k+1,v=>push (v%2==1) (digits k (v/2))

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem degree3 {K : Type u} [CutoffRing K] (P : Place K 3) : quarticTest P.α (2^(3-2))≠0 :=
  certify P (j:=1) (by decide) (by decide) (digits 5 0x15) (digits 5 0x14) (by decide)

private theorem degree4 {K : Type u} [CutoffRing K] (P : Place K 4) : quarticTest P.α (2^(4-2))≠0 :=
  certify P (j:=2) (by decide) (by decide) (digits 9 0x17d) (digits 17 0x16cdb) (by decide)

private theorem degree5 {K : Type u} [CutoffRing K] (P : Place K 5) : quarticTest P.α (2^(5-2))≠0 :=
  certify P (j:=1) (by decide) (by decide) (digits 29 0x134d34b9) (digits 53 0x12072a6d94d33f) (by decide)

private theorem degree6 {K : Type u} [CutoffRing K] (P : Place K 6) : quarticTest P.α (2^(6-2))≠0 :=
  certify P (j:=2) (by decide) (by decide) (digits 59 0x70f0e0b1c455569) (digits 115 0x76bcb799123b20712a755fd1cb2c1) (by decide)

/-- In degrees three through six the test is nonzero at every exact-degree
place. The certificates give a lower bracket as a polynomial combination
of the test and X^(2^n)+X. -/
theorem small_nonzero {K : Type u} [CutoffRing K] {n : Nat} (P : Place K n) (lo:3≤n) (hi:n≤6) :
    quarticTest P.α (2^(n-2))≠0:=by
  have a:n=3∨n=4∨n=5∨n=6:=by omega
  rcases a with rfl|rfl|rfl|rfl
  · exact degree3 P
  · exact degree4 P
  · exact degree5 P
  · exact degree6 P
end MZV.ThakurVisibility.BinaryPole.Certificate
