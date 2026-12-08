import ThakurBinaryQuarticMirror
namespace MZV.ThakurVisibility.BinaryPole.Quartic
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage BinaryPrime CarlitzCanonical
variable {K:Type u} [CutoffRing K]

private theorem along_powers (s l:Nat):along (K:=K) (mirror (2^s) (powers l))=vprod s l:=by
  induction l with
  | zero=>rfl
  | succ l ih=>
    change B (2^s*2^l-1)*along (mirror (2^s) (powers l))=B (2^(s+l)-1)*vprod s l
    rw [Nat.pow_add,ih]

private theorem lower8 (l:Nat):Lower 6 (mirror 8 (Hlist l)):=by
  intro u h;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h;have v:=(H_caps l).2 a ha
  change 6*a.1≤8*a.1-a.2;omega

private theorem lower4 (l:Nat):Lower 2 (mirror 4 (Hlist l)):=by
  intro u h;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h;have v:=(H_caps l).2 a ha
  change 2*a.1≤4*a.1-a.2;omega

/-- Exact reversal of the truncated coefficient at X⁻¹, followed by
precision-6m and precision-2m clearing of its two finite products. -/
theorem mirror_identity (ch:(1:K)+1=0) (l:Nat) :
    ∃H8 H4:Series K, B 4*Fstar l K=H8+X (4*2^l)*H4 ∧
      Low (6*2^l) (finiteDen8 l*H8) 1 ∧ Low (2*2^l) (finiteDen4 l*H4) 1:=by
  let m:=2^l
  have pos:0<m:=Nat.pow_pos (by decide)
  let J:=mirror 8 (Hlist l);let U:=mirror 4 (Hlist l)
  refine ⟨pref J m,pref U m,?_,?_,?_⟩
  · rw [reversed_test ch];exact scale_partial ch l m pos
  · have eq:along (K:=K) J=finiteDen8 l:=by
      change B 6*along (mirror (2^3) (powers l))=B 6*vprod 3 l;rw [along_powers]
    rw [←eq];exact clear_prefix ch 6 J (mirror_valid 8 _ (H_caps l).1) (lower8 l) m pos
  · have eq:along (K:=K) U=finiteDen4 l:=by
      change B 2*along (mirror (2^2) (powers l))=B 2*vprod 2 l;rw [along_powers]
    rw [←eq];exact clear_prefix ch 2 U (mirror_valid 4 _ (H_caps l).1) (lower4 l) m pos
end MZV.ThakurVisibility.BinaryPole.Quartic
