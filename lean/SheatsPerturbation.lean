import SheatsInterval

/-! Suffix-height matrix perturbation, Sheats 6.2. Column zero is the
entire paid pool; successive columns remove the largest-weight summands
in the notation of Sheats. -/
namespace MZV.SheatsExchange

def paint (p a b : Nat) (w upper : Nat → Nat) (r : Nat) : Nat :=
  if a<r ∧ r≤b then min (upper r-1) (p*paint p a b w upper (r+1)) else w r
termination_by b+1-r
decreasing_by omega

theorem paint_out {p a b : Nat} (w upper : Nat → Nat) {r : Nat} (h : ¬(a<r ∧ r≤b)) :
    paint p a b w upper r=w r := by rw [paint,if_neg h]

theorem paint_in {p a b : Nat} (w upper : Nat → Nat) {r : Nat} (h : a<r ∧ r≤b) :
    paint p a b w upper r=min (upper r-1) (p*paint p a b w upper (r+1)) := by rw [paint,if_pos h]

private theorem paint_floor {p a b l : Nat} (hp : 1<p) (w upper : Nat → Nat)
    (outside : ∀r,l≤w r) (inside : ∀r,a<r → r≤b → l<upper r) (r : Nat) :
    l≤paint p a b w upper r := by
  by_cases active : a<r ∧ r≤b
  · rw [paint_in _ _ active]
    have t := paint_floor hp w upper outside inside (r+1)
    have mul := Nat.mul_le_mul_right (paint p a b w upper (r+1)) (show 1≤p by omega)
    rw [Nat.one_mul] at mul
    exact Nat.le_min.mpr ⟨by have := inside r active.1 active.2;omega,by omega⟩
  · rw [paint_out _ _ active];exact outside _
termination_by b+1-r
decreasing_by omega

structure Profile (p f d a b : Nat) where
  w : Nat → Nat → Nat
  left : a<b
  right : b<f
  floor : ∀k,k≤d → ∀r,d-k≤w k r
  full : ∀r,a<r → r≤b → d<w 0 r
  pin : ∀k,k≤d → w k a=d-k
  advance : ∀k,k<d → ∀r,w (k+1) r<w k r
  source : ∀k,k≤d → ∀r,r<f → w k r≤p*w k (r+1)

namespace Profile
variable {p f d a b : Nat} (P : Profile p f d a b)

def h : Nat → Nat → Nat
  | 0 => paint p a b (P.w 0) (P.w 0)
  | k+1 => paint p a b (P.w (k+1)) (h k)

def orig (k r : Nat) := p*P.w k (r+1)-P.w k r
def δ (k r : Nat) := p*P.h k (r+1)-P.h k r

theorem outside {r : Nat} (out : ¬(a<r ∧ r≤b)) (k : Nat) : P.h k r=P.w k r := by
  cases k <;> apply paint_out _ _ out

theorem low (hp : 1<p) (k : Nat) (le : k≤d) (r : Nat) : d-k≤P.h k r := by
  induction k generalizing r with
  | zero => exact paint_floor hp _ _ (P.floor 0 (Nat.zero_le _)) (fun r hi hb => by simpa using P.full r hi hb) r
  | succ k ih =>
    apply paint_floor hp _ _ (P.floor _ le) _ r
    intro x _ _
    have t := ih (by omega) x
    omega

theorem down (hp : 1<p) {k : Nat} (lt : k<d) (r : Nat) : P.h (k+1) r<P.h k r := by
  by_cases active : a<r ∧ r≤b
  · change paint p a b _ _ r<_
    rw [paint_in _ _ active]
    have floor := P.low hp k (by omega) r
    exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by omega)
  · rw [P.outside active,P.outside active];exact P.advance k lt r

private theorem inside_shift {r : Nat} (act : a<r ∧ r≤b) (k : Nat) :
    P.h k r≤p*P.h k (r+1) := by
  cases k <;> apply Nat.le_trans (Nat.le_of_eq (paint_in _ _ act)) (Nat.min_le_right ..)

theorem difference {r : Nat} (rl : r<f) (k : Nat) (kl : k≤d) (hp : 1<p) :
    p*P.h k (r+1)=P.h k r+P.δ k r := by
  have le : P.h k r≤p*P.h k (r+1) := by
    by_cases act : a<r ∧ r≤b
    · exact P.inside_shift act k
    · by_cases eq : r=a
      · subst r
        rw [P.outside (r:=a) (by omega),P.pin k kl]
        have l := P.low hp k kl (a+1)
        have v := Nat.mul_le_mul_right (P.h k (a+1)) (show 1≤p by omega)
        rw [Nat.one_mul] at v;omega
      · rw [P.outside act,P.outside (r:=r+1) (by omega)]
        exact P.source k kl r rl
  dsimp only [δ];omega

theorem fixed {r : Nat} (out : r<a ∨ b<r) (k : Nat) : P.δ k r=P.orig k r := by
  simp only [δ,orig,P.outside (r:=r) (by omega),P.outside (r:=r+1) (by omega)]

theorem last_full : P.δ 0 b=P.orig 0 b+1 := by
  have act : a<b ∧ b≤b := ⟨P.left,Nat.le_refl _⟩
  have old := P.source 0 (Nat.zero_le _) b P.right
  have big := P.full b P.left (Nat.le_refl _)
  change p*P.h 0 (b+1)-paint p a b (P.w 0) (P.w 0) b = p*P.w 0 (b+1)-P.w 0 b+1
  rw [P.outside (r:=b+1) (by omega),paint_in _ _ act,paint_out _ _ (r:=b+1) (by omega),
    Nat.min_eq_left (by omega)]
  omega

theorem first_full (hp : 1<p) {r : Nat} (left : a<r) (right : r<b) : P.δ 0 r≤P.orig 0 r-(p-1) := by
  have act : a<r ∧ r≤b := ⟨left,by omega⟩
  have next : a<r+1 ∧ r+1≤b := by omega
  have source := P.source 0 (Nat.zero_le _) r (by have := P.right;omega)
  have big := P.full (r+1) next.1 next.2
  have up : P.h 0 (r+1)+1≤P.w 0 (r+1) := by
    change paint p a b _ _ (r+1)+1≤_
    rw [paint_in _ _ next]
    have le := Nat.min_le_left (P.w 0 (r+1)-1) (p*paint p a b (P.w 0) (P.w 0) (r+2))
    omega
  have t := Nat.mul_le_mul_left p up;rw [Nat.mul_succ] at t
  change p*P.h 0 (r+1)-paint p a b (P.w 0) (P.w 0) r≤_
  rw [paint_in _ _ act]
  change p*P.h 0 (r+1)-min (P.w 0 r-1) (p*P.h 0 (r+1))≤p*P.w 0 (r+1)-P.w 0 r-(p-1)
  have positive := P.full r left (by omega)
  by_cases le : P.w 0 r-1≤p*P.h 0 (r+1)
  · rw [Nat.min_eq_left le];omega
  · rw [Nat.min_eq_right (by omega)];omega

theorem boundary_full (hp : 1<p) : P.δ 0 a+p≤P.orig 0 a := by
  have next : a<a+1 ∧ a+1≤b := by have := P.left;omega
  have big := P.full (a+1) next.1 next.2
  have upper : P.h 0 (a+1) < P.w 0 (a+1) := by
    change paint p a b _ _ (a+1)<_
    rw [paint_in _ _ next]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by omega)
  have t := Nat.mul_le_mul_left p (show P.h 0 (a+1)+1≤P.w 0 (a+1) from upper)
  rw [Nat.mul_succ] at t
  have diff := P.difference (r:=a) (by have := P.left;have := P.right;omega) 0 (Nat.zero_le _) hp
  rw [P.outside (r:=a) (by omega)] at diff
  unfold orig;omega

theorem retreat (hp : 1<p) {r k : Nat} (kl : k<d) (left : a≤r) (right : r≤b) :
    P.δ (k+1) r≤P.δ k r-(p-1) := by
  have next := P.down hp kl (r+1)
  have step := Nat.mul_le_mul_left p (show P.h (k+1) (r+1)+1≤P.h k (r+1) from next)
  rw [Nat.mul_succ] at step
  have diff := P.difference (r:=r) (by have := P.right;omega) k (by omega) hp
  have diff' := P.difference (r:=r) (by have := P.right;omega) (k+1) (by omega) hp
  by_cases eq : r=a
  · subst r
    rw [P.outside (r:=a) (by omega),P.pin k (by omega)] at diff
    rw [P.outside (r:=a) (by omega),P.pin (k+1) (by omega)] at diff'
    omega
  · have act : a<r ∧ r≤b := by omega
    change p*P.h (k+1) (r+1)-paint p a b _ _ r≤_
    rw [paint_in _ _ act]
    change p*P.h (k+1) (r+1)-min (P.h k r-1) (p*P.h (k+1) (r+1)) ≤ _
    omega

end Profile
end MZV.SheatsExchange
