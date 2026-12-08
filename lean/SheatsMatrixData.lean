import SheatsPerturbation
namespace MZV.SheatsExchange
open Packets GeneralGrowth ExtensionGrowth

namespace Interval
variable {p f d : Nat} {U : List Nat} {w : Witness p f d U}
variable (I : Interval p f d U w)

def β := idx f I.s I.x
def poolAt (w : Witness p f d U) (k : Nat) := (w.A.drop k).flatten
def coordinate (k r : Nat) := height p f I.s (poolAt w k) r

private theorem usable (k : Nat) : ∀row∈w.A.drop k,packet p (p^f) row :=
  fun r hr => w.best.1.1 r ((List.drop_sublist _ _).subset hr)

private theorem coord_low (hp : 1<p) (hf : 0<f) (k r : Nat) : d-k≤I.coordinate k r := by
  have gt : 1<p^f := by simpa using Nat.pow_lt_pow_of_lt hp hf
  have h := (flatten_large hp hf _ (usable (w:=w) k) (I.s+(f-r))).1
  rw [List.length_drop,w.aLen] at h
  exact (Nat.le_div_iff_mul_le (by omega : 0<p^f-1)).mpr h

private theorem coord_succ (hp : 1<p) (hf : 0<f) {k : Nat} (kl : k<d) (r : Nat) :
    I.coordinate (k+1) r<I.coordinate k r := by
  have i : k<w.A.length := by simpa [w.aLen] using kl
  have hr := w.best.1.1 w.A[k] (List.getElem_mem ..)
  change _<height p f I.s (w.A.drop k).flatten r
  rw [List.drop_eq_getElem_cons i,List.flatten_cons,height_add hp hf _ _ _ hr.2 (spent_div _ (usable (w:=w) _))]
  have h := height_positive hp hf I.s _ hr r
  change I.coordinate (k+1) r < _+I.coordinate (k+1) r;omega

private theorem pinned (hp : 1<p) (hf : 0<f) {r : Nat} (pin : I.coordinate 0 r=d)
    {k : Nat} (kl : k≤d) : I.coordinate k r=d-k := by
  induction k with
  | zero => simpa using pin
  | succ k ih =>
    have h := ih (by omega)
    have step := I.coord_succ hp hf (k:=k) (by omega) r
    have l := I.coord_low hp hf (k+1) r;omega

def profile (hp : 1<p) (hf : 0<f) : Profile p f d I.alpha I.β where
  w := I.coordinate
  left := I.left
  right := Nat.mod_lt _ hf
  floor k _ r := I.coord_low hp hf k r
  full r ar rb := by simpa [coordinate,poolAt] using I.active r ar rb
  pin _ kle := I.pinned hp hf (by simpa [coordinate,poolAt] using I.alphaTight) kle
  advance _ klt := I.coord_succ hp hf klt
  source k _ r rf := by
    have v := heights_step hp hf I.s (poolAt w k) (spent_div _ (usable (w:=w) k)) r rf
    change height p f I.s (poolAt w k) r≤p*height p f I.s (poolAt w k) (r+1)
    rw [v];exact Nat.le_add_right ..

theorem original_counts (hp : 1<p) (hf : 0<f) (k r : Nat) (rf : r<f) :
    (I.profile hp hf).orig k r=countClass f I.s (poolAt w k) r := by
  have e := heights_step hp hf I.s (poolAt w k) (spent_div _ (usable (w:=w) k)) r rf
  change p*height p f I.s (poolAt w k) (r+1)-height p f I.s (poolAt w k) r=_
  rw [e,Nat.add_sub_cancel_left]

theorem new_endpoints (hp : 1<p) (hf : 0<f) (k : Nat) (kl : k≤d) :
    (I.profile hp hf).h k 0=d-k ∧ (I.profile hp hf).h k f=d-k := by
  have ht := height_at_zero hp hf I.s w.A w.best.1.1 I.atom w.A.length (Nat.le_refl _)
  rw [layerCoins,List.take_length,w.aLen] at ht
  have zz : I.coordinate k 0=d-k := I.pinned hp hf (by simpa [coordinate,poolAt] using ht) kl
  have end' : I.coordinate k f=I.coordinate k 0 := congrArg (·/(p^f-1)) (mass_end p f I.s (poolAt w k))
  have rb := (I.profile hp hf).right
  constructor
  · rw [(I.profile hp hf).outside (r:=0) (by omega)];exact zz
  · rw [(I.profile hp hf).outside (r:=f) (by omega)];exact end'.trans zz

theorem coins_zero (hp : 1<p) (hf : 0<f) (r : Nat) (rf : r<f) :
    (I.profile hp hf).δ d r=0 := by
  let P := I.profile hp hf
  have back (t : Nat) (le:t≤f) : P.h d (f-t)=0 := by
    induction t with
    | zero => simpa [P] using (I.new_endpoints hp hf d (Nat.le_refl _)).2
    | succ t ih =>
      have e := P.difference (r:=f-(t+1)) (by omega) d (Nat.le_refl _) hp
      rw [show f-(t+1)+1=f-t by omega,ih (by omega),Nat.mul_zero] at e
      omega
  have v := back (f-(r+1)) (by omega)
  rw [show f-(f-(r+1))=r+1 by omega] at v
  change p*P.h d (r+1)-P.h d r=0
  rw [v,Nat.mul_zero,Nat.zero_sub]

end Interval
end MZV.SheatsExchange
