import WeakSeries
import CarlitzInterpolationAmbient

/-! Coefficientwise convergence in the fraction field, with an eventually
common denominator. This suffices for each finite interpolation identity. -/
namespace MZV.FractionLimit
open Thakur WordCuts Joint CutoffRing Carlitz FieldMoments FiniteFieldAverage
open ValueAlgebra Carlitz.Analytic.Weak
variable {K : Type u} [CutoffRing K] {hd : DomainLaw K}

def Tends (X : Nat → Ambient K hd) (x : Ambient K hd) :=
  ∃ (d : Series K) (nz : d≠0) (P : Nat→Series K) (b : Series K) (B : Nat),
    (∀ n, B≤n → X n=frac hd (P n) d nz) ∧ x=frac hd b d nz ∧ Limit P b

theorem const (s : Ambient K hd) : Tends (fun _ => s) s := by
  induction s using Quotient.inductionOn with
  | _ a => exact ⟨a.den,a.nz,fun _=>a.num,a.num,0,fun _ _=>rfl,rfl,fun _=>⟨0,fun _ _ _ _=>rfl⟩⟩

theorem lifted (one : (1:K)≠0) {S : Nat→Series K} {s : Series K} (l : Limit S s) :
    Tends (fun n=>embed one hd (S n)) (embed one hd s) :=
  ⟨1,seriesOne one,S,s,0,fun _ _=>rfl,rfl,l⟩

theorem congr {X Y : Nat→Ambient K hd} {x : Ambient K hd} (l : Tends X x)
    (B : Nat) (eq : ∀ n,B≤n → X n=Y n) : Tends Y x := by
  obtain ⟨d,nz,P,b,L,rep,vl,lim⟩ := l
  exact ⟨d,nz,P,b,max L B,fun n hn=> (eq n (Nat.le_trans (Nat.le_max_right ..) hn)).symm.trans
    (rep n (Nat.le_trans (Nat.le_max_left ..) hn)),vl,lim⟩

theorem shift {X : Nat→Ambient K hd} {x : Ambient K hd} (l : Tends X x) (k : Nat) :
    Tends (fun n=>X (n-k)) x := by
  obtain ⟨d,nz,P,b,L,rep,vl,lim⟩ := l
  refine ⟨d,nz,fun n=>P (n-k),b,L+k,fun n hn=>rep _ (by omega),vl,?_⟩
  intro j; obtain ⟨J,hh⟩ := lim j
  exact ⟨J+k,fun n hn=>hh (n-k) (by omega)⟩

omit [CutoffRing K] in
private theorem combine {P Q : Nat→Series K} {p q : Series K} (lp : Limit P p) (lq : Limit Q q)
    (op : Series K→Series K→Series K) (respects : ∀ j a b c d,
      agrees j a b → agrees j c d → agrees j (op a c) (op b d)) :
    Limit (fun n=>op (P n) (Q n)) (op p q) := by
  intro j; obtain ⟨S,x⟩:=lp j; obtain ⟨T,y⟩:=lq j
  exact ⟨max S T,fun n hn=>respects j _ _ _ _ (x _ (Nat.le_trans (Nat.le_max_left ..) hn)) (y _ (Nat.le_trans (Nat.le_max_right ..) hn))⟩

theorem product {X Y : Nat→Ambient K hd} {x y : Ambient K hd}
    (lx : Tends X x) (ly : Tends Y y) :
    Tends (fun n=>times hd (X n) (Y n)) (times hd x y) := by
  obtain ⟨d,m,P,b,L,r,rfl,l⟩:=lx
  obtain ⟨e,n,Q,c,M,t,rfl,k⟩:=ly
  refine ⟨d*e,FieldFrobenius.series_domain hd _ _ m n,fun i=>P i*Q i,b*c,max L M,?_,rfl,?_⟩
  · intro i hi;dsimp only;rw [r _ (Nat.le_trans (Nat.le_max_left ..) hi),t _ (Nat.le_trans (Nat.le_max_right ..) hi)];rfl
  · exact combine l k (·*·) (fun j _ _ _ _ => (agrees_ring j).mul)

theorem sum {X Y : Nat→Ambient K hd} {x y : Ambient K hd}
    (lx : Tends X x) (ly : Tends Y y) :
    Tends (fun n=>plus hd (X n) (Y n)) (plus hd x y) := by
  obtain ⟨d,m,P,b,L,r,rfl,l⟩:=lx
  obtain ⟨e,n,Q,c,M,t,rfl,k⟩:=ly
  refine ⟨d*e,FieldFrobenius.series_domain hd _ _ m n,fun i=>P i*e+Q i*d,b*e+c*d,max L M,?_,rfl,?_⟩
  · intro i hi;dsimp only;rw [r _ (Nat.le_trans (Nat.le_max_left ..) hi),t _ (Nat.le_trans (Nat.le_max_right ..) hi)];rfl
  · exact combine l k (fun a b=>a*e+b*d) (fun j _ _ _ _ x y =>
      (agrees_ring j).add ((agrees_ring j).mul x (fun _ _=>rfl)) ((agrees_ring j).mul y (fun _ _=>rfl)))

theorem negative {X : Nat→Ambient K hd} {x : Ambient K hd} (lx : Tends X x) :
    Tends (fun n=>opp hd (X n)) (opp hd x) := by
  obtain ⟨d,m,P,b,L,r,rfl,l⟩:=lx
  refine ⟨d,m,fun n=> -(P n),-b,L,fun n hn=>by dsimp only;rw [r _ hn];rfl,rfl,?_⟩
  intro j;obtain ⟨J,hh⟩:=l j
  exact ⟨J,fun n hn=> (agrees_ring j).neg (hh n hn)⟩

theorem unique {X : Nat→Ambient K hd} {x y : Ambient K hd} (lx : Tends X x) (ly : Tends X y) : x=y := by
  obtain ⟨d,m,P,b,L,r,rfl,l⟩:=lx
  obtain ⟨e,n,Q,c,M,t,rfl,k⟩:=ly
  apply Quotient.sound
  change b*e=c*d
  apply Series.ext;funext j
  obtain ⟨U,hu⟩:=l j;obtain ⟨V,hv⟩:=k j
  let N:=max (max L M) (max U V)
  have lN : L≤N := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have mN : M≤N := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have uN : U≤N := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have vN : V≤N := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have z := Quotient.exact ((r N lN).symm.trans (t N mN))
  change P N*e=Q N*d at z
  have a := (agrees_ring j).mul (hu N uN) (a:=P N) (c:=e) (d:=e) (fun _ _=>rfl)
  have f := (agrees_ring j).mul (hv N vN) (a:=Q N) (c:=d) (d:=d) (fun _ _=>rfl)
  exact (a j (Nat.le_refl _)).symm.trans ((congrArg (fun u : Series K=>u.coeff j) z).trans (f j (Nat.le_refl _)))

section
open CarlitzInterpolationAmbient
variable (one : (1:K)≠0) (domain : DomainLaw K)
local instance : CutoffRing (Coefficient one domain) := ambientRing one domain

theorem power {X : Nat→Coefficient one domain} {x : Coefficient one domain} (lx : Tends X x) (k : Nat) :
    Tends (fun n=>powK (K:=Coefficient one domain) (X n) k) (powK (K:=Coefficient one domain) x k) := by
  induction k with
  | zero => exact const _
  | succ k ih => exact product lx ih

theorem finiteSum (a : Nat→Nat→Coefficient one domain) (b : Nat→Coefficient one domain) (m : Nat)
    (each : ∀i,i<m → Tends (a i) (b i)) :
    Tends (fun n=>degreeSum (R:=Coefficient one domain) (fun i=>a i n) m) (degreeSum (R:=Coefficient one domain) b m) := by
  induction m with
  | zero => exact const _
  | succ m ih => exact sum (ih (fun i hi=>each i (by omega))) (each m (by omega))

theorem singleton (A : Alphabet K) {a : Nat} (ha : 0<a) :
    Tends (fun n=>(incl one domain).cast (cutoff (powerSum A) n [a])) ((incl one domain).cast (zeta A [a])) := by
  apply lifted one
  exact fun j=>⟨j+1,fun n hn i hi=>zeta_coefficient_stable A [] ha (by omega)⟩

end
end MZV.FractionLimit
