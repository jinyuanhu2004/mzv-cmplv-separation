import PacketLucas
import ThakurTerminal
import CarlitzCanonicalReversal
namespace MZV.TerminalLucas
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace PacketCoefficients Terminal
open CarlitzCanonical
variable {K : Type u} [CutoffRing K]

private abbrev U : Series K:=1+X 1
private theorem bin_step (n : Nat) (F : Series K) (i : Nat) :
    ((1+X n)*F).coeff i=F.coeff i+(if n≤i then F.coeff (i-n) else 0) := by
  rw [add_mul,one_mul]
  change _+(X n*F).coeff i=_;rw [monomial_mul_coeff]
  split <;> first | rw [one_mul] | rfl

private theorem spread_step {p : Nat} (hp : 0<p) (F : Series K) :
    spread p (U*F)=(1+X p)*spread p F := by
  apply Series.ext;funext i
  rw [bin_step];change (if i%p=0 then (U*F).coeff (i/p) else 0)=_
  by_cases e : p≤i
  · obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le e
    simp only [Nat.add_sub_cancel_left]
    change (if (p+n)%p=0 then (U*F).coeff ((p+n)/p) else 0)=
      (if (p+n)%p=0 then F.coeff ((p+n)/p) else 0)+(if p≤p+n then (if n%p=0 then F.coeff (n/p) else 0) else 0)
    rw [Nat.add_comm p n,Nat.add_mod_right,Nat.add_div_right n hp,if_pos (show p≤n+p by omega)]
    by_cases nz : n%p=0
    · simp only [if_pos nz];change (U*F).coeff (n/p+1)=F.coeff (n/p+1)+F.coeff (n/p)
      rw [show U=1+X (K:=K) 1 from rfl,bin_step,if_pos (Nat.succ_le_succ (Nat.zero_le (n/p))),Nat.add_sub_cancel]
    · simp only [if_neg nz,add_zero]
  · have sm : i<p:=by omega
    rw [if_neg e,add_zero,Nat.mod_eq_of_lt sm,Nat.div_eq_of_lt sm]
    change (if i=0 then (U*F).coeff 0 else 0)=(if i%p=0 then F.coeff (i/p) else 0)
    rw [Nat.mod_eq_of_lt sm,Nat.div_eq_of_lt sm,show U=1+X (K:=K) 1 from rfl,bin_step,if_neg (show ¬1≤0 by decide),add_zero]

private theorem spread_one' (p : Nat) : spread p (1:Series K)=1 := by
  apply Series.ext;funext n
  change (if n%p=0 then (if n/p=0 then (1:K) else 0) else 0)=if n=0 then 1 else 0
  by_cases z : n=0
  · subst n;simp
  · rw [if_neg z];split
    · rename_i h
      have eq:=Nat.mod_add_div n p;rw [h,Nat.zero_add] at eq
      exact if_neg (fun zz=>z (by rw [←eq,zz,Nat.mul_zero]))
    · rfl

theorem bin_multiple {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (dom : Joint.DomainLaw K) (r : Nat) :
    seriesPow U (p*r)=spread p (seriesPow (U:Series K) r) := by
  induction r with
  | zero => exact (spread_one' p).symm
  | succ r ih =>
    rw [Nat.mul_succ,Nat.add_comm,Analytic.pow_sum,prime_power_linear hp ch dom,ih];exact (spread_step (by omega : 0<p) _).symm

theorem bin_prime_power_coeff {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (dom : Joint.DomainLaw K)
    (f r j : Nat) : positiveBinom (K:=K) (p^f*r) j=
      if j%(p^f)=0 then positiveBinom r (j/(p^f)) else 0 := by
  let q:=p^f
  have pos : 0<q:=Nat.pow_pos (by omega)
  have step : seriesPow (U:Series K) q=1+X q := by
    change seriesPow (1+X (K:=K) 1) (p^f)=_
    rw [FieldFrobenius.series_pow_add_prime_power hp ch dom,series_pow,series_pow,pow_one_base,Xpow,Nat.one_mul]
  have pw (m : Nat) : seriesPow (U:Series K) (q*m)=spread q (seriesPow U m) := by
    induction m with
    | zero => exact (spread_one' q).symm
    | succ m ih => rw [Nat.mul_succ,Nat.add_comm,Analytic.pow_sum,step,ih];exact (spread_step pos _).symm
  exact congrArg (fun u : Series K=>u.coeff j) (pw r)

theorem digit_factor {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (dom : Joint.DomainLaw K)
    (m n : Nat) : positiveBinom (K:=K) m n=positiveBinom (m%p) (n%p)*positiveBinom (m/p) (n/p) := by
  let a:=m%p
  let h:=m/p
  have up : a<p:=Nat.mod_lt _ (by omega)
  have e : m=a+p*h := (Nat.mod_add_div ..).symm
  let j : Fin (n+1):=⟨n%p,Nat.lt_succ_of_le (Nat.mod_le ..)⟩
  have split : seriesPow (U:Series K) m=seriesPow U a*spread p (seriesPow U h) := by
    rw [e,Analytic.pow_sum,bin_multiple hp ch dom]
  change (seriesPow (U:Series K) m).coeff n=_
  rw [split]
  let b:=fun i : Fin (n+1)=>positiveBinom (K:=K) a i.val*(spread p (seriesPow (U:Series K) h)).coeff (n-i.val)
  change sumBelow (n+1) b=_
  rw [finite_lone _ b j (by
    intro i ij
    by_cases le : i.val≤a
    · have ne : (n-i.val)%p≠0 := by
        intro z;have rec:=Nat.mod_add_div (n-i.val) p;rw [z,Nat.zero_add] at rec
        have ie : n=i.val+p*((n-i.val)/p) := by have := i.isLt;omega
        have m0 : n%p=i.val := by
          calc
            n%p=(i.val+p*((n-i.val)/p))%p := congrArg (·%p) ie
            _ = i.val := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
        exact ij (Fin.ext m0.symm)
      change _*(if (n-i.val)%p=0 then _ else (0:K))=0
      rw [if_neg ne,mul_zero]
    · change positiveBinom (K:=K) a i.val*_=0
      rw [(pos_top a).2 _ (by omega),zero_mul])]
  have nf : n-n%p=p*(n/p) := by have := Nat.mod_add_div n p;omega
  change positiveBinom (K:=K) a (n%p)*(if (n-n%p)%p=0 then positiveBinom h ((n-n%p)/p) else 0)=_
  rw [nf,Nat.mul_mod_right,if_pos rfl,Nat.mul_div_cancel_left _ (by omega)]

theorem lucas {p : Nat} (hp : 1<p) (ch : HasCharacteristic p K) (one : (1:K)≠0) (dom : Joint.DomainLaw K)
    (n j : Nat) : positiveBinom (K:=K) n j≠0 ↔ Subdigits p j n := by
  induction j using Nat.strongRecOn generalizing n with
  | ind j ih =>
    by_cases z : j=0
    · subst j;rw [pos_zero];exact ⟨fun _ i=>by simp,fun _=>one⟩
    rw [digit_factor hp ch dom,splitDigits]
    have rec:=ih (j/p) (Nat.div_lt_self (by omega) hp) (n/p)
    have l : positiveBinom (K:=K) (n%p) (j%p)≠0 ↔ j%p≤n%p := by
      constructor
      · intro nz;exact Nat.le_of_not_lt (fun h=>nz ((pos_top _).2 _ h))
      · exact pos_small ch one dom (Nat.mod_lt _ (by omega))
    constructor
    · intro nz;exact ⟨l.mp (fun z=>nz (by rw [z,zero_mul])),rec.mp (fun z=>nz (by rw [z,mul_zero]))⟩
    · intro h;exact dom _ _ (l.mpr h.1) (rec.mpr h.2)

end MZV.TerminalLucas
