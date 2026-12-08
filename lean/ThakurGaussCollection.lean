import ThakurGaussWords
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation PacketCoefficients Packets
variable {K : Type u} {R : Type v} [CutoffRing K] [CutoffRing R]

theorem word_perm (c : Nat→K) {l r : List Nat} (p : l.Perm r) : wordValue c l=wordValue c r := by
  induction p with
  | nil => rfl
  | cons i _ ih => change c i*_=c i*_;rw [ih]
  | swap i j l => change c j*(c i*_)=c i*(c j*_);rw [←mul_assoc,mul_comm (c j) (c i),mul_assoc]
  | trans _ _ x y => exact x.trans y

theorem tag_separates {q L H d : Nat} (hq : 1<q) (hl : 1<L) {x y : List Nat}
    (xl : x.length<L) (yl : y.length<L) (xb : ∀i∈x,i≤H) (yb : ∀i∈y,i≤H)
    (e : total (tag q L H d) x=total (tag q L H d) y) : x.Perm y := by
  let f := fun i=>H-i
  have encode (w : List Nat) : total (tag q L H d) w=(q-1)*q^d*raw L (w.map f) := by
    induction w with
    | nil => simp [total,raw]
    | cons i w ih => change tag q L H d i+total _ w=_;rw [ih,List.map_cons];simp [tag,raw,total,Nat.mul_add,f]
  rw [encode,encode] at e
  have z := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega : 0<q-1) (Nat.pow_pos (by omega : 0<q))) e
  have count (w : List Nat) (wl : w.length<L) (i : Nat) : digit L (raw L w) i=w.count i := by
    have fit : fits L 1 w := by
      intro i;have b := List.count_le_length (a:=i) (l:=w)
      simpa [digit] using Nat.lt_of_le_of_lt b wl
    simpa [digit] using raw_digits hl 1 w fit i
  have perm : (x.map f).Perm (y.map f) := List.perm_iff_count.mpr (fun i=>by
    rw [←count _ (by simpa using xl),←count _ (by simpa using yl),z])
  have flip (w : List Nat) (bound : ∀i∈w,i≤H) : (w.map f).map f=w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have h := bound i (by simp)
      simp only [List.map_cons];rw [ih (fun a aa=>bound a (by simp [aa]))]
      dsimp only [f];rw [show H-(H-i)=i by omega]
  simpa only [flip x xb,flip y yb] using perm.map f

open Classical in
noncomputable def representative (key : List Nat→Nat) (xs : List (List Nat)) (i : Nat) : List Nat :=
  if h : ∃w∈xs,key w=i then Classical.choose h else []

theorem rep_hit (key : List Nat→Nat) (xs : List (List Nat)) (i : Nat) (h : ∃w∈xs,key w=i) :
    representative key xs i ∈ xs ∧ key (representative key xs i)=i := by
  classical
  rw [representative,dif_pos h];exact Classical.choose_spec h

def mass (K : Type u) [CutoffRing K] (key : List Nat→Nat) (xs : List (List Nat)) (i : Nat) : K :=
  trace xs (fun w=>if key w=i then 1 else 0)

theorem mass_has {key : List Nat→Nat} {xs : List (List Nat)} {i : Nat} (h : mass K key xs i≠0) :
    ∃w∈xs,key w=i := by
  apply Classical.byContradiction;intro no;apply h
  rw [mass,trace_congr _ _ _ (fun w mem=>if_neg (fun e=>no ⟨w,mem,e⟩)),trace_zero]

private theorem trace_cast_any {α : Type w} (C : ScalarMap K R) (xs : List α) (f : α→K) :
    C.cast (trace xs f)=trace xs (fun i=>C.cast (f i)) := by
  induction xs with
  | nil => exact C.zero
  | cons w xs ih => change C.cast (f w+trace xs f)=_; rw [C.add,ih];rfl

private theorem trace_switch {α : Type w} (xs : List α) (M : Nat) (g : α→Nat→R) :
    trace xs (fun w=>degreeSum (g w) M)=degreeSum (fun i=>trace xs (fun w=>g w i)) M := by
  induction M with
  | zero => exact trace_zero _
  | succ M ih => change trace xs (fun w=>degreeSum (g w) M+g w M)=_;rw [trace_add,ih];rfl

private theorem sum_single (g : R) (i M : Nat) : degreeSum (fun j=>if i=j then g else 0) M=if i<M then g else 0 := by
  induction M with
  | zero => rfl
  | succ M ih => rw [degreeSum,ih];by_cases e : i=M
                 · subst i;simp [zero_add]
                 · by_cases a : i<M <;> simp [e,a,show (i<M+1)= (i<M) by apply propext;omega,add_zero]

/-- Collect all commutatively equal monomials. Multiplicities live in
the original constant field and therefore specialize under every scalar map. -/
theorem collect_words (C : ScalarMap K R) (key : List Nat→Nat) (xs : List (List Nat)) (M : Nat) (c : Nat→R)
    (bound : ∀w∈xs,key w<M)
    (same : ∀w∈xs,∀v∈xs,key w=key v →w.Perm v) :
    trace xs (wordValue c)=degreeSum (fun i=>C.cast (mass K key xs i)*wordValue c (representative key xs i)) M := by
  let g := fun w i=> if key w=i then wordValue c w else 0
  have one (w : List Nat) (hw : w∈xs) : wordValue c w=degreeSum (g w) M := by
    rw [sum_single,if_pos (bound w hw)]
  rw [trace_congr xs _ _ one,trace_switch]
  apply degree_eq;intro i _
  let r := representative key xs i
  have keyeq (w : List Nat) (wm : w∈xs) : g w i=wordValue c r*C.cast (if key w=i then 1 else 0) := by
    dsimp only [g];by_cases e : key w=i
    · rw [if_pos e,if_pos e,C.one,mul_one];have h := rep_hit key xs i ⟨w,wm,e⟩
      exact word_perm c (same w wm r h.1 (e.trans h.2.symm))
    · rw [if_neg e,if_neg e,C.zero,mul_zero]
  rw [trace_congr _ _ _ keyeq,trace_mul,←trace_cast_any,CutoffRing.mul_comm]
  rfl

def room (key : List Nat→Nat) : List (List Nat)→Nat
  | [] => 1
  | w::ws => max (key w+1) (room key ws)

theorem has_room (key : List Nat→Nat) {w : List Nat} {ws : List (List Nat)} (hw : w∈ws) : key w<room key ws := by
  induction ws with
  | nil => contradiction
  | cons v ws ih =>
    rw [room];rcases List.mem_cons.mp hw with e|h
    · subst v;exact Nat.lt_of_lt_of_le (by omega : key w<key w+1) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

end MZV.ThakurGauss
