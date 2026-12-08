import CarlitzClassification
import CoactionSupport

namespace MZV.Carlitz

open WordCuts

/-- The shortest suffix of a fixed prefix that kills the class of T. -/
def ShortestPrefix (hidden : Word → Prop) (P T : Word) : Prop :=
  hidden (P++T) ∧ ∀ L R, P=L++R → L≠[] → ¬hidden (R++T)

private theorem choose_prefix {hidden : Word → Prop} (U T : Word) (h : hidden (U++T)) :
    ∃ L P, U=L++P ∧ ShortestPrefix hidden P T := by
  classical
  by_cases shorter : ∃ A B : Word, U=A++B ∧ A≠[] ∧ hidden (B++T)
  · obtain ⟨A,B,eqA,ne,hB⟩ := shorter
    have decrease : B.length < U.length := by
      rw [eqA,List.length_append]
      have := List.length_pos_iff.mpr ne
      omega
    obtain ⟨D,P,hD,minimal⟩ := choose_prefix B T hB
    exact ⟨A++D,P,by rw [eqA,hD,List.append_assoc],minimal⟩
  · exact ⟨[],U,rfl,h,fun A B eqA ne hb => shorter ⟨A,B,eqA,ne,hb⟩⟩
termination_by U.length

private theorem choose_suffix {Euler : Word → Prop} (W : Word) (ne : W≠[]) (bad : ¬Euler W) :
    ∃ U a E, W=U++a::E ∧ ¬Euler (a::E) ∧ (E≠[] → Euler E) := by
  classical
  induction W with
  | nil => exact False.elim (ne rfl)
  | cons a E ih =>
    by_cases h : E≠[] ∧ ¬Euler E
    · obtain ⟨U,b,F,eqU,hb,hF⟩ := ih h.1 h.2
      exact ⟨a::U,b,F,congrArg (List.cons a) eqU,hb,hF⟩
    · exact ⟨[],a,E,rfl,bad,fun hn => Classical.byContradiction (fun no => h ⟨hn,no⟩)⟩

/-- A hidden word that fails a property has a shortest hidden extension of
a suffix for which that property first fails when an entry is prepended. -/
theorem shortest_failing_suffix_inside {Euler hidden : Word → Prop} {W : Word}
    (pos : Positive W) (ne : W≠[]) (bad : ¬Euler W) (hid : hidden W) :
    ∃ L P a E, W=L++(P++a::E) ∧ Positive P ∧ Positive (a::E) ∧ ShortestPrefix hidden P (a::E) ∧
      ¬Euler (a::E) ∧ (E≠[] → Euler E) := by
  obtain ⟨U,a,E,cut,fail,tail⟩:=choose_suffix W ne bad
  rw [cut] at pos hid
  obtain ⟨L,P,split,minimal⟩:=choose_prefix U (a::E) hid
  refine ⟨L,P,a,E,by rw [cut,split,List.append_assoc],?_,fun x hx=>pos x (List.mem_append_right _ hx),minimal,fail,tail⟩
  intro x hx
  exact pos _ (List.mem_append_left _ (split ▸ List.mem_append_right L hx))

theorem shortest_failing_suffix {Euler hidden : Word → Prop} {W : Word}
    (pos : Positive W) (ne : W≠[]) (bad : ¬Euler W) (hid : hidden W) :
    ∃ P a E, Positive P ∧ Positive (a::E) ∧ ShortestPrefix hidden P (a::E) ∧
      ¬Euler (a::E) ∧ (E≠[] → Euler E) := by
  obtain ⟨_,P,a,E,_,data⟩:=shortest_failing_suffix_inside pos ne bad hid
  exact ⟨P,a,E,data⟩

private theorem cut_at_prefix (V T : Word) (pv : Positive V) :
    atWeight (V++T) V.sum=some T := by
  induction V with
  | nil => simp [at_zero]
  | cons a V ih =>
    have ha := pv a (List.mem_cons_self ..)
    simp only [List.cons_append,List.sum_cons,atWeight]
    rw [if_neg (by omega), if_pos (by omega), show a+V.sum-a=V.sum by omega]
    exact ih (fun t ht => pv t (List.mem_cons_of_mem _ ht))

private theorem sum_join (V T : Word) : (V++T).sum=V.sum+T.sum := by
  induction V with
  | nil => simp
  | cons a V ih => simp [ih,Nat.add_assoc]

/-- A primitive (coinvariant) positive word has a hidden right factor at
every cut with nonempty suffix. The empty left factor is included. -/
theorem hidden_suffix_of_primitive {X : Type u} [Zero X] [Add X] {hidden : Word → Prop}
    (G : CoactionSupport.Grading X hidden) {W V T : Word} (pw : Positive W)
    (e : W=V++T) (ne : T≠[]) (h : CoactionSupport.deconcat G.tensor [] W=G.tensor W []) :
    hidden T := by
  have pv : Positive V := fun a ha => pw a (by rw [e]; exact List.mem_append_left _ ha)
  have pt : Positive T := fun a ha => pw a (by rw [e]; exact List.mem_append_right _ ha)
  have ts : 0<T.sum := by
    cases T with
    | nil => exact False.elim (ne rfl)
    | cons a T => have hh := pt a (List.mem_cons_self ..); simp; omega
  have hh : V.sum<W.sum := by rw [e,sum_join]; omega
  have zero : G.proj V.sum (CoactionSupport.deconcat G.tensor [] W) = 0 :=
    h ▸ G.other _ _ _ (by omega)
  have det := CoactionSupport.projected_support G [] W pw V.sum
  simp only [List.sum_nil,Nat.zero_add] at det
  apply Classical.byContradiction
  intro no
  exact det.mpr ⟨T,by rw [e]; exact cut_at_prefix V T pv,no⟩ zero

theorem only_terminal {X : Type u} [Zero X] [Add X] {hidden : Word → Prop}
    (G : CoactionSupport.Grading X hidden) (V W : Word)
    (all : ∀ U T, W=U++T → T≠[] → hidden T) :
    CoactionSupport.deconcat G.tensor V W=G.tensor (V++W) [] := by
  induction W generalizing V with
  | nil => simp [CoactionSupport.deconcat]
  | cons a W ih =>
    have h := all [] (a::W) rfl (by simp)
    rw [CoactionSupport.deconcat,(G.tensor_zero _ _).2 h,G.zero_add,ih]
    · simp [List.append_assoc]
    · intro U T eqT ne
      exact all (a::U) T (congrArg (List.cons a) eqT) ne

/-- The local criterion used by ShortestGaugeBounds, proved directly from
the coaction expansion and the characterization of Eulerian values by
coinvariance. The cut with empty left factor uses the assumed hidden whole
word. Proper cuts vanish by coinvariance of its Eulerian tail. The terminal
cut with empty right factor is retained. -/
theorem local_coinvariant_of_coaction {X : Type u} [Zero X] [Add X] {Euler hidden : Word → Prop}
    (G : CoactionSupport.Grading X hidden) (coact : Word → X)
    (expand : ∀ W, Positive W → coact W=CoactionSupport.deconcat G.tensor [] W)
    (criterion : ∀ W, W≠[] → Positive W → (Euler W ↔ coact W=G.tensor W []))
    {a : Nat} {E : Word} (pos : Positive (a::E)) (es : E≠[] → Euler E)
    (whole : hidden (a::E)) : Euler (a::E) := by
  apply (criterion _ (by simp) pos).2
  rw [expand _ pos]
  apply Eq.trans (only_terminal G [] _ ?_) (by simp)
  intro U T h ne
  cases U with
  | nil =>
    simp only [List.nil_append] at h
    exact h ▸ whole
  | cons b R =>
    have et : E=R++T := (List.cons.inj h).2
    have en : E≠[] := by
      intro hz
      rw [hz] at et
      exact ne (List.append_eq_nil_iff.mp et.symm).2
    have ep : Positive E := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have primitive := (criterion _ en ep).1 (es en)
    rw [expand _ ep] at primitive
    exact hidden_suffix_of_primitive G ep et ne primitive

/-- Analytic input for a genuinely shortest obstruction. The local
coinvariant test rules out the empty prefix. For a nonempty prefix, the two
degree estimates are the explicit conclusions of the gauge and its charts. -/
structure ShortestGaugeBounds (p q : Nat) (Euler hidden : Word → Prop) : Prop where
  coinvariant {a : Nat} {E : Word} : Positive (a::E) →
    (E≠[] → Euler E) → hidden (a::E) → Euler (a::E)
  singleton {P : Word} {a : Nat} : Positive P → 0<P.sum → 0<a → ¬Euler [a] →
    ShortestPrefix hidden P [a] →
    ∃ j, q-1 ∣ a ∧ p^j ∣ a ∧ ¬p^(j+1) ∣ a ∧ P.sum+a ≤ q*p^j
  extension {P E : Word} {a i n : Nat} : Positive P → 0<P.sum → 0<a →
    ¬Euler (a::E) → Euler E → Family p q i n E → ShortestPrefix hidden P (a::E) →
    ∃ j, q-1 ∣ a ∧ p^j ∣ a ∧
      P.sum+a+E.sum ≤ q^(n+1)*p^i ∧ (q-1)*(q^n*p^i)+1 ≤ q^(E.length+1)*p^j

/-- Hidden positive words are Eulerian once the explicit family evaluations,
the Eulerian degree bounds, and the localized gauge estimates hold. No hidden
word or shortest obstruction is assumed to have a classified shape. -/
theorem eulerian_of_hidden {p q f : Nat} (hp : 1<p) (hq : 1<q) (hqf : q=p^f)
    {Euler hidden : Word → Prop} (bounds : FamilyDegreeBounds p q Euler)
    (family_euler : ∀ {i n : Nat} {E : Word}, Family p q i n E → Euler E)
    (gauge : ShortestGaugeBounds p q Euler hidden)
    (W : Word) (hne : W≠[]) (pw : Positive W) (hW : hidden W) : Euler W := by
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨U,a,E,hU,hbad,hsuf⟩ := choose_suffix W hne bad
  rw [hU] at pw hW
  obtain ⟨L,P,hL,minimal⟩ := choose_prefix U (a::E) hW
  have pt : Positive (a::E) := fun x hx => pw x (List.mem_append_right _ hx)
  have ha := pt a (List.mem_cons_self ..)
  have pe : Positive E := fun x hx => pt x (List.mem_cons_of_mem _ hx)
  have pp : Positive P := by
    intro x hx
    apply pw x
    apply List.mem_append_left
    rw [hL]
    exact List.mem_append_right _ hx
  have hnP : P≠[] := by
    intro he
    apply hbad
    exact gauge.coinvariant pt hsuf (by simpa [he] using minimal.1)
  have hv : 0<P.sum := by
    cases P with
    | nil => exact False.elim (hnP rfl)
    | cons b bs =>
      have := pp b (List.mem_cons_self ..)
      simp only [List.sum_cons]
      omega
  cases E with
  | nil =>
    obtain ⟨j,he,hj,hex,hb⟩ := gauge.singleton pp hv ha hbad minimal
    have hh := singleton_head_of_bound hp hq hqf ha he hj hex hb
    apply hbad
    apply family_euler (i:=j) (n:=0)
    simpa [geometric,hh] using Family.ordinary (p:=p) (q:=q) (i:=j) (n:=0)
  | cons b xs =>
    have heul := hsuf (by simp)
    obtain ⟨i,n,shape⟩ := family_of_eulerian hp hq hqf bounds (by simp) pe heul
    obtain ⟨j,he,hj,h1,h2⟩ := gauge.extension pp hv ha hbad heul shape minimal
    rcases family_cons_of_bounds (v:=P.sum) hp hq hqf ha shape he hj rfl h1 h2 with ⟨k,next⟩ | ⟨absurd,_⟩
    · exact hbad (family_euler next)
    · omega

end MZV.Carlitz
