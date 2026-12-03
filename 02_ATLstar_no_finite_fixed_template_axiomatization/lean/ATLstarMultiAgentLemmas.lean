import ATLstarNonfiniteSupport.ATLStrategy
import ATLstarNonfiniteSupport.CTLAdmissible

/-! Verified local ingredients for the fixed-multi-agent extension.
The ordinary-region strategy projection, gateway simulation, and the full
non-finite axiomatizability theorem for fixed n > 1 are separate from these
lemmas. -/

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL
open ATLstarNonfinite.CTL
open ATLstarNonfinite.CTLAdmissible

/-- A contingent exit choice is a *single* table chosen before the other
agents' simultaneous actions are resolved. The table includes entries for
incompatible joint actions, where arbitrary allowed colours suffice. -/
abbrev ChoiceTable {J I : Type} (D : J → I → Prop) := (j : J) → {i : I // D j i}

theorem exists_choice_table {J I : Type} (D : J → I → Prop)
    (hne : ∀ j, ∃ i, D j i) (compatible : J → Prop) (P : J → I → Prop) :
    (∀ j, compatible j → ∃ i, D j i ∧ P j i) ↔
    ∃ table : ChoiceTable D, ∀ j, compatible j → P j (table j).val := by
  classical
  constructor
  · intro h
    let witness (j : J) : ∃ i, D j i ∧ (compatible j → P j i) := by
      by_cases hc : compatible j
      · obtain ⟨i,hi,hp⟩ := h j hc
        exact ⟨i,hi,fun _ => hp⟩
      · obtain ⟨i,hi⟩ := hne j
        exact ⟨i,hi,fun h => False.elim (hc h)⟩
    let table : ChoiceTable D := fun j =>
      ⟨Classical.choose (witness j),(Classical.choose_spec (witness j)).1⟩
    exact ⟨table,fun j hj => (Classical.choose_spec (witness j)).2 hj⟩
  · rintro ⟨table,h⟩ j hj
    exact ⟨(table j).val,(table j).property,h j hj⟩

theorem forall_choice_tables {J I : Type} (D : J → I → Prop)
    (hne : ∀ j, ∃ i, D j i) (compatible : J → Prop) (P : J → I → Prop) :
    (∀ j, compatible j → ∀ i, D j i → P j i) ↔
    ∀ table : ChoiceTable D, ∀ j, compatible j → P j (table j).val := by
  classical
  constructor
  · intro h table j hj
    exact h j hj _ (table j).property
  · intro h j hj i hi
    let table : ChoiceTable D := fun k =>
      if he : k=j then ⟨i,he.symm ▸ hi⟩
      else ⟨Classical.choose (hne k),Classical.choose_spec (hne k)⟩
    have he : (table j).val=i := by simp [table]
    rw [← he]
    exact h table j hj

section CoreControl

variable {n m : Nat} (M : CGS.{0} n) (d : Fin n)
    (E : Encoding M.State m M.Successor)

/-- Stronger than the CTL existence of a labelled successor: d alone
can guarantee each prescribed (colour, code) against every joint reply. -/
def Controls : Prop :=
  ∀ s, E.good s → ∀ i j : Core m,
    ∃ a : M.Action s d, ∀ joint : M.Joint s, joint d=a →
      E.colour (M.outcome s joint)=i ∧ E.code (M.outcome s joint)=j

noncomputable def pick (h : Controls M d E) (y : Path (Core m))
    (k : Nat) (s : M.State) : M.Action s d := by
  classical
  exact if hg : E.good s then Classical.choose (h s hg (y (k+1)) (y k))
    else M.defaultJoint s d

theorem pick_spec (h : Controls M d E) (y : Path (Core m))
    (k : Nat) (s : M.State) (hg : E.good s) (j : M.Joint s)
    (hj : j d=pick M d E h y k s) :
    E.colour (M.outcome s j)=y (k+1) ∧ E.code (M.outcome s j)=y k := by
  classical
  apply Classical.choose_spec (h s hg (y (k+1)) (y k)) j
  simpa [pick,hg] using hj

theorem good_forever (w : M.Path) (hg : E.good (w.val 0)) :
    ∀ k, E.good (w.val k) := by
  intro k
  induction k with
  | zero => exact hg
  | succ k ih => exact E.closed _ _ ih (w.property k)

def Follows (h : Controls M d E) (y : Path (Core m)) (w : M.Path) : Prop :=
  ∀ k, ∃ j : M.Joint (w.val k),
    j d=pick M d E h y k (w.val k) ∧ M.outcome _ j=w.val (k+1)

theorem labels_follow (h : Controls M d E) (y : Path (Core m)) (w : M.Path)
    (hg : E.good (w.val 0)) (hw : Follows M d E h y w) :
    ∀ k, E.colour (w.val (k+1))=y (k+1) ∧ E.code (w.val (k+1))=y k := by
  intro k
  obtain ⟨j,hj,he⟩ := hw k
  have ht := pick_spec M d E h y k _ (good_forever M E w hg k) j hj
  simpa [he] using ht

/-- The lookahead code really determines the entire prescribed allowed
colour path, not just each successive state in isolation. -/
theorem decoded_follow (h : Controls M d E) (κ : Core m → List Bool)
    (f : Core m → Core m) (y : Path (Core m)) (hy : bundle y) (w : M.Path)
    (hg : E.good (w.val 0)) (ht : κ (E.colour (w.val 0))=κ (y 0))
    (hw : Follows M d E h y w) :
    ∀ k, E.project κ f w.val k= .inr (y k) := by
  classical
  have hl := labels_follow M d E h y w hg hw
  have hd (k : Nat) : E.draft κ w.val k=y k := by
    have hc : κ (E.colour (w.val k))=κ (y k) := by
      cases k with
      | zero => exact ht
      | succ k => exact congrArg κ (hl k).1
    unfold Encoding.draft
    rw [(hl k).2]
    simp [hc]
  have hmiss : E.missesDraft κ w.val := by
    obtain ⟨j,N,hN⟩ := hy
    exact ⟨j,N,fun k hk => Or.inr (by rw [hd k]; exact hN k hk)⟩
  intro k
  rw [E.project_good κ f w.val k (good_forever M E w hg k)]
  simp [Encoding.outputColour,hmiss,hd k]

/-- If the designated agent belongs to the coalition, its strategy can
force any allowed colour word whose initial type matches the entry state. -/
theorem coalition_can_force (h : Controls M d E) (κ : Core m → List Bool)
    (f : Core m → Core m) (y : Path (Core m)) (hy : bundle y)
    (s : M.State) (hg : E.good s) (ht : κ (E.colour s)=κ (y 0))
    (c : Coalition n) (hd : c.getLsbD d.val=true) :
    ∃ σ : M.Strategy c, ∀ w, M.Outcome s c σ w →
      ∀ k, E.project κ f w.val k= .inr (y k) := by
  classical
  let σ : M.Strategy c := fun past t i _ =>
    if he : i=d then he.symm ▸ pick M d E h y past.length t
    else M.defaultJoint t i
  refine ⟨σ,fun w hw => ?_⟩
  apply decoded_follow M d E h κ f y hy w (hw.1.symm ▸ hg) (by rw [hw.1]; exact ht)
  intro k
  obtain ⟨j,hj,hout⟩ := hw.2 k
  refine ⟨j,?_,hout⟩
  have he := hj d hd
  have hlen : ((List.range k).map w.val).length=k := by simp
  change j d=σ ((List.range k).map w.val) (w.val k) d hd at he
  simpa [σ,hlen] using he

/-- If the designated agent is outside the coalition, every coalition
strategy admits a counterplay with any prescribed allowed colour word. -/
theorem opponent_can_force (h : Controls M d E) (κ : Core m → List Bool)
    (f : Core m → Core m) (y : Path (Core m)) (hy : bundle y)
    (s : M.State) (hg : E.good s) (ht : κ (E.colour s)=κ (y 0))
    (c : Coalition n) (hd : c.getLsbD d.val=false) (σ : M.Strategy c) :
    ∃ w, M.Outcome s c σ w ∧
      ∀ k, E.project κ f w.val k= .inr (y k) := by
  classical
  let policy (past : List M.State) (t : M.State) : M.Joint t := fun i =>
    if he : i=d then he.symm ▸ pick M d E h y past.length t
    else M.completeMove (σ past t) i
  have hagree : ∀ past t, M.Agrees (policy past t) (σ past t) := by
    intro past t i hi
    have hne : i≠d := by
      intro he
      subst i
      change c.getLsbD d.val=true at hi
      rw [hd] at hi
      cases hi
    simpa [policy,hne] using M.completeMove_agrees (σ past t) i hi
  let w := M.play policy s
  have hw : M.Outcome s c σ w := M.play_outcome σ policy hagree s
  refine ⟨w,hw,?_⟩
  apply decoded_follow M d E h κ f y hy w (hw.1.symm ▸ hg) (by rw [hw.1]; exact ht)
  intro k
  let past := (M.history policy s k).1
  let t := (M.history policy s k).2
  have hlen : past.length=k := by
    change (M.history policy s k).1.length=k
    rw [M.history_before]
    simp
  refine ⟨policy past t,?_,rfl⟩
  change policy past t d=pick M d E h y k t
  simp [policy,hlen]

end CoreControl

#print axioms exists_choice_table
#print axioms forall_choice_tables
#print axioms decoded_follow
#print axioms coalition_can_force
#print axioms opponent_can_force


/-! Exact simultaneous-game version of the choice-table lemma.
Every augmented agent may have an unused table component; the outcome
reads ONLY the designated agent's table. Ignored components do not add
any ability. An ordinary outcome is represented by a predicate P that
does not depend on the selected colour. -/
section SimultaneousRound
variable {n : Nat} {I : Type} (A : Fin n → Type)
abbrev Joint := ∀ i, A i
variable (D : Joint A → I → Prop) (c : Coalition n) (d : Fin n)
abbrev Move := ∀ i, c.getLsbD i.val=true → A i
abbrev AugJoint := ∀ i, A i × ChoiceTable D
abbrev AugMove := ∀ i, c.getLsbD i.val=true → A i × ChoiceTable D

def compatible (x : Move A c) (j : Joint A) : Prop :=
  ∀ i hi, j i = x i hi

def augCompatible (x : AugMove A D c) (j : AugJoint A D) : Prop :=
  ∀ i hi, j i=x i hi

def base (j : AugJoint A D) : Joint A := fun i => (j i).1

def baseMove (x : AugMove A D c) : Move A c := fun i hi => (x i hi).1

theorem aug_base_compatible (x : AugMove A D c) (j : AugJoint A D)
    (h : augCompatible A D c x j) :
    compatible A c (baseMove A D c x) (base A D j) := by
  intro i hi
  exact congrArg Prod.fst (h i hi)

noncomputable def defaultTable (hne : ∀ j, ∃ i, D j i) : ChoiceTable D :=
  fun j => ⟨Classical.choose (hne j),Classical.choose_spec (hne j)⟩

noncomputable def fill (x : AugMove A D c) (j : Joint A)
    (table : ChoiceTable D) : AugJoint A D := by
  classical
  exact fun i => (j i,if hi : c.getLsbD i.val=true then (x i hi).2 else table)

theorem fill_base (x : AugMove A D c) (j : Joint A) (table : ChoiceTable D) :
    base A D (fill A D c x j table)=j := rfl

theorem fill_compatible (x : AugMove A D c) (j : Joint A) (table : ChoiceTable D)
    (h : compatible A c (baseMove A D c x) j) :
    augCompatible A D c x (fill A D c x j table) := by
  intro i hi
  apply Prod.ext
  · exact h i hi
  · simp [fill,hi]

def selected (j : AugJoint A D) : I := ((j d).2 (base A D j)).val

theorem selected_allowed (j : AugJoint A D) : D (base A D j) (selected A D d j) :=
  ((j d).2 (base A D j)).property

/-- d belongs to the coalition: choosing a complete contingency table
simultaneously is equivalent to existential choice at every compatible exit. -/
theorem member_round (hne : ∀ j, ∃ i, D j i) (hd : c.getLsbD d.val=true)
    (P : Joint A → I → Prop) :
    (∃ x : Move A c, ∀ j, compatible A c x j → ∃ i, D j i ∧ P j i) ↔
    (∃ x : AugMove A D c, ∀ j, augCompatible A D c x j →
      P (base A D j) (selected A D d j)) := by
  classical
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨table,ht⟩ := (exists_choice_table D hne (compatible A c x) P).1 h
    let x' : AugMove A D c := fun i hi => (x i hi,table)
    refine ⟨x',fun j hj => ?_⟩
    have hc : compatible A c x (base A D j) := aug_base_compatible A D c x' j hj
    have he : (j d).2=table := congrArg Prod.snd (hj d hd)
    simpa only [selected,he] using ht (base A D j) hc
  · rintro ⟨x,h⟩
    refine ⟨baseMove A D c x,fun j hj => ?_⟩
    let j' := fill A D c x j (defaultTable A D hne)
    have he : base A D j'=j := fill_base A D c x j _
    have hp := h j' (fill_compatible A D c x j _ hj)
    have ha := selected_allowed A D d j'
    refine ⟨selected A D d j',?_ ,?_⟩
    · simpa only [he] using ha
    · simpa only [he] using hp

/-- d is outside the coalition: all allowed exits can be selected by
an opponent table while keeping the coalition's simultaneous actions. -/
theorem nonmember_round (hne : ∀ j, ∃ i, D j i) (hd : c.getLsbD d.val=false)
    (P : Joint A → I → Prop) :
    (∃ x : Move A c, ∀ j, compatible A c x j → ∀ i, D j i → P j i) ↔
    (∃ x : AugMove A D c, ∀ j, augCompatible A D c x j →
      P (base A D j) (selected A D d j)) := by
  classical
  constructor
  · rintro ⟨x,h⟩
    let x' : AugMove A D c := fun i hi => (x i hi,defaultTable A D hne)
    refine ⟨x',fun j hj => ?_⟩
    exact h _ (aug_base_compatible A D c x' j hj) _ (selected_allowed A D d j)
  · rintro ⟨x,h⟩
    refine ⟨baseMove A D c x,fun j hj i hi => ?_⟩
    let table : ChoiceTable D := fun k =>
      if he : k=j then ⟨i,he.symm ▸ hi⟩ else defaultTable A D hne k
    have htable : (table j).val=i := by simp [table]
    let j' := fill A D c x j table
    have hb : base A D j'=j := fill_base A D c x j _
    have hd' : ¬ c.getLsbD d.val=true := by rw [hd]; decide
    have ht : (j' d).2=table := by
      change (fill A D c x j table d).2=table
      unfold fill
      simp only [dite_eq_right hd']
    have hsel : selected A D d j'=i := by
      unfold selected
      rw [ht,hb,htable]
    have hp := h j' (fill_compatible A D c x j table hj)
    simpa only [hb,hsel] using hp

end SimultaneousRound

#print axioms member_round
#print axioms nonmember_round

end ATLstarMultiAgent

