import ATLstarMultiAgentCut

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Game
variable {n m : Nat} (H : Game n m) (d : Fin n)

def exitsAt (o : H.Outer) (j : H.Joint o) (i : Core m) : Prop :=
  match H.next o j with
  | .inl _ => True
  | .inr D => D.val i

theorem exitsAt_nonempty (hm : 0 < m) (o : H.Outer) (j : H.Joint o) :
    ∃ i, H.exitsAt o j i := by
  unfold exitsAt
  split
  · exact ⟨⟨0,hm⟩,trivial⟩
  · exact ‹Exit m›.property

def singletonExit (i : Core m) : Exit m := ⟨(· = i),i,rfl⟩

/-- The designated agent submits a table before the simultaneous round.
Ordinary successors use the original joint move. At an exit, its table
determines the first colour of the suffix. -/
noncomputable abbrev resolve (hm : 0 < m) : Game n m where
  Outer := H.Outer
  Action o i := H.Action o i × ChoiceTable (H.exitsAt o)
  inhabitedAction o i := by
    classical
    exact ⟨(Classical.choice (H.inhabitedAction o i),
      defaultTable (H.Action o) (H.exitsAt o) (H.exitsAt_nonempty hm o))⟩
  next o j :=
    match H.next o (base (H.Action o) (H.exitsAt o) j) with
    | .inl t => Sum.inl (β := Exit m) t
    | .inr _ => .inr (singletonExit (selected (H.Action o) (H.exitsAt o) d j))
  value := H.value

end Game
end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Game
variable {n m : Nat} (H : Game n m) (d : Fin n) (hm : 0 < m)

def baseStrategy {c : Coalition n} (σ : (H.resolve d hm).Strategy c) : H.Strategy c :=
  fun past o i hi => (σ past o i hi).1

theorem stays_resolve {c : Coalition n} (σ : (H.resolve d hm).Strategy c)
    (w : Path H.Outer) (k : Nat) :
    (H.resolve d hm).stays σ w k ↔ H.stays (H.baseStrategy d hm σ) w k := by
  let o := w k
  let A := H.Action o
  let D := H.exitsAt o
  let x := σ (past w k) o
  constructor
  · rintro ⟨j,hj,he⟩
    have ha := aug_base_compatible A D c x j hj
    refine ⟨base A D j,ha,?_⟩
    change (match H.next o (base A D j) with
      | .inl t => Sum.inl (β := Exit m) t
      | .inr _ => .inr (singletonExit (selected A D d j))) = .inl (w (k+1)) at he
    cases h : H.next o (base A D j) <;> simp_all
  · rintro ⟨j,hj,he⟩
    let l := fill A D c x j (defaultTable A D (H.exitsAt_nonempty hm o))
    refine ⟨l,fill_compatible A D c x j _ hj,?_⟩
    change (match H.next o (base A D l) with
      | .inl t => Sum.inl (β := Exit m) t
      | .inr _ => .inr (singletonExit (selected A D d l))) = .inl (w (k+1))
    rw [fill_base,he]

theorem resolved_exit {c : Coalition n} (σ : (H.resolve d hm).Strategy c)
    (w : Path H.Outer) (k : Nat) (D' : Exit m)
    (h : (H.resolve d hm).exits σ w k D') :
    ∃ j : H.Joint (w k), ∃ D, H.agrees (H.baseStrategy d hm σ) w k j ∧
      H.next (w k) j=.inr D ∧ ∃ i, D.val i ∧ D'=singletonExit i := by
  obtain ⟨l,hl,he⟩ := h
  let A := H.Action (w k)
  let D := H.exitsAt (w k)
  let j := base A D l
  change (match H.next (w k) j with
    | .inl t => Sum.inl (β := Exit m) t
    | .inr _ => .inr (singletonExit (selected A D d l))) = .inr D' at he
  cases Hnext : H.next (w k) j with
  | inl t => simp [Hnext] at he
  | inr Q =>
    refine ⟨j,Q,aug_base_compatible A D c (σ (past w k) (w k)) l hl,Hnext,selected A D d l,?_⟩
    constructor
    · have ha := selected_allowed A D d l
      change H.exitsAt (w k) j _ at ha
      simpa [exitsAt,Hnext] using ha
    · exact (Sum.inr.inj (by simpa only [Hnext] using he)).symm

theorem word_members {c : Coalition n} (hd : c.getLsbD d.val=true)
    (D : Core m → Prop) (P : Path (Core m) → Prop) :
    chooseWord d c D P ↔ ∃ i, D i ∧ chooseWord d c (· = i) P := by
  simp only [chooseWord,hd,ite_true]
  exact ⟨fun ⟨w,hw,hD,hP⟩ => ⟨w 0,hD,w,hw,rfl,hP⟩,
    fun ⟨i,hi,w,hw,he,hp⟩ => ⟨w,hw,he.symm ▸ hi,hp⟩⟩

theorem word_nonmembers {c : Coalition n} (hd : c.getLsbD d.val=false)
    (D : Core m → Prop) (P : Path (Core m) → Prop) :
    chooseWord d c D P ↔ ∀ i, D i → chooseWord d c (· = i) P := by
  simp only [chooseWord,hd,Bool.false_eq_true,ite_false]
  exact ⟨fun h i hi v hv he => h v hv (he.symm ▸ hi),fun h v hv hd => h _ hd v hv rfl⟩

private def historyWord (hist : List H.Outer) (s : H.Outer) : Path H.Outer :=
  fun k => hist[k]?.getD s

private theorem historyWord_prefix (w : Path H.Outer) (k : Nat) (P : Path H.State → Prop)
    (y : Path (Core m)) :
    P (H.prepend (H.historyWord (past w k) (w k)) (k+1) y) ↔ P (H.prepend w (k+1) y) := by
  have he : H.prepend (H.historyWord (past w k) (w k)) (k+1) y = H.prepend w (k+1) y := by
    funext j
    by_cases hj : j < k+1
    · by_cases h : j < k
      · simp [prepend,hj,historyWord,past,h]
      · have hh : j=k := by omega
        subst j
        simp [prepend,historyWord,past]
    · simp [prepend,hj]
  rw [he]

theorem wins_resolve (c : Coalition n) (P : Path H.State → Prop) (s : H.State) :
    (H.resolve d hm).Wins d c P s ↔ H.Wins d c P s := by
  classical
  cases s with
  | inr i => rfl
  | inl o =>
    constructor
    · rintro ⟨σ,hInf,hFin⟩
      let τ := H.baseStrategy d hm σ
      refine ⟨τ,fun w h0 hw => hInf w h0 (fun k => (H.stays_resolve d hm σ w k).2 (hw k)),?_⟩
      intro w k D h0 hpre he
      obtain ⟨j,hj,hout⟩ := he
      let A := H.Action (w k)
      let D0 := H.exitsAt (w k)
      let x := σ (past w k) (w k)
      have hp : ∀ r < k, (H.resolve d hm).stays σ w r := fun r hr =>
        (H.stays_resolve d hm σ w r).2 (hpre r hr)
      have hw (t : ChoiceTable D0) :
          let j' := fill A D0 c x j t
          let i := selected A D0 d j'
          D.val i ∧ chooseWord d c (· = i) (fun y => P (H.prepend w (k+1) y)) := by
        dsimp
        let j' := fill A D0 c x j t
        let i := selected A D0 d j'
        have hj' := fill_compatible A D0 c x j t hj
        have heq : base A D0 j'=j := rfl
        have ha := selected_allowed A D0 d j'
        change H.exitsAt (w k) (base A D0 j') (selected A D0 d j') at ha
        have hD : D.val i := by simpa [exitsAt,heq,hout,i] using ha
        have he : (H.resolve d hm).exits σ w k (singletonExit i) := by
          refine ⟨j',hj',?_⟩
          change (match H.next (w k) (base A D0 j') with
              | .inl t => Sum.inl (β := Exit m) t
              | .inr _ => .inr (singletonExit i)) = .inr (singletonExit i)
          rw [heq,hout]
        exact ⟨hD,hFin w k _ h0 hp he⟩
      cases hd : c.getLsbD d.val
      · apply (word_nonmembers d hd _ _).2
        intro i hi
        let t : ChoiceTable D0 := fun l => if he : l=j then
          ⟨i,by subst l; simpa [D0,exitsAt,hout] using hi⟩
          else defaultTable A D0 (H.exitsAt_nonempty hm _) l
        let j' := fill A D0 c x j t
        have he : selected A D0 d j'=i := by
          have hbit : ¬ c.getLsbD d.val=true := by rw [hd]; decide
          have htable : (j' d).2=t := by
            change (fill A D0 c x j t d).2=t
            simp only [fill,dite_eq_right hbit]
          have hbase : base A D0 j'=j := rfl
          simp only [selected,htable,hbase,t,dite_true]
        have hv := (hw t).2
        change chooseWord d c (· = selected A D0 d j') _ at hv
        simpa only [he] using hv
      · apply (word_members d hd _ _).2
        let t := defaultTable A D0 (H.exitsAt_nonempty hm _)
        exact ⟨selected A D0 d (fill A D0 c x j t),(hw t).1,(hw t).2⟩
    · rintro ⟨σ,hInf,hFin⟩
      let good (hist : List H.Outer) (s : H.Outer) (j : H.Joint s) (i : Core m) : Prop :=
        (∀ t hi, j t=σ hist s t hi) →
        (∃ D, H.next s j=.inr D) →
        chooseWord d c (· = i)
          (fun y => P (H.prepend (H.historyWord hist s) (hist.length+1) y))
      let table (hist : List H.Outer) (s : H.Outer) : ChoiceTable (H.exitsAt s) :=
        if h : ∃ tbl : ChoiceTable (H.exitsAt s), ∀ j, good hist s j (tbl j).val then
          Classical.choose h
        else defaultTable (H.Action s) (H.exitsAt s) (H.exitsAt_nonempty hm s)
      let τ : (H.resolve d hm).Strategy c := fun hist s i hi => (σ hist s i hi,table hist s)
      have hb : H.baseStrategy d hm τ=σ := rfl
      refine ⟨τ,fun w h0 hw => hInf w h0 (fun k => by
        rw [← hb]; exact (H.stays_resolve d hm τ w k).1 (hw k)),?_⟩
      intro w k D' h0 hpre he
      have hpre' : ∀ r < k, H.stays σ w r := fun r hr => by
        rw [← hb]; exact (H.stays_resolve d hm τ w r).1 (hpre r hr)
      cases hd : c.getLsbD d.val
      · obtain ⟨j,D,hj,hD,i,hi,rfl⟩ := H.resolved_exit d hm τ w k D' he
        exact (word_nonmembers d hd _ _).1 (hFin w k D h0 hpre' ⟨j,hj,hD⟩) i hi
      · have htable : ∃ tbl : ChoiceTable (H.exitsAt (w k)), ∀ j, good (past w k) (w k) j (tbl j).val := by
          have hAll : ∀ j : H.Joint (w k), True →
              ∃ i, H.exitsAt (w k) j i ∧ good (past w k) (w k) j i := by
            intro j _
            by_cases h : H.agrees σ w k j ∧ ∃ D, H.next (w k) j=.inr D
            · obtain ⟨hj,D,he⟩ := h
              obtain ⟨i,hi,hw⟩ :=
                (word_members d hd _ _).1 (hFin w k D h0 hpre' ⟨j,hj,he⟩)
              refine ⟨i,by simpa [exitsAt,he] using hi,fun _ _ => ?_⟩
              apply (word_congr d c _ (fun y _ _ => ?_)).2 hw
              exact (by simpa only [past_length] using H.historyWord_prefix w k P y)
            · obtain ⟨i,hi⟩ := H.exitsAt_nonempty hm (w k) j
              exact ⟨i,hi,fun hj he => False.elim (h ⟨hj,he⟩)⟩
          obtain ⟨t,ht⟩ := (exists_choice_table _ (H.exitsAt_nonempty hm (w k))
            (fun _ => True) _).1 hAll
          exact ⟨t,fun j => ht j trivial⟩
        obtain ⟨j,hj,heq⟩ := he
        let j0 := base (H.Action (w k)) (H.exitsAt (w k)) j
        let D0 := H.next (w k) j0
        change (match D0 with
            | .inl t => Sum.inl (β := Exit m) t
            | .inr _ => .inr (singletonExit (selected _ _ d j))) = .inr D' at heq
        cases hD : D0 with
        | inl t => simp [hD] at heq
        | inr D =>
          have he' : D'=singletonExit (selected _ _ d j) :=
            (Sum.inr.inj (by simpa only [hD] using heq)).symm
          have ha : (j d).2=table (past w k) (w k) := congrArg Prod.snd (hj d hd)
          have hall := Classical.choose_spec htable j0
          have hg : good (past w k) (w k) j0 ((table (past w k) (w k)) j0).val := by
            simpa [table,htable] using hall
          have hbase := aug_base_compatible (H.Action (w k)) (H.exitsAt (w k)) c
            (τ (past w k) (w k)) j hj
          have hs := hg hbase ⟨D,hD⟩
          rw [he']
          change chooseWord d c (· = selected _ _ d j) _
          rw [show selected _ _ d j = ((table (past w k) (w k)) j0).val by simp [selected,ha,j0]]
          apply (word_congr d c _ (fun y _ _ => ?_)).1 hs
          change P (H.prepend (H.historyWord (past w k) (w k)) ((past w k).length+1) y) ↔ P (H.prepend w (k+1) y)
          rw [past_length]
          exact H.historyWord_prefix w k P y

theorem holds_resolve (c : Formula n) (w : Path H.State) (k : Nat) :
    (H.resolve d hm).holds d c w k ↔ H.holds d c w k := by
  induction c generalizing w k with
  | atom | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | nextTime a ih => exact ih w (k+1)
  | untilF a b ia ib => simp only [holds,ia,ib]
  | can c a ih =>
    simp only [holds,wins_resolve]
    exact H.wins_congr d hm c (w k) (fun v _ => ih v 0)

#print axioms wins_resolve
#print axioms holds_resolve

end Game
end ATLstarMultiAgent

