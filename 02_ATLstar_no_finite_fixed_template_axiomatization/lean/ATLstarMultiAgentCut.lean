import ATLstarMultiAgentSemantics
import ATLstarMultiAgentSplice

/-! Factor a standard concurrent game at its first entry into the marked
region. The same factorization is used for the interpretation in arbitrary
games and for the standard realization of an auxiliary countermodel. -/
namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

structure Cut {n : Nat} (M : CGS.{0} n) (d : Fin n) (m : Nat) where
  test : M.State → Bool
  closed : ∀ s t, test s=true → M.Successor s t → test t=true
  first : M.State → Game.Exit m
  colour : Path M.State → Path (Core m)
  colour_tail : ∀ w k, colour (tail w k)=tail (colour w) k
  word : ∀ w : M.Path, test (w.val 0)=true →
    bundle (colour w.val) ∧ (first (w.val 0)).val (colour w.val 0)
  control : ∀ s, test s=true → ∀ c (P : Path (Core m) → Prop),
    M.Forces c s (fun w => P (colour w)) ↔ Game.chooseWord d c (first s).val P

namespace Cut

variable {n m : Nat} {M : CGS.{0} n} {d : Fin n} (B : Cut M d m)

abbrev Outer := {s : M.State // B.test s=false}
abbrev State := Sum B.Outer (Core m)

abbrev game (V : Nat → B.State → Prop) : Game n m where
  Outer := B.Outer
  Action o := M.Action o.val
  inhabitedAction o := M.inhabitedAction o.val
  next o j :=
    if he : B.test (M.outcome o.val j)=false then .inl ⟨M.outcome o.val j,he⟩
    else .inr (B.first (M.outcome o.val j))
  value := V

def project (w : Path M.State) : Path B.State :=
  fun k => if h : B.test (w k)=false then .inl ⟨w k,h⟩ else .inr (B.colour w k)

theorem project_tail (w : Path M.State) (k : Nat) :
    B.project (tail w k)=tail (B.project w) k := by
  funext j
  simp [project, B.colour_tail, tail]

theorem marked_after (w : M.Path) (k : Nat) (hk : B.test (w.val k)=true) :
    ∀ j, B.test (w.val (k+j))=true := by
  intro j
  induction j with
  | zero => simpa using hk
  | succ j ih => exact B.closed _ _ ih (w.property (k+j))

theorem project_marked (w : M.Path) (h : B.test (w.val 0)=true) :
    B.project w.val = Sum.inr ∘ B.colour w.val := by
  funext j
  have hh : B.test (w.val j)=true := by simpa using B.marked_after w 0 h j
  simp [project,hh]

def outsideWord (o : B.Outer) (w : Path M.State) : Path B.Outer :=
  fun k => if h : B.test (w k)=false then ⟨w k,h⟩ else o

theorem to_outer (o : B.Outer) (w : Path M.State) {k : Nat} (h : B.test (w k)=false) :
    (B.outsideWord o w k).val=w k := by simp [outsideWord,h]

theorem outside_history (o : B.Outer) (w : Path M.State) (k : Nat)
    (h : ∀ j < k, B.test (w j)=false) :
    (past (B.outsideWord o w) k).map Subtype.val=past w k := by
  rw [past, List.map_map]
  exact past_congr (w := Subtype.val ∘ B.outsideWord o w)
    (v := w) (fun j hj => B.to_outer o w (h j hj))

def extract {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c) :
    (B.game V).Strategy c := fun hist o => σ (hist.map Subtype.val) o.val

noncomputable def extend {c : Coalition n} (V : Nat → B.State → Prop)
    (σ : (B.game V).Strategy c) : M.Strategy c :=
  fun hist s i hi => if h : B.test s=false then
    σ (hist.filterMap (fun t => if ht : B.test t=false then some ⟨t,ht⟩ else none)) ⟨s,h⟩ i hi
  else M.defaultJoint s i

theorem extract_extend {c : Coalition n} (V : Nat → B.State → Prop) (σ : (B.game V).Strategy c) :
    B.extract V (B.extend V σ)=σ := by
  funext hist o i hi
  have he : (hist.map Subtype.val).filterMap
      (fun t => if ht : B.test t=false then some (⟨t,ht⟩ : B.Outer) else none) = hist := by
    induction hist with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons,List.filterMap_cons,a.property,dite_true,ih]
  simp only [extract,extend,o.property,dite_true]
  rw [he]

theorem agrees_outside {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c)
    (o : B.Outer) (w : Path M.State) (k : Nat)
    (h : ∀ j < k, B.test (w j)=false)
    (j : (B.game V).Joint (B.outsideWord o w k)) :
    (B.game V).agrees (B.extract V σ) (B.outsideWord o w) k j ↔
      M.Agrees j (σ (past w k) (B.outsideWord o w k).val) := by
  unfold Game.agrees extract CGS.Agrees
  rw [show (List.range k).map (B.outsideWord o w)=past (B.outsideWord o w) k by rfl,
    B.outside_history o w k h]

theorem stays_extract {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c)
    (o : B.Outer) (w : M.Path) (k : Nat) (h : ∀ j ≤ k+1, B.test (w.val j)=false) :
    (B.game V).stays (B.extract V σ) (B.outsideWord o w.val) k ↔ M.follows σ w k := by
  have h0 := h k (by omega)
  have h1 := h (k+1) (by omega)
  have hw : B.outsideWord o w.val k=⟨w.val k,h0⟩ := by simp [outsideWord,h0]
  have hu : B.outsideWord o w.val (k+1)=⟨w.val (k+1),h1⟩ := by simp [outsideWord,h1]
  unfold Game.stays CGS.follows
  simp only [B.agrees_outside V σ o w.val k (fun j hj => h j (by omega))]
  rw [hw,hu]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  by_cases ha : B.test (M.outcome (w.val k) j)=false
  · change (if he : B.test (M.outcome (w.val k) j)=false then
        Sum.inl (⟨M.outcome (w.val k) j,he⟩ : B.Outer)
      else Sum.inr (B.first (M.outcome (w.val k) j))) = .inl (⟨w.val (k+1),h1⟩ : B.Outer) ↔ _
    simp [ha]
  · change (if he : B.test (M.outcome (w.val k) j)=false then
        Sum.inl (⟨M.outcome (w.val k) j,he⟩ : B.Outer)
      else Sum.inr (B.first (M.outcome (w.val k) j))) = .inl (⟨w.val (k+1),h1⟩ : B.Outer) ↔ _
    simp [ha]
    exact fun he => ha (he ▸ h1)

theorem exits_extract {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c)
    (o : B.Outer) (w : M.Path) (k : Nat) (h : ∀ j ≤ k, B.test (w.val j)=false)
    (hg : B.test (w.val (k+1))=true) (hf : M.follows σ w k) :
    (B.game V).exits (B.extract V σ) (B.outsideWord o w.val) k (B.first (w.val (k+1))) := by
  obtain ⟨j,hj,he⟩ := hf
  have hw : B.outsideWord o w.val k=⟨w.val k,h k (by omega)⟩ := by
    simp [outsideWord,h k (by omega)]
  have hq : ∀ t < k, B.test (w.val t)=false := fun t ht => h t (by omega)
  unfold Game.exits
  simp only [B.agrees_outside V σ o w.val k hq]
  rw [hw]
  refine ⟨j,hj,?_⟩
  change (if hh : B.test (M.outcome (w.val k) j)=false then
      Sum.inl (⟨M.outcome (w.val k) j,hh⟩ : B.Outer)
    else Sum.inr (B.first (M.outcome (w.val k) j))) = _
  simp [he,hg]

theorem project_outside (w : Path B.Outer) :
    B.project (Subtype.val ∘ w)=Sum.inl ∘ w := by
  funext j
  simp [project,(w j).property]

theorem project_with_entry (V : Nat → B.State → Prop) (o : B.Outer) (w : M.Path)
    {l : Nat} (hc : ∀ j < l, B.test (w.val j)=false)
    (hg : B.test (w.val l)=true) :
    B.project w.val = (B.game V).prepend (B.outsideWord o w.val) l
      (B.colour (tail w.val l)) := by
  funext j
  by_cases hj : j < l
  · simp [project,Game.prepend,hj,outsideWord,hc j hj]
  · have h := B.marked_after w l hg (j-l)
    have he : l+(j-l)=j := by omega
    rw [he] at h
    rw [B.colour_tail]
    simp [project,Game.prepend,hj,h,tail,he]

theorem core_forces (c : Coalition n) (s : M.State) (h : B.test s=true)
    (P : Path B.State → Prop) :
    M.Forces c s (fun w => P (B.project w)) ↔
      Game.chooseWord d c (B.first s).val (fun y => P (Sum.inr ∘ y)) := by
  rw [← B.control s h c]
  unfold CGS.Forces
  apply exists_congr
  intro σ
  refine ⟨fun hσ w hw => ?_,fun hσ w hw => ?_⟩
  · change P (Sum.inr ∘ B.colour w.val)
    rw [← B.project_marked w (hw.1.symm ▸ h)]
    exact hσ w hw
  · change P (B.project w.val)
    rw [B.project_marked w (hw.1.symm ▸ h)]
    exact hσ w hw

end Cut

end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Cut
variable {n m : Nat} {M : CGS.{0} n} {d : Fin n} (B : Cut M d m)

theorem stays_raw {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c)
    (w : Path B.Outer) (k : Nat) (h : (B.game V).stays (B.extract V σ) w k) :
    ∃ j : M.Joint (w k).val, M.Agrees j (σ (past (Subtype.val ∘ w) k) (w k).val) ∧
      M.outcome (w k).val j = (w (k+1)).val := by
  obtain ⟨j,hj,he⟩ := h
  refine ⟨j,?_,?_⟩
  · simpa [Game.agrees,extract,past,List.map_map,Function.comp_def,CGS.Agrees] using hj
  · change (if h : _ then _ else _) = _ at he
    split at he
    · exact congrArg Subtype.val (Sum.inl.inj he)
    · cases he

theorem exit_raw {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c)
    (w : Path B.Outer) (k : Nat) {D : Game.Exit m}
    (h : (B.game V).exits (B.extract V σ) w k D) :
    ∃ t : M.State, B.test t=true ∧ B.first t=D ∧
      ∃ j : M.Joint (w k).val, M.Agrees j (σ (past (Subtype.val ∘ w) k) (w k).val) ∧
        M.outcome (w k).val j=t := by
  obtain ⟨j,hj,he⟩ := h
  change (if h : _ then _ else _) = _ at he
  split at he <;> rename_i hq
  · cases he
  · have ht : B.test (M.outcome (w k).val j)=true := by
      cases heq : B.test (M.outcome (w k).val j)
      · exact False.elim (hq heq)
      · rfl
    exact ⟨_,ht,Sum.inr.inj he,j,
      by simpa [Game.agrees,extract,past,List.map_map,Function.comp_def,CGS.Agrees] using hj,rfl⟩

/-- A finite ordinary run followed by an exit has a legal standard
representative, since the standard game is serial. -/
theorem exit_path {c : Coalition n} (V : Nat → B.State → Prop) (σ : M.Strategy c)
    (w : Path B.Outer) (k : Nat) {D : Game.Exit m}
    (hpre : ∀ t < k, (B.game V).stays (B.extract V σ) w t)
    (he : (B.game V).exits (B.extract V σ) w k D) :
    ∃ v : M.Path, (∀ t ≤ k, v.val t=(w t).val) ∧
      B.test (v.val (k+1))=true ∧ B.first (v.val (k+1))=D ∧
      ∀ t ≤ k, M.follows σ v t := by
  obtain ⟨s,hs,hD,j,hj,heq⟩ := B.exit_raw V σ w k he
  let u := M.play (fun _ t => M.defaultJoint t) s
  let q : Path M.State := fun t => if t < k+1 then (w t).val else u.val (t-(k+1))
  have hq (t : Nat) (ht : t ≤ k) : q t=(w t).val := by
    simp [q,show t < k+1 by omega]
  have hroot : u.val 0=s := rfl
  have hentry : q (k+1)=s := by simp [q,hroot]
  have hlegal (t : Nat) : M.Successor (q t) (q (t+1)) := by
    by_cases h : t < k
    · rw [hq _ (by omega),hq _ (by omega)]
      obtain ⟨a,_,ha⟩ := B.stays_raw V σ w t (hpre t h)
      exact ⟨a,ha⟩
    · by_cases ht : t=k
      · subst t
        rw [hq _ (by omega),hentry]
        exact ⟨j,heq⟩
      · have ha : ¬ t < k+1 := by omega
        have hb : ¬ t+1 < k+1 := by omega
        have hh : t+1-(k+1)=(t-(k+1))+1 := by omega
        simpa [q,ha,hb,hh] using u.property (t-(k+1))
  let v : M.Path := ⟨q,hlegal⟩
  refine ⟨v,hq,by simpa only [v,hentry] using hs,by simpa only [v,hentry] using hD,?_⟩
  intro t ht
  have hh : past v.val t=past (Subtype.val ∘ w) t :=
    past_congr (fun i hi => hq i (by omega))
  unfold CGS.follows
  change ∃ a : M.Joint (q t), M.Agrees a (σ (past v.val t) (q t)) ∧ M.outcome _ a=q (t+1)
  rw [hq _ ht,hh]
  by_cases hn : t=k
  · subst t
    exact ⟨j,hj,heq.trans hentry.symm⟩
  · rw [hq _ (by omega)]
    exact B.stays_raw V σ w t (hpre t (by omega))

theorem tail_forces {c : Coalition n} (V : Nat → B.State → Prop) (o : B.Outer)
    (w : M.Path) {l : Nat} (hc : ∀ j < l, B.test (w.val j)=false)
    (hg : B.test (w.val l)=true) (P : Path B.State → Prop) :
    M.Forces c (w.val l) (fun v => P (B.project (joinWord (past w.val l) v))) ↔
      Game.chooseWord d c (B.first (w.val l)).val
        (fun y => P ((B.game V).prepend (B.outsideWord o w.val) l y)) := by
  rw [← B.control _ hg c]
  unfold CGS.Forces
  apply exists_congr
  intro σ
  have hh (v : M.Path) (hv : M.Outcome (w.val l) c σ v) :
      B.project (joinWord (past w.val l) v.val) =
      (B.game V).prepend (B.outsideWord o w.val) l (B.colour v.val) := by
    let q := M.joinPath w l v hv.1.symm
    have hpre (i : Nat) (hi : i < l) : q.val i=w.val i :=
      M.joinPath_prefix w l v _ (Nat.le_of_lt hi)
    have he : q.val l=w.val l := M.joinPath_prefix w l v _ (Nat.le_refl _)
    rw [← M.joinPath_val w l v hv.1.symm]
    rw [B.project_with_entry V o q (fun i hi => by rw [hpre i hi]; exact hc i hi)
      (by rw [he]; exact hg)]
    have ht := congrArg Subtype.val (M.joinPath_suffix w l v hv.1.symm)
    change tail q.val l=v.val at ht
    rw [ht]
    funext i
    by_cases hi : i < l
    · simp [Game.prepend,hi,outsideWord,hpre i hi]
    · simp [Game.prepend,hi]
  refine ⟨fun h v hv => ?_,fun h v hv => ?_⟩
  · change P ((B.game V).prepend (B.outsideWord o w.val) l (B.colour v.val))
    rw [← hh v hv]
    exact h v hv
  · change P (B.project (joinWord (past w.val l) v.val))
    rw [hh v hv]
    exact h v hv

/-- Changing an outer word beyond its fixed prefix cannot affect the payoff. -/
theorem prepend_congr (V : Nat → B.State → Prop) (w v : Path B.Outer)
    (l : Nat) (h : ∀ k < l, w k=v k) (y : Path (Core m)) :
    (B.game V).prepend w l y=(B.game V).prepend v l y := by
  funext i
  by_cases hi : i < l
  · simp [Game.prepend,hi,h i hi]
  · simp [Game.prepend,hi]

theorem outer_forces (V : Nat → B.State → Prop) (c : Coalition n) (o : B.Outer)
    (P : Path B.State → Prop) :
    M.Forces c o.val (fun w => P (B.project w)) ↔ (B.game V).Wins d c P (.inl o) := by
  classical
  rw [M.forces_split B.test]
  constructor
  · rintro ⟨σ,hinf,hfin⟩
    refine ⟨B.extract V σ,?_ ,?_⟩
    · intro w h0 hw
      let v : M.Path := ⟨Subtype.val ∘ w,fun k => by
        obtain ⟨j,_,he⟩ := B.stays_raw V σ w k (hw k)
        exact ⟨j,he⟩⟩
      have hv : ∀ k, M.follows σ v k := fun k => B.stays_raw V σ w k (hw k)
      have ht := hinf v (congrArg Subtype.val h0) (fun k => (w k).property) hv
      change P (B.project (Subtype.val ∘ w)) at ht
      rw [B.project_outside] at ht
      exact ht
    · intro w k D h0 hp he
      obtain ⟨v,hv,hg,hD,hf⟩ := B.exit_path V σ w k hp he
      have hx := hfin v (k+1) ((hv 0 (by omega)).trans (congrArg Subtype.val h0))
        (fun r hr => by rw [hv r (by omega)]; exact (w r).property) hg
        (fun r hr => hf r (by omega))
      have hs := (B.tail_forces V o v (l := k+1)
        (fun r hr => by rw [hv r (by omega)]; exact (w r).property) hg P).1 hx
      rw [hD] at hs
      refine (Game.word_congr d c _ (fun y _ _ => ?_)).1 hs
      rw [B.prepend_congr V _ w (k+1) (fun j hj => by
        apply Subtype.ext
        exact (B.to_outer o v.val (by rw [hv j (by omega)]; exact (w j).property)).trans
          (hv j (by omega))) y]
  · rintro ⟨σ,hinf,hfin⟩
    let σ' := B.extend V σ
    have hσ : B.extract V σ' = σ := B.extract_extend V σ
    refine ⟨σ',?_ ,?_⟩
    · intro w h0 hc hf
      let v := B.outsideWord o w.val
      have hroot : v 0=o := Subtype.ext ((B.to_outer o w.val (hc 0)).trans h0)
      have hw (k : Nat) : (B.game V).stays σ v k := by
        rw [← hσ]
        exact (B.stays_extract V σ' o w k (fun j _ => hc j)).2 (hf k)
      have he : Subtype.val ∘ v=w.val := funext fun k => B.to_outer o w.val (hc k)
      rw [← he,B.project_outside]
      exact hinf v hroot hw
    · intro w l h0 hc hg hf
      have hl : l ≠ 0 := fun he => by
        rw [he,h0,o.property] at hg
        cases hg
      obtain ⟨k,rfl⟩ : ∃ k, l=k+1 := ⟨l-1,by omega⟩
      let v := B.outsideWord o w.val
      have hroot : v 0=o := Subtype.ext ((B.to_outer o w.val (hc 0 (by omega))).trans h0)
      have hw (j : Nat) (hj : j < k) : (B.game V).stays σ v j := by
        rw [← hσ]
        exact (B.stays_extract V σ' o w j (fun r hr => hc r (by omega))).2 (hf j (by omega))
      have he : (B.game V).exits σ v k (B.first (w.val (k+1))) := by
        rw [← hσ]
        exact B.exits_extract V σ' o w k (fun r hr => hc r (by omega)) hg (hf k (by omega))
      exact (B.tail_forces V o w hc hg P).2 (hfin v k _ hroot hw he)

#print axioms outer_forces

end Cut

end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Cut
variable {n m : Nat} {M : CGS.{0} n} {d : Fin n} (B : Cut M d m)

theorem project_paths (V : Nat → B.State → Prop) (w : M.Path) (hm : 0 < m) :
    (B.game V).graph.paths (B.project w.val) := by
  classical
  constructor
  · intro k
    cases h : B.test (w.val k)
    · obtain ⟨j,hj⟩ := w.property k
      cases h' : B.test (w.val (k+1))
      · simp only [project,h,h',dite_true]
        exact ⟨j,by simp [hj,h']⟩
      · simp only [project,h,h',dite_true,Bool.true_eq_false,dite_false]
        have hg : B.test ((M.suffix w (k+1)).val 0)=true := by simpa [ATLstarNonfinite.ATL.CGS.suffix] using h'
        have hw := (B.word (M.suffix w (k+1)) hg).2
        change (B.first (w.val (k+1))).val (B.colour (tail w.val (k+1)) 0) at hw
        rw [B.colour_tail] at hw
        exact ⟨j,B.first (w.val (k+1)),by simp [hj,h'],hw⟩
    · have h' := B.closed _ _ h (w.property k)
      simp [project,h,h',Hybrid.rel]
  · by_cases h : ∃ k, B.test (w.val k)=true
    · obtain ⟨k,hk⟩ := h
      have hg : B.test ((M.suffix w k).val 0)=true := by simpa [ATLstarNonfinite.ATL.CGS.suffix] using hk
      obtain ⟨a,N,ha⟩ := (B.word (M.suffix w k) hg).1
      refine ⟨a,k+N,fun i hi he => ?_⟩
      have h' := B.marked_after w k hk (i-k)
      have hki : k+(i-k)=i := by omega
      rw [hki] at h'
      have heq : B.colour w.val i=a := by
        apply Sum.inr.inj (α := B.Outer)
        simpa [project,h'] using he
      apply ha (i-k) (by omega)
      change B.colour (tail w.val k) (i-k)=a
      rw [B.colour_tail]
      simpa [tail,hki] using heq
    · refine ⟨⟨0,hm⟩,0,fun i _ he => ?_⟩
      have h' : B.test (w.val i)=false := by
        cases ht : B.test (w.val i)
        · rfl
        · exact False.elim (h ⟨i,ht⟩)
      simp [project,h'] at he

#print axioms project_paths
end Cut
end ATLstarMultiAgent

