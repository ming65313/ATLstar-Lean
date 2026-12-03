import ATLstarMultiAgentCut

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

abbrev single {n : Nat} (d : Fin n) : Coalition n := BitVec.twoPow n d.val

theorem single_bit {n : Nat} (d i : Fin n) : (single d).getLsbD i.val=true ↔ i=d := by
  simp [Fin.ext_iff,eq_comm]

theorem ctlFormula_state {n : Nat} (a : Term) (h : a.state=true) :
    (ctlFormula (n := n) a).isState=true := by
  induction a with
  | stateVar | bot | ex => rfl
  | pathVar | next | untilF => simp [Term.state] at h
  | neg a ih => exact ih h
  | conj a b ia ib =>
    simp only [Term.state,Bool.and_eq_true] at h
    simp [ctlFormula,Formula.isState,ia h.1,ib h.2]

section Formulae

variable {n m : Nat} (d : Fin n)

def pairLabel (i j : Core m) : Formula n :=
  .conj (ctlFormula (colourFormula i)) (ctlFormula (codeFormula j))

theorem pairLabel_state (i j : Core m) : (pairLabel (n := n) i j).isState=true := by
  simp [pairLabel,Formula.isState,ctlFormula_state,colourFormula,codeFormula,exactFormula_state]

theorem pairLabel_truth (M : CGS.{0} n) (w : M.Path) (k : Nat) (i j : Core m) :
    M.Holds (pairLabel i j) w k ↔
      ExactLabel M.value 1 i (w.val k) ∧ ExactLabel M.value (m+1) j (w.val k) := by
  simp only [pairLabel,CGS.Holds,ctlFormula_standard,colourFormula,codeFormula,exactFormula_truth,tail,Nat.add_zero]

/-- Check all one-step choices at every state reachable from the marker.
The marker itself uses only ordinary ATL* formulas. -/
def controlsFormula (m : Nat) : Formula n :=
  Formula.andList ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => Formula.step (single d) (pairLabel i j))

def markFormula (m : Nat) : Formula n :=
  .conj (.atom 0) (Formula.ag (controlsFormula d m))

def image (m p : Nat) : Formula n := if p=0 then markFormula d m else .atom p

theorem image_state (m p : Nat) : (image d m p).isState=true := by
  unfold image
  split <;> rfl

theorem holds_andList {M : CGS.{0} n} (as : List (Formula n)) (w : M.Path) (k : Nat) :
    M.Holds (Formula.andList as) w k ↔ ∀ a ∈ as, M.Holds a w k := by
  induction as with
  | nil => simp [Formula.andList, M.holds_top]
  | cons a rest ih =>
    cases rest with
    | nil => simp [Formula.andList]
    | cons b rest => simp [Formula.andList, CGS.Holds, ih]

end Formulae

structure Interpretation (m : Nat) where
  codec : Codec m

namespace Interpretation

variable {n m : Nat} (K : Interpretation m) (M : CGS.{0} n) (d : Fin n)

abbrev values (_K : Interpretation m) : Nat → M.State → Prop := (M.revalue (image d m)).value

theorem values_nonzero {p : Nat} (hp : p ≠ 0) (s : M.State) :
    K.values M d p s ↔ M.value p s := by
  simp only [values,CGS.revalue,image,ite_eq_right hp,CGS.StateHolds,CGS.Holds]
  rfl

theorem serial (_K : Interpretation m) (s : M.State) : ∃ t, M.Successor s t :=
  ⟨_,M.defaultJoint s,rfl⟩

noncomputable abbrev enc : Encoding M.State m M.Successor :=
  K.codec.enc M.Successor (K.values M d) (K.serial M)

theorem holds_decode (a : Term) (w : M.Path) (k : Nat) :
    M.Holds ((ctlFormula a).subst (image d m)) w k ↔
      Term.truth (legal M.Successor) (K.values M d) (fun _ _ => False) a (tail w.val k) :=
  (M.holds_subst (image d m) (image_state d m) _ w k).symm.trans
    (ctlFormula_standard (M.revalue (image d m)) a w k)

theorem holds_good (w : M.Path) (k : Nat) :
    M.Holds ((ctlFormula (goodFormula m)).subst (image d m)) w k ↔ (K.enc M d).good (w.val k) :=
  (K.holds_decode M d _ w k).trans (good_truth m M.Successor _ (tail w.val k))

theorem label_revalue (s : M.State) {base : Nat} (hb : 0 < base) (j : Core m) :
    ExactLabel M.value base j s ↔ ExactLabel (K.values M d) base j s := by
  unfold ExactLabel
  apply forall_congr'
  intro i
  exact iff_congr (K.values_nonzero M d (by omega) s).symm Iff.rfl

theorem control : Controls M d (K.enc M d) := by
  intro s hs i j
  have hl := good_local m M.Successor (K.values M d) (K.serial M) s hs
  have hv : K.values M d 0 s := hl.1
  change M.StateHolds (image d m 0) s at hv
  have hmark : M.StateHolds (markFormula d m) s := by simpa [image] using hv
  have hc : M.Holds (Formula.ag (controlsFormula d m)) (M.fromState s) 0 := hmark.2
  obtain hALL := (M.holds_allPaths _ _ _).1 hc (M.fromState s) rfl
  have hnow := (M.holds_always _ _ _).1 hALL 0 (Nat.le_refl _)
  have hmem : Formula.step (single d) (pairLabel i j) ∈
      (List.finRange m).flatMap (fun i => (List.finRange m).map fun j =>
        Formula.step (single d) (pairLabel i j)) :=
    List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
  have hstep := (holds_andList _ (M.fromState s) 0).1 hnow _ hmem
  obtain ⟨g,hg⟩ := (M.holds_step (pairLabel_state i j) _ _ _).1 hstep
  refine ⟨g d ((single_bit d d).2 rfl),fun a ha => ?_⟩
  have he : M.Agrees a g := by
    intro t ht
    obtain rfl := (single_bit d t).1 ht
    exact ha
  let v := M.fromState (M.outcome s a)
  have ht := (pairLabel_truth M v 0 i j).1 (hg a he)
  exact ⟨labelOf_eq _ _ _ _ _ ((K.label_revalue M d _ (by omega) i).1 ht.1),
    labelOf_eq _ _ _ _ _ ((K.label_revalue M d _ (by omega) j).1 ht.2)⟩

end Interpretation
end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Interpretation
variable {n m : Nat} (K : Interpretation m) (M : CGS.{0} n) (d : Fin n)

noncomputable def entry (s : M.State) : Game.Exit m :=
  ⟨fun i => K.codec.kinds ((K.enc M d).colour s)=K.codec.kinds i,
    ⟨(K.enc M d).colour s,rfl⟩⟩

noncomputable abbrev output (w : Path M.State) : Path (Core m) :=
  (K.enc M d).outputColour K.codec.kinds K.codec.collapse w

theorem output_allowed (w : M.Path) (hw : (K.enc M d).good (w.val 0)) :
    bundle (K.output M d w.val) ∧ (K.entry M d (w.val 0)).val (K.output M d w.val 0) := by
  classical
  constructor
  · by_cases hm : (K.enc M d).missesDraft K.codec.kinds w.val
    · have hcopy := hm
      obtain ⟨j,N,hN⟩ := hcopy
      refine ⟨j,N,fun t ht => ?_⟩
      simp only [output,Encoding.outputColour,ite_eq_left hm]
      exact (hN t ht).elim (fun hn => False.elim (hn (good_forever M (K.enc M d) w hw t))) id
    · obtain ⟨i,hi⟩ := K.codec.omitted
      exact ⟨i,0,fun t _ => by
        simpa only [output,Encoding.outputColour,ite_eq_right hm] using hi ((K.enc M d).draft K.codec.kinds w.val t)⟩
  · exact ((K.enc M d).output_type K.codec.kinds K.codec.collapse K.codec.same w.val 0).symm

theorem force_word (s : M.State) (hs : (K.enc M d).good s) (c : Coalition n)
    (P : Path (Core m) → Prop) :
    M.Forces c s (fun w => P (K.output M d w)) ↔ Game.chooseWord d c (K.entry M d s).val P := by
  classical
  unfold Game.chooseWord
  by_cases hd : c.getLsbD d.val=true
  · rw [ite_eq_left hd]
    constructor
    · rintro ⟨σ,hσ⟩
      let pol := fun past t => M.completeMove (σ past t)
      let w := M.play pol s
      have hw := M.play_outcome σ pol (fun past t => M.completeMove_agrees (σ past t)) s
      have h := K.output_allowed M d w (hw.1.symm ▸ hs)
      exact ⟨K.output M d w.val,h.1,hw.1 ▸ h.2,hσ w hw⟩
    · rintro ⟨y,hy,he,hp⟩
      obtain ⟨σ,hσ⟩ := coalition_can_force M d (K.enc M d) (K.control M d)
        K.codec.kinds K.codec.collapse y hy s hs he c hd
      refine ⟨σ,fun w hw => ?_⟩
      have ho : K.output M d w.val=y := by
        funext k
        have hh := hσ w hw k
        rw [(K.enc M d).project_good _ _ w.val k
          (good_forever M (K.enc M d) w (hw.1.symm ▸ hs) k)] at hh
        exact Sum.inr.inj hh
      change P (K.output M d w.val)
      rw [ho]
      exact hp
  · rw [ite_eq_right hd]
    have hd' : c.getLsbD d.val=false := by cases he : c.getLsbD d.val <;> simp_all
    constructor
    · rintro ⟨σ,hσ⟩ y hy he
      obtain ⟨w,hw,hproj⟩ := opponent_can_force M d (K.enc M d) (K.control M d)
        K.codec.kinds K.codec.collapse y hy s hs he c hd' σ
      have ho : K.output M d w.val=y := by
        funext k
        have hh := hproj k
        rw [(K.enc M d).project_good _ _ w.val k
          (good_forever M (K.enc M d) w (hw.1.symm ▸ hs) k)] at hh
        exact Sum.inr.inj hh
      exact ho ▸ hσ w hw
    · intro h
      refine ⟨fun _ t i _ => M.defaultJoint t i,fun w hw => ?_⟩
      have ha := K.output_allowed M d w (hw.1.symm ▸ hs)
      exact h _ ha.1 (hw.1 ▸ ha.2)

noncomputable def cut : Cut M d m where
  test s := by classical exact decide ((K.enc M d).good s)
  closed s t hs hr := by
    classical
    exact decide_eq_true ((K.enc M d).closed s t (of_decide_eq_true hs) hr)
  first := K.entry M d
  colour := K.output M d
  colour_tail w k := by
    funext j
    exact (K.enc M d).output_tail _ _ w k j
  word w h := by
    classical
    exact K.output_allowed M d w (of_decide_eq_true h)
  control s h := by
    classical
    exact K.force_word M d s (of_decide_eq_true h)

theorem test_true (s : M.State) : (K.cut M d).test s=true ↔ (K.enc M d).good s := by
  classical
  change decide ((K.enc M d).good s)=true ↔ _
  simp

noncomputable abbrev game : Game n m := (K.cut M d).game (fun p s =>
  match s with
  | .inl o => M.value (p+2*m+1) o.val
  | .inr i => K.codec.coreVal p i)

noncomputable abbrev decode (a : Term) : Formula n := (ctlFormula a).subst (image d m)

theorem output_truth (j : Core m) (w : M.Path) (k : Nat) :
    M.Holds (decode (m := m) d (K.codec.outputFormula j)) w k ↔
      (K.cut M d).project w.val k = .inr j := by
  classical
  rw [K.holds_decode M d]
  have hh := K.codec.outputFormula_truth M.Successor (K.values M d) (K.serial M)
    (tail w.val k) (M.suffix w k).property j
  rw [hh]
  by_cases hg : (K.enc M d).good (w.val k)
  · have hs : (K.enc M d).good (tail w.val k 0) := by simpa [tail] using hg
    change (K.enc M d).project _ _ (tail w.val k) 0 = _ ↔ _
    rw [(K.enc M d).project_good _ _ _ _ hs]
    have ht := (K.test_true M d (w.val k)).2 hg
    simp only [Cut.project,ht,Bool.true_eq_false,dite_false]
    simp only [cut,output,Encoding.output_tail,Nat.add_zero]
    simp only [Sum.inr.injEq]
    exact ⟨Sum.inr.inj,congrArg Sum.inr⟩
  · have hs : ¬ (K.enc M d).good (tail w.val k 0) := by simpa [tail] using hg
    change (K.enc M d).project _ _ (tail w.val k) 0 = _ ↔ _
    rw [(K.enc M d).project_bad _ _ _ _ hs]
    have ht : (K.cut M d).test (w.val k)=false := by
      cases h : (K.cut M d).test (w.val k)
      · rfl
      · exact False.elim (hg ((K.test_true M d _).1 h))
    simp [Cut.project,ht]

end Interpretation
end ATLstarMultiAgent

