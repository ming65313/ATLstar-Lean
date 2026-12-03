import ATLstarMultiAgentTransfer
import ATLstarMultiAgentResolve

namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Realization

variable {n m : Nat} (H : Game n m) (d : Fin n) (hm : 0 < m)

abbrev State := Sum H.Outer (Sum (Core m) (Core m × Core m))

abbrev Action (s : State H) (i : Fin n) : Type :=
  match s with
  | .inl o => (H.resolve d hm).Action o i
  | .inr _ => Core m × Core m

noncomputable def outcome (s : State H) : ((i : Fin n) → Action H d hm s i) → State H :=
  match s with
  | .inl o => fun j =>
    match (H.resolve d hm).next o j with
    | .inl t => .inl t
    | .inr D => .inr (.inl (Classical.choose D.property))
  | .inr _ => fun j => .inr (.inr (j d))

/-- Gateways store the valuation of the prescribed first colour and are
ordinary for the syntactic decoder. Only the pair states carry marker 0. -/
def value (p : Nat) : State H → Prop
  | .inl o => 2*m+1 ≤ p ∧ H.value (p-(2*m+1)) (.inl o)
  | .inr (.inl i) => 2*m+1 ≤ p ∧ H.value (p-(2*m+1)) (.inr i)
  | .inr (.inr (i,j)) => p=0 ∨ p=1+i.val ∨ p=m+1+j.val

noncomputable abbrev model : CGS.{0} n where
  State := State H
  inhabitedState := ⟨.inr (.inl ⟨0,hm⟩)⟩
  Action := Action H d hm
  inhabitedAction s i := by
    cases s with
    | inl o => exact (H.resolve d hm).inhabitedAction o i
    | inr _ => exact ⟨⟨⟨0,hm⟩,⟨0,hm⟩⟩⟩
  outcome := outcome H d hm
  value := value H

end Realization
end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Realization
variable {n m : Nat} (H : Game n m) (d : Fin n) (hm : 0 < m)

abbrev gate (i : Core m) : State H := .inr (.inl i)
abbrev pair (i j : Core m) : State H := .inr (.inr (i,j))

theorem exact_colour (i j : Core m) :
    ExactLabel (value H) 1 i (pair H i j) := by
  intro k
  change (1+k.val=0 ∨ 1+k.val=1+i.val ∨ 1+k.val=m+1+j.val) ↔ k=i
  have hk := k.isLt
  constructor
  · intro he
    apply Fin.ext
    omega
  · rintro rfl
    exact Or.inr (Or.inl rfl)

theorem exact_code (i j : Core m) :
    ExactLabel (value H) (m+1) j (pair H i j) := by
  intro k
  change (m+1+k.val=0 ∨ m+1+k.val=1+i.val ∨ m+1+k.val=m+1+j.val) ↔ k=j
  have hi := i.isLt
  constructor
  · intro he
    apply Fin.ext
    omega
  · rintro rfl
    exact Or.inr (Or.inr rfl)

theorem pair_always (w : (model H d hm).Path) (i j : Core m)
    (h : w.val 0=pair H i j) : ∀ k, ∃ i j, w.val k=pair H i j := by
  intro k
  induction k with
  | zero => exact ⟨i,j,h⟩
  | succ k ih =>
    obtain ⟨i,j,he⟩ := ih
    have hh := w.property k
    generalize heq : w.val k=s at hh
    have he' : s=pair H i j := heq.symm.trans he
    rw [he'] at hh
    obtain ⟨a,ha⟩ := hh
    exact ⟨(a d).1,(a d).2,ha.symm⟩

theorem controls_at_pair (w : (model H d hm).Path) (k : Nat)
    (i j : Core m) (h : w.val k=pair H i j) :
    (model H d hm).Holds (controlsFormula d m) w k := by
  let M := model H d hm
  apply (holds_andList _ w k).2
  intro a ha
  rcases List.mem_flatMap.mp ha with ⟨x,_,hx⟩
  rcases List.mem_map.mp hx with ⟨y,_,rfl⟩
  apply ((M).holds_step (pairLabel_state x y) _ w k).2
  rw [h]
  refine ⟨fun _ _ => (x,y),fun J hJ => ?_⟩
  have hj : J d=(x,y) := hJ d ((single_bit d d).2 rfl)
  let v := (M).fromState ((M).outcome _ J)
  apply (pairLabel_truth M v 0 x y).2
  have ht : v.val 0=pair H x y := congrArg (fun a : Core m × Core m => Sum.inr (Sum.inr a)) hj
  rw [ht]
  exact ⟨exact_colour H x y,exact_code H x y⟩

theorem mark_pair (i j : Core m) :
    (model H d hm).StateHolds (markFormula d m) (pair H i j) := by
  let M := model H d hm
  refine ⟨Or.inl rfl,?_⟩
  apply ((M).holds_allPaths _ _ _).2
  intro v hv
  apply ((M).holds_always _ _ _).2
  intro k _
  obtain ⟨a,b,hk⟩ := pair_always H d hm v i j hv k
  exact controls_at_pair H d hm v k a b hk

variable (K : Interpretation m)

theorem enc_good_pair (i j : Core m) :
    (K.enc (model H d hm) d).good (pair H i j) := by
  let M := model H d hm
  let V := K.values M d
  change Good m (M).Successor V (pair H i j)
  apply (Term.truth_all _ _ _ _ _).2
  intro w hw h0
  apply (Term.truth_always _ _ _ _ _).2
  intro k
  let v : (M).Path := ⟨w,hw⟩
  obtain ⟨a,b,hk⟩ := pair_always H d hm v i j h0 k
  have ha : ExactLabel V 1 a (v.val k) := by
    rw [hk]
    exact (K.label_revalue M d _ (by omega) a).1 (exact_colour H a b)
  have hb : ExactLabel V (m+1) b (v.val k) := by
    rw [hk]
    exact (K.label_revalue M d _ (by omega) b).1 (exact_code H a b)
  change V 0 (v.val k) ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hk]
    change (M).StateHolds (image d m 0) (pair H a b)
    simpa [image] using mark_pair H d hm a b
  · apply (selectTerms_truth _ _ _ _ _).2
    exact ⟨a,trivial,(exactFormula_truth _ _ _ _ _).2 ha⟩
  · apply (selectTerms_truth _ _ _ _ _).2
    exact ⟨b,trivial,(exactFormula_truth _ _ _ _ _).2 hb⟩
  · apply (Term.truth_andList _ _ _ _ _).2
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨x,_,hx⟩
    rcases List.mem_map.mp hx with ⟨y,_,rfl⟩
    have hw' : ∃ u, legal (M).Successor u ∧ u 0=v.val k ∧ u 1=pair H x y := by
      let z := (M).fromState (pair H x y)
      have he : (M).Successor (v.val k) (z.val 0) := by
        rw [hk]
        exact ⟨fun _ => (x,y),rfl⟩
      exact ⟨((M).prepend _ z he).val,((M).prepend _ z he).property,rfl,rfl⟩
    obtain ⟨u,hu,hstart,hnext⟩ := hw'
    refine ⟨u,hu,hstart,?_⟩
    change Term.truth _ _ _ (colourFormula x) (tail u 1) ∧
      Term.truth _ _ _ (codeFormula y) (tail u 1)
    constructor
    · apply (exactFormula_truth _ _ _ _ _).2
      change ExactLabel V 1 x (u 1)
      rw [hnext]
      exact (K.label_revalue M d _ (by omega) x).1 (exact_colour H x y)
    · apply (exactFormula_truth _ _ _ _ _).2
      change ExactLabel V (m+1) y (u 1)
      rw [hnext]
      exact (K.label_revalue M d _ (by omega) y).1 (exact_code H x y)

theorem enc_not_good (s : State H) (hs : ¬ value H 0 s) :
    ¬ (K.enc (model H d hm) d).good s := by
  intro h
  let M := model H d hm
  have h0 := (good_local m (M).Successor (K.values M d) (K.serial M) s h).1
  change (M).StateHolds (image d m 0) s at h0
  have he : (M).StateHolds (markFormula d m) s := by simpa [image] using h0
  exact hs he.1

theorem colour_pair (i j : Core m) :
    (K.enc (model H d hm) d).colour (pair H i j)=i :=
  labelOf_eq _ _ _ _ _ ((K.label_revalue _ d _ (by omega) i).1 (exact_colour H i j))

theorem code_pair (i j : Core m) :
    (K.enc (model H d hm) d).code (pair H i j)=j :=
  labelOf_eq _ _ _ _ _ ((K.label_revalue _ d _ (by omega) j).1 (exact_code H i j))

theorem mark_test (s : State H) :
    (K.cut (model H d hm) d).test s = (match s with
      | .inr (.inr _) => true
      | _ => false) := by
  cases s with
  | inl o =>
    cases ht : (K.cut (model H d hm) d).test (.inl o)
    · rfl
    · exact False.elim (enc_not_good H d hm K _ (by simp [value]) ((K.test_true _ _ _).1 ht))
  | inr z =>
    cases z with
    | inl i =>
      cases ht : (K.cut (model H d hm) d).test (.inr (.inl i))
      · rfl
      · exact False.elim (enc_not_good H d hm K _ (by simp [value]) ((K.test_true _ _ _).1 ht))
    | inr z =>
      exact (K.test_true _ _ _).2 (enc_good_pair H d hm K z.1 z.2)

end Realization
end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible
namespace Realization

variable {n m : Nat} (H : Game n m) (d : Fin n) (hm : 0 < m) (K : Interpretation m)
local notation "M" => model H d hm

def terminal : State H → Bool
  | .inl _ => false
  | .inr _ => true

theorem pair_next (w : (M).Path) (k : Nat) (h : terminal H (w.val k)=true) :
    ∃ i j, w.val (k+1)=pair H i j := by
  have he := w.property k
  generalize e : w.val k=s at he h
  rcases s with o | z
  · cases h
  · obtain ⟨a,ha⟩ := he
    exact ⟨(a d).1,(a d).2,ha.symm⟩

theorem terminal_after (w : (M).Path) (h : terminal H (w.val 0)=true) (k : Nat) :
    terminal H (w.val k)=true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨i,j,he⟩ := pair_next H d hm w k ih
    rw [he]
    rfl

noncomputable def outputWithGate (w : Path (State H)) (k : Nat) : Core m :=
  match w k with
  | .inr (.inl i) => i
  | _ => K.output M d w k

theorem gateOutput_tail (w : Path (State H)) (l : Nat) :
    outputWithGate H d hm K (tail w l)=tail (outputWithGate H d hm K w) l := by
  funext j
  change (match w (l+j) with
    | .inr (.inl i) => i
    | _ => K.output M d (tail w l) j) = outputWithGate H d hm K w (l+j)
  have h := (K.enc M d).output_tail K.codec.kinds K.codec.collapse w l j
  change K.output M d (tail w l) j=K.output M d w (l+j) at h
  rw [h]
  rfl

theorem output_at_pair (w : (M).Path) (i j : Core m) (h : w.val 0=pair H i j) :
    outputWithGate H d hm K w.val=K.output M d w.val := by
  funext k
  obtain ⟨x,y,hk⟩ := pair_always H d hm w i j h k
  have he : outputWithGate H d hm K w.val k=K.output M d w.val k := by
    unfold outputWithGate
    rw [hk]
  exact he

noncomputable def exitWithGate (s : State H) : Game.Exit m :=
  match s with
  | .inr (.inl i) => Game.singletonExit i
  | _ => K.entry M d s

theorem wordWithGate (w : (M).Path) (h : terminal H (w.val 0)=true) :
    bundle (outputWithGate H d hm K w.val) ∧
      (exitWithGate H d hm K (w.val 0)).val (outputWithGate H d hm K w.val 0) := by
  cases h0 : w.val 0 with
  | inl o => simp [h0,terminal] at h
  | inr z =>
    cases z with
    | inr p =>
      rw [output_at_pair H d hm K w p.1 p.2 (by simpa using h0)]
      have hw := K.output_allowed M d w (h0.symm ▸ enc_good_pair H d hm K p.1 p.2)
      refine ⟨hw.1,?_⟩
      simpa only [exitWithGate,h0] using hw.2
    | inl i =>
      obtain ⟨x,y,hy⟩ := pair_next H d hm w 0 h
      let v := (M).suffix w 1
      have hv : v.val 0=pair H x y := hy
      have hgood := hv.symm ▸ enc_good_pair H d hm K x y
      have hb := (K.output_allowed M d v hgood).1
      have he : tail (outputWithGate H d hm K w.val) 1=K.output M d v.val := by
        rw [← gateOutput_tail H d hm K]
        exact output_at_pair H d hm K v x y hv
      refine ⟨(bundle_shift _ 1).1 (he.symm ▸ hb),?_⟩
      simp [exitWithGate,outputWithGate,h0,Game.singletonExit]

noncomputable def drive (y : Path (Core m)) (k : Nat) (s : State H) : (M).Action s d :=
  match s with
  | .inl o => (M).defaultJoint (.inl o) d
  | .inr _ => (y (k+1),y k)

theorem drive_successor (s : State H) (hs : terminal H s=true) (y : Path (Core m))
    (k : Nat) (j : (M).Joint s) (h : j d=drive H d hm y k s) :
    (M).outcome s j=pair H (y (k+1)) (y k) := by
  rcases s with o | z
  · cases hs
  · exact congrArg (fun a : Core m × Core m => Sum.inr (Sum.inr a)) h

theorem output_from_gate (i : Core m) (y : Path (Core m)) (hy : bundle y) (h0 : y 0=i)
    (w : (M).Path) (hw : w.val 0=gate H i)
    (hstep : ∀ k, ∃ j : (M).Joint (w.val k), j d=drive H d hm y k (w.val k) ∧
      (M).outcome (w.val k) j=w.val (k+1)) :
    outputWithGate H d hm K w.val=y := by
  have hpair : ∀ k, w.val (k+1)=pair H (y (k+1)) (y k) := by
    intro k
    obtain ⟨j,hj,he⟩ := hstep k
    have hterm : terminal H (w.val k)=true :=
      terminal_after H d hm w (hw.symm ▸ rfl) k
    exact he.symm.trans (drive_successor H d hm _ hterm y k j hj)
  have hdraft (k : Nat) : (K.enc M d).draft K.codec.kinds w.val (k+1)=y (k+1) := by
    unfold Encoding.draft
    rw [hpair (k+1),hpair k,colour_pair H d hm K,code_pair H d hm K]
    simp
  have hmiss : (K.enc M d).missesDraft K.codec.kinds w.val := by
    obtain ⟨j,N,hN⟩ := hy
    refine ⟨j,N+1,fun k hk => Or.inr ?_⟩
    cases k with
    | zero => omega
    | succ k => rw [hdraft]; exact hN _ (by omega)
  funext k
  cases k with
  | zero => simp [outputWithGate,hw,h0]
  | succ k =>
    unfold outputWithGate
    rw [hpair]
    change (K.enc M d).outputColour K.codec.kinds K.codec.collapse w.val (k+1)=_
    simp only [Encoding.outputColour,ite_eq_left hmiss,hdraft]

theorem force_from_gate (i : Core m) (y : Path (Core m)) (hy : bundle y) (h0 : y 0=i)
    (c : Coalition n) (hc : c.getLsbD d.val=true) :
    (M).Forces c (gate H i) (fun w => outputWithGate H d hm K w=y) := by
  classical
  let σ : (M).Strategy c := fun past s j _ =>
    if he : j=d then he.symm ▸ drive H d hm y past.length s else (M).defaultJoint s j
  refine ⟨σ,fun w hw => ?_⟩
  change outputWithGate H d hm K w.val=y
  apply output_from_gate H d hm K i y hy h0 w hw.1
  intro k
  obtain ⟨j,hj,he⟩ := hw.2 k
  exact ⟨j,by simpa [σ] using hj d hc,he⟩

theorem counter_from_gate (i : Core m) (y : Path (Core m)) (hy : bundle y) (h0 : y 0=i)
    (c : Coalition n) (hc : c.getLsbD d.val=false) (σ : (M).Strategy c) :
    ∃ w, (M).Outcome (gate H i) c σ w ∧ outputWithGate H d hm K w.val=y := by
  classical
  let policy (hist : List (M).State) (s : (M).State) : (M).Joint s := fun j =>
    if he : j=d then he.symm ▸ drive H d hm y hist.length s else (M).completeMove (σ hist s) j
  have hagree : ∀ hist s, (M).Agrees (policy hist s) (σ hist s) := by
    intro hist s j hj
    have hn : j ≠ d := by
      rintro rfl
      rw [hc] at hj
      cases hj
    simpa [policy,hn] using (M).completeMove_agrees (σ hist s) j hj
  let w := (M).play policy (gate H i)
  have hw := (M).play_outcome σ policy hagree (gate H i)
  refine ⟨w,hw,?_⟩
  apply output_from_gate H d hm K i y hy h0 w hw.1
  intro k
  let hist := ((M).history policy (gate H i) k).1
  let s := ((M).history policy (gate H i) k).2
  have hh : hist.length=k := by
    change ((M).history policy (gate H i) k).1.length=k
    rw [(M).history_before]
    simp
  refine ⟨policy hist s,?_,rfl⟩
  change policy hist s d=drive H d hm y k s
  simp [policy,hh]

theorem control_with_gate (s : State H) (hs : terminal H s=true)
    (c : Coalition n) (P : Path (Core m) → Prop) :
    (M).Forces c s (fun w => P (outputWithGate H d hm K w)) ↔
      Game.chooseWord d c (exitWithGate H d hm K s).val P := by
  classical
  cases s with
  | inl o => cases hs
  | inr z =>
    cases z with
    | inr p =>
      refine Iff.trans ?_ (K.force_word M d (pair H p.1 p.2) (enc_good_pair H d hm K p.1 p.2) c P)
      apply Interpretation.forces_congr M
      intro w hw
      change P (outputWithGate H d hm K w.val) ↔ P (K.output M d w.val)
      rw [output_at_pair H d hm K w p.1 p.2 (by simpa using hw)]
    | inl i =>
      change (M).Forces c (gate H i) (fun w => P (outputWithGate H d hm K w)) ↔
        Game.chooseWord d c (· = i) P
      cases hd : c.getLsbD d.val
      · rw [Game.chooseWord, hd]
        simp only [Bool.false_eq_true,ite_false]
        constructor
        · rintro ⟨σ,hσ⟩ y hy h0
          obtain ⟨w,hw,he⟩ := counter_from_gate H d hm K i y hy h0 c hd σ
          exact he ▸ hσ w hw
        · intro h
          refine ⟨fun _ t i _ => (M).defaultJoint t i,fun w hw => ?_⟩
          have hh := wordWithGate H d hm K w (hw.1.symm ▸ rfl)
          exact h _ hh.1 (by simpa only [hw.1,exitWithGate,Game.singletonExit] using hh.2)
      · simp only [Game.chooseWord,hd,ite_true]
        constructor
        · rintro ⟨σ,hσ⟩
          let pol := fun past s => (M).completeMove (σ past s)
          let w := (M).play pol (gate H i)
          have hw := (M).play_outcome σ pol (fun past s => (M).completeMove_agrees (σ past s)) (gate H i)
          have hh := wordWithGate H d hm K w (hw.1.symm ▸ rfl)
          exact ⟨_,hh.1,rfl,hσ w hw⟩
        · rintro ⟨y,hy,h0,hp⟩
          obtain ⟨σ,hσ⟩ := force_from_gate H d hm K i y hy h0 c hd
          refine ⟨σ,fun w hw => ?_⟩
          change P (outputWithGate H d hm K w.val)
          rw [hσ w hw]
          exact hp

noncomputable abbrev gatedCut : Cut M d m where
  test := terminal H
  closed s t hs ht := by
    obtain ⟨j,rfl⟩ := ht
    cases s with
    | inl o => cases hs
    | inr z => rfl
  first := exitWithGate H d hm K
  colour := outputWithGate H d hm K
  colour_tail := gateOutput_tail H d hm K
  word := wordWithGate H d hm K
  control := control_with_gate H d hm K

#print axioms gatedCut

end Realization
end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Game

theorem holds_map {n m : Nat} (H J : Game n m) (d : Fin n)
    (f : H.State → (J).State)
    (hvalue : ∀ p s, H.value p s ↔ (J).value p (f s))
    (hwin : ∀ c P s, H.Wins d c (fun w => P (f ∘ w)) s ↔ (J).Wins d c P (f s))
    (a : Formula n) (w : Path H.State) (k : Nat) :
    H.holds d a w k ↔ (J).holds d a (f ∘ w) k := by
  induction a generalizing w k with
  | atom p => exact hvalue p (w k)
  | bot => rfl
  | neg a ih => exact not_congr (ih w k)
  | conj a b ia ib => exact and_congr (ia w k) (ib w k)
  | nextTime a ih => exact ih w (k+1)
  | untilF a b ia ib => simp only [holds,ia,ib]
  | can c a ih =>
    change H.Wins d c (fun v => H.holds d a v 0) (w k) ↔
      (J).Wins d c (fun v => (J).holds d a v 0) (f (w k))
    rw [show (fun v => H.holds d a v 0) = (fun v => (J).holds d a (f ∘ v) 0)
      from funext fun v => propext (ih v 0)]
    exact hwin c (fun v => (J).holds d a v 0) (w k)

end Game

namespace Realization
variable {n m : Nat} (H : Game n m) (d : Fin n) (hm : 0 < m) (K : Interpretation m)
local notation "M" => model H d hm
local notation "B" => gatedCut H d hm K
local notation "R" => H.resolve d hm

abbrev liftOuter (o : H.Outer) : (B).Outer := ⟨.inl o,rfl⟩

def dropOuter (o : (B).Outer) : H.Outer :=
  match o with
  | ⟨.inl a,_⟩ => a
  | ⟨.inr _,h⟩ => nomatch h

@[simp] theorem drop_lift (o : H.Outer) :
    dropOuter H d hm K (liftOuter H d hm K o)=o := rfl

@[simp] theorem lift_drop (o : (B).Outer) :
    liftOuter H d hm K (dropOuter H d hm K o)=o := by
  rcases o with ⟨(a|x),h⟩
  · rfl
  · cases h

def liftState : H.State → (B).State
  | .inl a => .inl (liftOuter H d hm K a)
  | .inr i => .inr i

def dropState : (B).State → H.State
  | .inl a => .inl (dropOuter H d hm K a)
  | .inr i => .inr i

@[simp] theorem drop_liftState (s : H.State) :
    dropState H d hm K (liftState H d hm K s)=s := by cases s <;> rfl

noncomputable abbrev gatedGame : Game n m := (B).game (fun p s => H.value p (dropState H d hm K s))

private theorem incomingColour (i : Core m) : Classical.choose (Game.singletonExit i).property=i :=
  Classical.choose_spec (Game.singletonExit i).property

theorem next_lift (o : H.Outer) (j : (R).Joint o) :
    (gatedGame H d hm K).next (liftOuter H d hm K o) j =
      (match (R).next o j with
        | .inl a => .inl (liftOuter H d hm K a)
        | .inr D => .inr D) := by
  change (if h : terminal H (outcome H d hm (.inl o) j)=false then
      Sum.inl (⟨outcome H d hm (.inl o) j,h⟩ : (B).Outer)
      else Sum.inr (exitWithGate H d hm K (outcome H d hm (.inl o) j))) = _
  have hOut : outcome H d hm (.inl o) j =
      (match (R).next o j with
      | .inl a => .inl a
      | .inr D => gate H (Classical.choose D.property)) := rfl
  rw [hOut]
  cases he : H.next o (base (H.Action o) (H.exitsAt o) j) <;>
    simp [he,terminal,liftOuter,exitWithGate,incomingColour] <;> rfl

abbrev restrict {c : Coalition n} (σ : (gatedGame H d hm K).Strategy c) :
    (R).Strategy c :=
  fun hist o => σ (hist.map (liftOuter H d hm K)) (liftOuter H d hm K o)

def inflate {c : Coalition n} (σ : (R).Strategy c) : (gatedGame H d hm K).Strategy c :=
  fun hist s =>
    match s with
    | ⟨.inl o,_⟩ => σ (hist.map (dropOuter H d hm K)) o
    | ⟨.inr _,h⟩ => nomatch h

theorem restrict_inflate {c : Coalition n} (σ : (R).Strategy c) :
    restrict H d hm K (inflate H d hm K σ)=σ := by
  funext hist o i hi
  have he : (hist.map (liftOuter H d hm K)).map (dropOuter H d hm K)=hist := by
    induction hist with
    | nil => rfl
    | cons a as ih => exact congrArg (List.cons a) ih
  change σ ((hist.map (liftOuter H d hm K)).map (dropOuter H d hm K)) o i hi = _
  rw [he]

theorem stays_lift {c : Coalition n} (σ : (gatedGame H d hm K).Strategy c)
    (w : Path H.Outer) (k : Nat) :
    (gatedGame H d hm K).stays σ (liftOuter H d hm K ∘ w) k ↔
      (R).stays (restrict H d hm K σ) w k := by
  unfold Game.stays Game.agrees
  change (∃ j : (R).Joint (w k), (∀ i hi, j i =
       σ ((List.range k).map (liftOuter H d hm K ∘ w)) (liftOuter H d hm K (w k)) i hi) ∧
       (gatedGame H d hm K).next (liftOuter H d hm K (w k)) j =
          .inl (liftOuter H d hm K (w (k+1)))) ↔ _
  simp only [← List.map_map,restrict]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  change (gatedGame H d hm K).next (liftOuter H d hm K (w k)) j =
    .inl (liftOuter H d hm K (w (k+1))) ↔ (R).next (w k) j = .inl (w (k+1))
  rw [next_lift H d hm K (w k) j]
  cases h : (R).next (w k) j with
  | inl t =>
    simp only [Sum.inl.injEq]
    exact ⟨fun he => by simpa only [drop_lift] using congrArg (dropOuter H d hm K) he,
      fun he => congrArg (liftOuter H d hm K) he⟩
  | inr D => simp

theorem exits_lift {c : Coalition n} (σ : (gatedGame H d hm K).Strategy c)
    (w : Path H.Outer) (k : Nat) (D : Game.Exit m) :
    (gatedGame H d hm K).exits σ (liftOuter H d hm K ∘ w) k D ↔
      (R).exits (restrict H d hm K σ) w k D := by
  unfold Game.exits Game.agrees
  change (∃ j : (R).Joint (w k), (∀ i hi, j i =
       σ ((List.range k).map (liftOuter H d hm K ∘ w)) (liftOuter H d hm K (w k)) i hi) ∧
       (gatedGame H d hm K).next (liftOuter H d hm K (w k)) j = .inr D) ↔ _
  simp only [← List.map_map,restrict]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  change (gatedGame H d hm K).next (liftOuter H d hm K (w k)) j = .inr D ↔
    (R).next (w k) j = .inr D
  rw [next_lift H d hm K (w k) j]
  cases h : (R).next (w k) j <;> simp

theorem prepend_lift (w : Path H.Outer) (k : Nat) (y : Path (Core m)) :
    (gatedGame H d hm K).prepend (liftOuter H d hm K ∘ w) k y =
      liftState H d hm K ∘ (R).prepend w k y := by
  funext i
  by_cases hi : i < k <;> simp [Game.prepend,hi,liftState]

theorem wins_lift (c : Coalition n) (P : Path (B).State → Prop) (s : H.State) :
    (R).Wins d c (fun w => P (liftState H d hm K ∘ w)) s ↔
      (gatedGame H d hm K).Wins d c P (liftState H d hm K s) := by
  cases s with
  | inr i => rfl
  | inl o =>
    constructor
    · rintro ⟨σ,hinf,hfin⟩
      let τ := inflate H d hm K σ
      have he := restrict_inflate H d hm K σ
      refine ⟨τ,?_ ,?_⟩
      · intro w h0 hw
        let v := dropOuter H d hm K ∘ w
        have hwv : liftOuter H d hm K ∘ v=w := funext fun k => lift_drop H d hm K (w k)
        have hv : ∀ k, (R).stays σ v k := by
          intro k
          rw [← he]
          apply (stays_lift H d hm K τ v k).1
          simpa only [hwv] using hw k
        have hroot : v 0=o := congrArg (dropOuter H d hm K) h0
        have h := hinf v hroot hv
        change P (Sum.inl ∘ (liftOuter H d hm K ∘ v)) at h
        rw [hwv] at h
        exact h
      · intro w k D h0 hw hx
        let v := dropOuter H d hm K ∘ w
        have hwv : liftOuter H d hm K ∘ v=w := funext fun k => lift_drop H d hm K (w k)
        have hroot : v 0=o := congrArg (dropOuter H d hm K) h0
        have hv : ∀ j < k, (R).stays σ v j := by
          intro j hj
          rw [← he]
          apply (stays_lift H d hm K τ v j).1
          simpa only [hwv] using hw j hj
        have hExit : (R).exits σ v k D := by
          rw [← he]
          apply (exits_lift H d hm K τ v k D).1
          simpa only [hwv] using hx
        apply (Game.word_congr d c D.val (fun y _ _ => ?_)).1 (hfin v k D hroot hv hExit)
        change P (liftState H d hm K ∘ (R).prepend v (k+1) y) ↔ P ((gatedGame H d hm K).prepend w (k+1) y)
        rw [← prepend_lift H d hm K,hwv]
    · rintro ⟨σ,hinf,hfin⟩
      refine ⟨restrict H d hm K σ,?_ ,?_⟩
      · intro w h0 hw
        exact hinf (liftOuter H d hm K ∘ w) (congrArg (liftOuter H d hm K) h0)
          (fun k => (stays_lift H d hm K σ w k).2 (hw k))
      · intro w k D h0 hw hx
        have h := hfin (liftOuter H d hm K ∘ w) k D
          (congrArg (liftOuter H d hm K) h0)
          (fun j hj => (stays_lift H d hm K σ w j).2 (hw j hj))
          ((exits_lift H d hm K σ w k D).2 hx)
        apply (Game.word_congr d c D.val (fun y _ _ => ?_)).1 h
        change P ((gatedGame H d hm K).prepend (liftOuter H d hm K ∘ w) (k+1) y) ↔ P (liftState H d hm K ∘ (R).prepend w (k+1) y)
        rw [prepend_lift H d hm K]

theorem holds_lift (a : Formula n) (w : Path H.State) (k : Nat) :
    H.holds d a w k ↔ (gatedGame H d hm K).holds d a (liftState H d hm K ∘ w) k :=
  (H.holds_resolve d hm a w k).symm.trans
    ((R).holds_map (gatedGame H d hm K) d (liftState H d hm K) (fun p s => by
      change H.value p s ↔ H.value p (dropState H d hm K (liftState H d hm K s))
      rw [drop_liftState]) (wins_lift H d hm K) a w k)

#print axioms holds_lift

end Realization
end ATLstarMultiAgent


namespace ATLstarMultiAgent
open ATLstarNonfinite.ATL ATLstarNonfinite.CTL ATLstarNonfinite.CTLAdmissible

namespace Realization
variable {n m : Nat} (H : Game n m) (d : Fin n) (hm : 0 < m) (K : Interpretation m)
local notation "M" => model H d hm
local notation "B" => gatedCut H d hm K
local notation "J" => gatedGame H d hm K
local notation "I" => K.game M d
local notation "B₀" => K.cut M d

def eraseGate : (I).State → (J).State
  | .inr i => .inr i
  | .inl o =>
    match o.val with
    | .inl a => .inl (liftOuter H d hm K a)
    | .inr (.inl i) => .inr i
    | .inr (.inr z) => .inr z.1

theorem erase_project (w : Path (M).State) :
    eraseGate H d hm K ∘ (B₀).project w = (B).project w := by
  funext k
  change eraseGate H d hm K ((B₀).project w k)=(B).project w k
  have ht := mark_test H d hm K (w k)
  cases he : w k with
  | inl o =>
    have h : (B₀).test (w k)=false := by simpa only [he] using ht
    rw [Cut.project, dite_eq_left h]
    simp [eraseGate,he,Cut.project,gatedCut,terminal]
    rfl
  | inr z =>
    cases z with
    | inl i =>
      have h : (B₀).test (w k)=false := by simpa only [he] using ht
      rw [Cut.project,dite_eq_left h]
      simp [eraseGate,he,Cut.project,gatedCut,terminal,outputWithGate]
    | inr p =>
      have h : (B₀).test (w k)=true := by simpa only [he] using ht
      rw [Cut.project,dite_eq_right (show ¬ (B₀).test (w k)=false by rw [h]; decide)]
      simp [eraseGate,he,Cut.project,gatedCut,terminal,outputWithGate]
      rfl

theorem erase_wins (c : Coalition n) (P : Path (J).State → Prop) (s : (I).State) :
    (I).Wins d c (fun w => P (eraseGate H d hm K ∘ w)) s ↔
      (J).Wins d c P (eraseGate H d hm K s) := by
  cases s with
  | inr i => rfl
  | inl o =>
    rw [← (B₀).outer_forces (I).value c o]
    have hproj : (fun w => P (eraseGate H d hm K ∘ (B₀).project w)) =
        (fun w => P ((B).project w)) := funext fun w => congrArg P (erase_project H d hm K w)
    rw [hproj]
    cases he : o.val with
    | inl a =>
      have ha : eraseGate H d hm K (.inl o) = .inl (liftOuter H d hm K a) := by
        simp [eraseGate,he]
      rw [ha]
      exact (B).outer_forces (J).value c (liftOuter H d hm K a) P
    | inr z =>
      cases z with
      | inl i =>
        have hi : eraseGate H d hm K (.inl o) = .inr i := by
          simp [eraseGate,he]
        rw [hi]
        exact (B).core_forces c (gate H i) rfl P
      | inr p =>
        have ht := mark_test H d hm K o.val
        rw [he] at ht
        have hf := o.property
        change (B₀).test o.val=false at hf
        rw [he,ht] at hf
        cases hf

theorem erase_value (hvals : ∀ p i, K.codec.coreVal p i ↔ H.value p (.inr i))
    (p : Nat) (s : (I).State) :
    (I).value p s ↔ (J).value p (eraseGate H d hm K s) := by
  cases s with
  | inr i => exact hvals p i
  | inl o =>
    have hf : (B₀).test o.val=false := o.property
    have he := mark_test H d hm K o.val
    rw [he] at hf
    change (M).value (p+2*m+1) o.val ↔ H.value p (dropState H d hm K (eraseGate H d hm K (.inl o)))
    cases ho : o.val with
    | inl a =>
      simp [eraseGate,ho,dropState,model,value,show p+2*m+1-(2*m+1)=p by omega,
        show 2*m+1 ≤ p+2*m+1 by omega]
    | inr z =>
      cases z with
      | inl i =>
        simp [eraseGate,ho,dropState,model,value,show p+2*m+1-(2*m+1)=p by omega,
          show 2*m+1 ≤ p+2*m+1 by omega]
      | inr a => rw [ho] at hf; cases hf

theorem holds_erase (hvals : ∀ p i, K.codec.coreVal p i ↔ H.value p (.inr i))
    (w : Path (I).State) (a : Formula n) (k : Nat) :
    (I).holds d a w k ↔ (J).holds d a (eraseGate H d hm K ∘ w) k :=
  (I).holds_map J d _ (erase_value H d hm K hvals) (erase_wins H d hm K) a w k

def rawPath (w : Path H.State) (k : Nat) : State H :=
  match w k with
  | .inl o => .inl o
  | .inr i =>
    match k with
    | 0 => gate H i
    | k+1 => match w k with
      | .inl _ => gate H i
      | .inr j => pair H i j

theorem raw_legal (w : Path H.State) (hw : H.graph.paths w) :
    legal (M).Successor (rawPath H w) := by
  classical
  intro k
  have he := hw.1 k
  cases hc : w k with
  | inl o =>
    cases hn : w (k+1) with
    | inl t =>
      rw [hc,hn] at he
      obtain ⟨j,hj⟩ := he
      simp only [rawPath,hc,hn]
      let table := defaultTable (H.Action o) (H.exitsAt o) (H.exitsAt_nonempty hm o)
      let q : (H.resolve d hm).Joint o := fun i => (j i,table)
      refine ⟨q,?_⟩
      change (match (H.resolve d hm).next o q with
        | .inl a => Sum.inl (β := Sum (Core m) (Core m × Core m)) a
        | .inr D => gate H (Classical.choose D.property)) = _
      have hn : (H.resolve d hm).next o q=.inl t := by
        change (match H.next o j with
          | .inl a => Sum.inl (β := Game.Exit m) a
          | .inr _ => Sum.inr (Game.singletonExit (selected _ _ d q))) = _
        simp [hj]
      rw [hn]
    | inr i =>
      rw [hc,hn] at he
      obtain ⟨j,D,hj,hi⟩ := he
      simp only [rawPath,hc,hn]
      let table : ChoiceTable (H.exitsAt o) := fun l => if hh : l=j then
        ⟨i,by subst l; simpa [Game.exitsAt,hj] using hi⟩
        else defaultTable (H.Action o) (H.exitsAt o) (H.exitsAt_nonempty hm o) l
      let q : (H.resolve d hm).Joint o := fun a => (j a,table)
      have hsel : selected (H.Action o) (H.exitsAt o) d q=i := by
        change (table j).val=i
        simp [table]
      refine ⟨q,?_⟩
      change (match (H.resolve d hm).next o q with
        | .inl a => Sum.inl (β := Sum (Core m) (Core m × Core m)) a
        | .inr D => gate H (Classical.choose D.property)) = _
      have hn : (H.resolve d hm).next o q=.inr (Game.singletonExit i) := by
        change (match H.next o j with
          | .inl a => Sum.inl (β := Game.Exit m) a
          | .inr _ => Sum.inr (Game.singletonExit (selected _ _ d q))) = _
        simp [hj,hsel]
      rw [hn]
      change gate H (Classical.choose (Game.singletonExit i).property)=gate H i
      rw [incomingColour]
  | inr i =>
    cases hn : w (k+1) with
    | inl t =>
      rw [hc,hn] at he
      exact False.elim he
    | inr j =>
      have hnext : rawPath H w (k+1)=pair H j i := by simp [rawPath,hc,hn]
      rw [hnext]
      have hc' : terminal H (rawPath H w k)=true := by
        cases k with
        | zero => simp [rawPath,hc,terminal]
        | succ k =>
          cases hprev : w k <;> simp [rawPath,hc,hprev,terminal]
      generalize heq : rawPath H w k=s at hc' ⊢
      cases s with
      | inl a => cases hc'
      | inr z => exact ⟨fun _ => (j,i),rfl⟩

theorem raw_draft (w : Path H.State) (hw : H.graph.paths w) (k : Nat)
    (i j : Core m) (h : rawPath H w k=pair H i j) :
    w k=.inr i ∧ (K.enc M d).draft K.codec.kinds (rawPath H w) k=i := by
  have h1 : w k=.inr i := by
    cases hc : w k with
    | inl t => simp [rawPath,hc] at h
    | inr a =>
      cases k with
      | zero => simp [rawPath,hc] at h
      | succ k =>
        unfold rawPath at h
        rw [hc] at h
        cases ho : w k <;> simp [ho] at h
        rw [h.1]
  have he := hw.1 k
  rw [h1] at he
  cases hn : w (k+1) with
  | inl o => rw [hn] at he; exact False.elim he
  | inr a =>
    have hr : rawPath H w (k+1)=pair H a i := by simp [rawPath,hn,h1]
    refine ⟨h1,?_⟩
    unfold Encoding.draft
    rw [h,hr,colour_pair H d hm K,code_pair H d hm K]
    simp

theorem raw_misses (w : Path H.State) (hw : H.graph.paths w) :
    (K.enc M d).missesDraft K.codec.kinds (rawPath H w) := by
  obtain ⟨i,N,hi⟩ := hw.2
  refine ⟨i,N,fun k hk => ?_⟩
  cases hr : rawPath H w k with
  | inl o => exact Or.inl (enc_not_good H d hm K _ (by simp [value]))
  | inr s =>
    cases s with
    | inl j => exact Or.inl (enc_not_good H d hm K _ (by simp [value]))
    | inr p =>
      have hh := raw_draft H d hm K w hw k p.1 p.2 hr
      refine Or.inr (fun he => hi k hk ?_)
      exact hh.1.trans (congrArg Sum.inr (hh.2.symm.trans he))

theorem raw_projection (w : Path H.State) (hw : H.graph.paths w) :
    (B).project (rawPath H w)=liftState H d hm K ∘ w := by
  have hmiss := raw_misses H d hm K w hw
  funext k
  cases hc : w k with
  | inl o => simp [Cut.project,gatedCut,terminal,rawPath,hc, liftState,liftOuter]
  | inr i =>
    have hraw : rawPath H w k=gate H i ∨ ∃ j, rawPath H w k=pair H i j := by
      cases k with
      | zero => exact Or.inl (by simp [rawPath,hc])
      | succ k =>
        cases hs : w k <;> simp [rawPath,hc,hs]
    rcases hraw with hg | ⟨j,hj⟩
    · simp [Cut.project,gatedCut,terminal,outputWithGate,liftState,hc,hg]
    · have hdraft := (raw_draft H d hm K w hw k i j hj).2
      simp only [Cut.project,gatedCut,hj,terminal,Bool.true_eq_false,dite_false,Function.comp_apply,hc,liftState]
      change Sum.inr (outputWithGate H d hm K (rawPath H w) k)=Sum.inr i
      unfold outputWithGate
      rw [hj]
      change Sum.inr ((K.enc M d).outputColour K.codec.kinds K.codec.collapse (rawPath H w) k)=Sum.inr i
      rw [Encoding.outputColour,ite_eq_left hmiss,hdraft]

end Realization

open Realization

theorem faithful_realization {n : Nat} (d : Fin n) : FaithfulRealization d := by
  intro m K H hvals w hw
  have hm : 0 < m := by have h := K.codec.large; omega
  let M := model H d hm
  let v : (M).Path := ⟨rawPath H w,raw_legal H d hm w hw⟩
  refine ⟨M,v,fun a => ?_⟩
  have he := raw_projection H d hm K w hw
  have hg := erase_project H d hm K v.val
  change eraseGate H d hm K ∘ (K.cut M d).project v.val =
    (gatedCut H d hm K).project (rawPath H w) at hg
  rw [he] at hg
  apply (holds_lift H d hm K a w 0).trans
  exact (by simpa only [hg] using (holds_erase H d hm K hvals ((K.cut M d).project v.val) a 0).symm)

theorem nonfinite_ATLstar_fixed_state {n : Nat} (hn : 0 < n)
    (rs : List (ATLstarNonfinite.ATLRule n))
    (hadm : ∀ r ∈ rs, ATLstarNonfinite.ATLAdmissible r) :
    ∃ a : Formula n, a.isState = true ∧ ATLstarNonfinite.ATL.Valid.{0} a ∧ ¬ ATLstarNonfinite.ATLDerivable rs a :=
  nonfinite_of_realization_state ⟨0,hn⟩ (faithful_realization ⟨0,hn⟩) rs hadm


/-- Every fixed positive finite agent count has a separating formula
for every finite collection of theorem-admissible typed templates plus US. -/
theorem nonfinite_ATLstar_fixed {n : Nat} (hn : 0 < n)
    (rs : List (ATLstarNonfinite.ATLRule n))
    (hadm : ∀ r ∈ rs, ATLstarNonfinite.ATLAdmissible r) :
    ∃ a : Formula n, ATLstarNonfinite.ATL.Valid.{0} a ∧ ¬ ATLstarNonfinite.ATLDerivable rs a :=
  nonfinite_of_realization ⟨0,hn⟩ (faithful_realization ⟨0,hn⟩) rs hadm

theorem no_finite_ATLstar_fixed {n : Nat} (hn : 0 < n)
    (rs : List (ATLstarNonfinite.ATLRule n)) :
    ¬ (∀ a : Formula n, ATLstarNonfinite.ATLDerivable rs a ↔ ATLstarNonfinite.ATL.Valid.{0} a) :=
  no_finite_of_realization ⟨0,hn⟩ (faithful_realization ⟨0,hn⟩) rs

#print axioms faithful_realization
#print axioms nonfinite_ATLstar_fixed
#print axioms no_finite_ATLstar_fixed

end ATLstarMultiAgent

