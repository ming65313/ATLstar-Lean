import ATLstarOpt.Policies

namespace ATLstar.Opt
open Formula
universe u
variable {n m : Nat} {R : Family n m} (M : CGS.{u} n)

theorem compatible (h : Valid.{u} (comp R)) (s : M.State) :
    (∀ i, M.StateHolds (R i).start s → ¬ M.StateHolds (R i).cont s) ∧
    ∀ i j, M.StateHolds (R i).active s → M.StateHolds (R j).active s →
      (R i).conflict (R j) = true → i=j := by
  have all := (M.holds_andList ..).mp (h M (M.fromState s) 0)
  constructor
  · intro i a b
    exact all _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)) ⟨a,b⟩
  · intro i j a b c
    apply Classical.byContradiction; intro ne
    have exclude (l r) (bad : forbidden R l r=true) :
        ¬ (M.StateHolds (R l).active s ∧ M.StateHolds (R r).active s) :=
      all _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,List.mem_finRange _,
        List.mem_map.mpr ⟨r,by simp [bad],rfl⟩⟩))
    exact (orient (R:=R) ne c).elim (fun p => exclude i j p ⟨a,b⟩)
      (fun p => exclude j i p ⟨b,a⟩)

theorem merge (h : Valid.{u} (comp R)) (P : ∀ i, Policy M (R i))
    (l : List M.State) (s : M.State) :
    ∃ d : M.Joint s, ∀ i, M.StateHolds (R i).active s →
      ((R i).pos = true → M.Agrees d ((P i).move l s)) ∧
      ((R i).pos = false → ∃ x, (P i).reply l s x = d) := by
  classical
  let A i := M.StateHolds (R i).active s
  let owns (a : Fin n) i := A i ∧ (R i).pos = true ∧ (R i).C.getLsbD a.val = true
  let joint : M.Joint s := fun a =>
    if e : ∃ i, owns a i then (P e.choose).move l s a e.choose_spec.2.2
    else M.defaultJoint s a
  have unique := (compatible M h s).2
  have pos (i) (ai : A i) (pi : (R i).pos = true) : M.Agrees joint ((P i).move l s) := by
    intro a ha
    have e : ∃ j, owns a j := ⟨i,ai,pi,ha⟩
    unfold joint
    rw [dite_eq_left e]
    have eq := unique e.choose i e.choose_spec.1 ai (by
      simp only [Request.conflict,e.choose_spec.2.1,pi,↓reduceIte,decide_eq_true_eq]
      exact ⟨a,e.choose_spec.2.2,ha⟩)
    exact (show ∀ j, j=i → ∀ hj, (P j).move l s a hj = (P i).move l s a ha by
      rintro _ rfl _; rfl) _ eq _
  by_cases e : ∃ j, A j ∧ (R j).pos = false
  · obtain ⟨j,aj,pj⟩ := e
    let x : M.Move s (R j).C := fun a _ => joint a
    refine ⟨(P j).reply l s x,fun i ai => ⟨?_,?_⟩⟩
    · intro pi a ha
      have mem : (R j).C.getLsbD a.val = true := by
        apply Classical.byContradiction; intro bad
        have eq := unique i j ai aj (by
          simp only [Request.conflict,pi,pj,↓reduceIte,decide_eq_true_eq,Bool.false_eq_true]
          exact ⟨a,ha,bad⟩)
        subst i
        contradiction
      exact ((P j).agrees l s x a mem).trans (pos i ai pi a ha)
    · intro pi
      have eq := unique i j ai aj (by simp [Request.conflict,pi,pj])
      subst i
      exact ⟨x,rfl⟩
  · exact ⟨joint,fun i ai => ⟨pos i ai,fun pi => (e ⟨i,ai,pi⟩).elim⟩⟩

theorem witness_valid (ok : formed R = true) (h : Valid.{u} (comp R)) :
    Valid.{u} (somePath (always (body R))) := by
  classical
  intro G w t
  let P := fun i => Classical.choice (policy_exists G (R i))
  let act := fun l s => (merge G h P l s).choose
  let root := w.val t
  let v := G.play act root
  refine (G.holds_somePath ..).mpr ⟨v,rfl,(G.holds_always ..).mpr ?_⟩
  intro k _
  apply (G.holds_andList ..).mpr
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange _))
  apply (G.holds_imp ..).mpr
  rintro ⟨trigger,st,ct⟩
  have first := (G.holds_at_state hs v k).mp st
  have later (j : Nat) (hj : j ≠ 0) : G.StateHolds (R i).cont (v.val (k+j)) :=
    (G.holds_at_state hc v _).mp ((G.holds_always ..).mp ct _ (by omega))
  apply (P i).wins v k trigger
  · intro j
    let l := (List.range (k+j)).map v.val
    have active : G.StateHolds (R i).active (v.val (k+j)) := by
      apply (G.holds_disj ..).mpr
      by_cases z : j=0
      · subst j; exact .inl first
      · exact .inr (later j z)
    refine ⟨act l _,?_,(merge G h P l _).choose_spec i active⟩
    have eq : l = (G.history act root (k+j)).1 := (G.history_before act root _).symm
    rw [eq]; rfl
  · intro j
    by_cases z : j=0
    · subst j; exact iff_of_true first rfl
    · exact iff_of_false (fun a => (compatible G h _).1 i a (later j z)) z

theorem sound {a : Formula n} (p : Provable a) : Valid.{u} a := by
  induction p with
  | infer r ps a ok _ ih =>
    cases r with
    | base tag a b d =>
      simp only [expand] at ok
      split at ok <;> try contradiction
      exact ruleSound_without_witness (.base tag a b d 0 0) rfl _ _ ok ih
    | grand f =>
      simp only [expand,Option.some.injEq,Prod.mk.injEq] at ok
      exact ok.2 ▸ grand_valid f
    | mp a b => exact ruleSound_without_witness (.mp a b) rfl _ _ ok ih
    | necA a => exact ruleSound_without_witness (.necA a) rfl _ _ ok ih
    | necG a => exact ruleSound_without_witness (.necG a) rfl _ _ ok ih
    | us t a => exact ruleSound_without_witness (.us t a) rfl _ _ ok ih
    | memory t a => exact ruleSound_without_witness (.memory t a) rfl _ _ ok ih
    | witness m R =>
      simp only [expand] at ok
      split at ok <;> try contradiction
      rename_i wf
      simp at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact witness_valid wf (ih _ (by simp))

end ATLstar.Opt
