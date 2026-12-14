import ATLstarOpt.Graph
namespace ATLstar.Opt.Problem.Graph
open Automata
variable {n m : Nat} {T : Problem n m} (H : T.Graph)

theorem criterion : H.Wins ↔ ∀ w, H.test.holds w 0 := by
  classical
  have logical (w) : H.test.holds w 0 ↔ ((H.state H.init).holds w 0 →
      (∀ k, H.legal.holds w k) → T.objective.holds w 0) := by
    simp [test,Linear.Connective.imp,LTL.holds,holds_G]
  constructor
  · intro win w
    apply (logical w).mpr
    intro first laws
    have ex (k) := (H.legal_iff w k).mp (laws k)
    let r := fun k => (ex k).choose
    let y := fun k => (ex k).choose_spec.choose
    have steps (k) : (H.row (r k) (y k)).holds w k := (ex k).choose_spec.choose_spec
    have unique (k) (q) (h : (H.state q).holds w k) : r k=q :=
      (H.state_iff w q k).mp h (r k) |>.mp ((H.state_iff w _ k).mp (steps k).1 _ |>.mpr rfl)
    have run : H.machine.Run r (fun k => H.out (r k)) y :=
      ⟨unique 0 H.init first,fun k => unique (k+1) _ (steps k).2.2⟩
    exact (congr_word _ w _ (fun k => (H.display_iff w _ _ k).mp (steps k).2.1) 0).mpr
      ((T.specification _ _).mpr (win _ _ run))
  · intro all r y run
    let z := fun k => T.label (H.out (r k)) (y k)
    let w : LTL.Word := fun k j => if j<letterWidth T.objective then z k j
      else j=letterWidth T.objective+(r k).val
    have low (k j) (h : j<letterWidth T.objective) : w k j ↔ z k j := by simp [w,h]
    have state (k) : (H.state (r k)).holds w k := by
      apply (H.state_iff ..).mpr
      intro i
      simp [w,show ¬letterWidth T.objective+i.val<letterWidth T.objective by omega]
      exact Fin.ext_iff.symm
    apply (T.specification _ _).mp
    apply (congr_word _ w z low 0).mp
    apply (logical w).mp (all w)
    · rw [← show r 0=H.init from run.1]; exact state 0
    · intro k
      apply (H.legal_iff ..).mpr
      refine ⟨r k,y k,state k,(H.display_iff ..).mpr (low k),?_⟩
      have eq : r (k+1)=H.next (r k) (y k) := run.2 k
      rw [← eq]
      exact state _

theorem certifiable : H.Wins ↔ ∃ k, verify (H.test.embed (n:=1)) k=true := by
  rw [← verify_iff.{0},criterion]
  constructor
  · intro h
    exact provable_valid ((LTL.Canonical.valid_at_zero_complete _ h).toProvable 1)
  · exact fun p w => (LTL.valid_embed_iff ..).mp p w 0

end ATLstar.Opt.Problem.Graph
