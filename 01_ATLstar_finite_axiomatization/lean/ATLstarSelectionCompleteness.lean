import ATLstarSelectedRealization
import ATLstarUniverseLift

/-! Assemble c6 through c11. The remaining premise is the exclusion of the
responding player's region in the numbered context of a consistent normal form. -/
namespace ATLstar
open Formula StrategicGoal Automata
universe u

def NoNumberedSpoiler (n : Nat) :=
  ∀ (p : Nat) (N : Numbered (BitVec p)) (l : Formula n),
    ¬ (N.context p l).SpoilingReplies N.winningSide

theorem normal_realization_of_no_spoiler {n : Nat} (exclude : NoNumberedSpoiler n) :
    NormalFormRealization.{u} n := by
  intro b l form plain localOK pure consistent
  obtain ⟨f,rfl⟩ := pure.toLTL
  obtain ⟨p,N,reads,coverB,coverL,v,start,yes⟩ := Numbered.prepare b l f plain consistent
  have selection := ((N.context p l).selection_or_spoiler N.winningSide).resolve_right (exclude p N l)
  obtain ⟨M,finite,s,realized⟩ := N.realize_selected b l f reads plain localOK coverB coverL v start yes selection
  exact ⟨M.raised.{u},CGS.Raise.finite M finite,⟨s⟩,
    (CGS.Raise.state_truth M (normalForm_state plain ..) s).mpr realized⟩

theorem mainClaim_of_no_numbered_spoiler (exclude : ∀ n, 0<n → NoNumberedSpoiler n) : MainClaim.{u} :=
  mainClaim_of_normal_form_realization (fun n hn => normal_realization_of_no_spoiler (exclude n hn))

end ATLstar
