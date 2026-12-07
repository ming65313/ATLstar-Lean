import ATLstarPast.CanonicalTypes
import ATLstarPast.CanonicalWalk

/-! Every consistent type can be reached from a type with no predecessor.
The backward induction uses the finite disjunction of all ancestors. -/
namespace ATLstarPast.CanonicalTypes
open Expr BooleanReasoning TemporalDerivations CanonicalWalk
variable {n : Nat} {S : List (Formula n)}
local notation "F" => Formula n
local notation "V" => Vertex S

theorem cube_unique {d e : F} (hd : d ∈ cubes S) (he : e ∈ cubes S)
    (v : F → Prop) (dv : eval v d) (ev : eval v e) : d = e := by
  induction S generalizing d e with
  | nil =>
    simp [cubes] at hd he
    exact hd.trans he.symm
  | cons f S ih =>
    obtain ⟨a, ha, rfl | rfl⟩ := mem_cubes.mp hd <;>
      obtain ⟨b, hb, rfl | rfl⟩ := mem_cubes.mp he
    · rw [ih ha hb dv.2 ev.2]
    · exact (ev.1 dv.1).elim
    · exact (dv.1 ev.1).elim
    · rw [ih ha hb dv.2 ev.2]

def typeEdge (d e : V) : Prop := Edge d.val e.val

theorem reaches_from_origin (target : V)  :
    ∃ root : V, ¬ Member root.val (previous top) ∧
      ∃ segment : Segment typeEdge root, segment.vertex segment.len = target := by
  classical
  apply Classical.byContradiction
  intro blocked
  let ancestor (d : V) := Reach typeEdge d target
  let listed (f : F) := ∃ d : V, d.val = f ∧ ancestor d
  let rows := (cubes S).filter (fun f => decide (listed f))
  let region := orList rows
  have recover {f : F} (mem : f ∈ rows) : listed f :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  have included (d : V) (h : ancestor d) : d.val ∈ rows :=
    List.mem_filter.mpr ⟨d.property.1, decide_eq_true ⟨d, rfl, h⟩⟩
  have inRegion (d : V) (h : ancestor d) (v : F → Prop) (dv : eval v d.val) : eval v region :=
    (eval_orList ..).mpr ⟨d.val, included d h, dv⟩
  have outside (d : V) (h : ¬ ancestor d) : Proves (imp d.val (neg region)) := by
    apply tautology
    intro v
    apply (eval_imp ..).mpr
    intro dv yes
    obtain ⟨f, mem, fv⟩ := (eval_orList ..).mp yes
    obtain ⟨e, rfl, he⟩ := recover mem
    have eq : d = e := Subtype.ext (cube_unique d.property.1 e.property.1 v dv fv)
    exact h (eq ▸ he)
  have past : Proves (imp region (previous top)) := by
    apply cases_left rows
    intro f mem
    obtain ⟨d, rfl, hd⟩ := recover mem
    apply tautology
    intro v
    apply (eval_imp ..).mpr
    have mark : Member d.val (previous top) := by
      apply Classical.byContradiction
      intro no
      exact blocked ⟨d, no, hd.route⟩
    exact mark v
  have closure : Proves (imp (neg region) (nextTime (neg region))) := by
    apply cases_rule (cover S)
    intro d hd
    by_cases consistent : Consistent d
    · let vertex : V := ⟨d, hd, consistent⟩
      by_cases inside : ancestor vertex
      · apply tautology
        intro v
        exact (eval_imp ..).mpr (fun dv => (eval_imp ..).mpr (fun h => (h (inRegion vertex inside v dv)).elim))
      · have next : Proves (imp d (nextTime (neg region))) := by
          apply next_region S
          intro e he transition
          let dest : V := ⟨e, he, edge_dest transition⟩
          have no : ¬ ancestor dest := by
            intro reaches
            exact inside (Reach.prepend (edge := typeEdge) (s := vertex) (t := dest) transition reaches)
          exact outside dest no
        exact fromOne next (by simp only [eval_imp]; grind)
    · exact fromOne (Classical.byContradiction consistent) (by simp; grind)
  have denial : Proves (neg region) := refute_backward_closed past closure
  exact target.property.2 (fromOne denial (fun v h yes => h (inRegion target .start v yes)))

end ATLstarPast.CanonicalTypes


