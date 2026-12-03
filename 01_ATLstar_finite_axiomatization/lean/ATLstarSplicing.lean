import ATLstarModal

/-! The path-splicing axiom LC. A cursor follows a finite segment to a state
satisfying the target. At its endpoint it takes one edge before selecting the
next endpoint. Thus even a segment with no intermediate states makes progress. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

namespace CGS
variable (M : CGS.{u} n)

def Everywhere (p : M.State → Prop) (s : M.State) : Prop :=
  ∀ v : M.Path, v.val 0 = s → ∀ j, p (v.val j)

theorem Everywhere.here {p : M.State → Prop} {s : M.State} (h : M.Everywhere p s) : p s :=
  h (M.fromState s) rfl 0

theorem Everywhere.next {p : M.State → Prop} {s t : M.State} (h : M.Everywhere p s)
    (edge : M.Successor s t) : M.Everywhere p t := by
  intro v hv j
  have e : M.Successor s (v.val 0) := hv ▸ edge
  exact h (M.prepend s v e) rfl (j+1)

private structure Segment (p q : M.State → Prop) where
  path : M.Path
  pos : Nat
  left : Nat
  finish : p (path.val (pos + left))
  middle : ∀ j, pos ≤ j → j < pos + left → q (path.val j)

private abbrev Segment.current {p q : M.State → Prop} (c : Segment M p q) := c.path.val c.pos

private def Segment.tail {p q : M.State → Prop} (c : Segment M p q) (h : 0 < c.left) :
    Segment M p q where
  path := c.path
  pos := c.pos+1
  left := c.left-1
  finish := by
    have eq : c.pos + 1 + (c.left - 1) = c.pos + c.left := by omega
    rw [eq]
    exact c.finish
  middle := fun j lo hi => c.middle j (by omega) (by omega)

/-- A state-level form of the countable concatenation used in LC. -/
theorem splice (p q : M.State → Prop) (s : M.State) (hs : p s)
    (extendAt : M.Everywhere (fun t => p t →
      ∃ (v : M.Path) (l : Nat), v.val 0 = t ∧ p (v.val (1+l)) ∧
        ∀ j, 1 ≤ j → j < 1+l → q (v.val j)) s) :
    ∃ w : M.Path, w.val 0 = s ∧ ∀ k, ∃ t, k ≤ t ∧ p (w.val t) ∧
      ∀ j, k ≤ j → j < t → q (w.val j) := by
  classical
  let enabled := fun t => p t →
    ∃ (v : M.Path) (l : Nat), v.val 0 = t ∧ p (v.val (1+l)) ∧
      ∀ j, 1 ≤ j → j < 1+l → q (v.val j)
  let Cursor := {c : Segment M p q // M.Everywhere enabled c.current}
  let initial : Cursor := ⟨⟨M.fromState s, 0, 0, hs, fun _ _ h => by omega⟩, extendAt⟩
  have advance (c : Cursor) : ∃ d : Cursor, M.Successor c.val.current d.val.current ∧
      (0 < c.val.left → d.val.left + 1 = c.val.left) := by
    by_cases pos : 0 < c.val.left
    · have e := c.val.path.property c.val.pos
      exact ⟨⟨c.val.tail M pos, c.property.next M e⟩, e, fun _ => by
        change c.val.left - 1 + 1 = c.val.left
        omega⟩
    · have hz : c.val.left = 0 := by omega
      have hp : p c.val.current := by simpa [Segment.current, hz] using c.val.finish
      obtain ⟨v, l, hv, last, mid⟩ := c.property.here M hp
      have e : M.Successor c.val.current (v.val 1) := hv ▸ v.property 0
      exact ⟨⟨⟨v, 1, l, last, mid⟩, c.property.next M e⟩, e, fun h => (pos h).elim⟩
  let next (c : Cursor) := (advance c).choose
  let trace : Nat → Cursor := Nat.rec (motive := fun _ => Cursor) initial (fun _ c => next c)
  let w : M.Path := ⟨fun k => (trace k).val.current,
    fun k => (advance (trace k)).choose_spec.1⟩
  refine ⟨w, rfl, fun k => ?_⟩
  have reaches (l : Nat) : ∀ k, (trace k).val.left = l → ∃ t, k ≤ t ∧ p (w.val t) ∧
      ∀ j, k ≤ j → j < t → q (w.val j) := by
    induction l with
    | zero =>
      intro j h
      have hp := (trace j).val.finish
      exact ⟨j, Nat.le_refl _, by simpa [w, Segment.current, h] using hp, fun _ _ _ => by omega⟩
    | succ l ih =>
      intro j h
      have hp : 0 < (trace j).val.left := by omega
      have hnext : (trace (j+1)).val.left + 1 = (trace j).val.left :=
        (advance (trace j)).choose_spec.2 hp
      obtain ⟨t, ht, pt, qt⟩ := ih (j+1) (by omega)
      refine ⟨t, by omega, pt, fun r lo hi => ?_⟩
      by_cases eq : r = j
      · subst r
        exact (trace j).val.middle _ (Nat.le_refl _) (by omega)
      · exact qt r (by omega) hi
  exact reaches _ k rfl
end CGS

theorem valid_lc {a b : Formula n} (ha : a.isState = true) (hb : b.isState = true) :
    Valid.{u} (imp (ag (imp a (ex (untilF b a)))) (imp a (somePath (always (untilF b a))))) := by
  intro M w k
  simp only [CGS.holds_imp]
  intro hall hstart
  have extendAt : M.Everywhere (fun t => M.StateHolds a t →
      ∃ (v : M.Path) (l : Nat), v.val 0 = t ∧ M.StateHolds a (v.val (1+l)) ∧
      ∀ j, 1 ≤ j → j < 1+l → M.StateHolds b (v.val j)) (w.val k) := by
    intro path hpath j hp
    have law := (M.holds_always _ path 0).mp ((M.holds_allPaths _ w k).mp hall path hpath) j (Nat.zero_le _)
    have enabled := (M.holds_imp _ _ path j).mp law ((M.holds_at_state ha path j).mpr hp)
    obtain ⟨v, hv, t, ht, hpa, hqb⟩ := (M.holds_somePath _ path j).mp enabled
    have eq : 1 + (t-1) = t := by omega
    refine ⟨v, t-1, hv, ?_, fun r hr hrt => (M.holds_at_state hb v r).mp (hqb r hr (by omega))⟩
    rw [eq]
    exact (M.holds_at_state ha v t).mp hpa
  obtain ⟨v, hv, segments⟩ := M.splice _ _ _ ((M.holds_at_state ha w k).mp hstart) extendAt
  apply (M.holds_somePath _ w k).mpr
  refine ⟨v, hv, (M.holds_always _ v 0).mpr (fun j _ => ?_)⟩
  obtain ⟨t, ht, hp, hq⟩ := segments j
  exact ⟨t, ht, (M.holds_at_state ha v t).mpr hp,
    fun r lo hi => (M.holds_at_state hb v r).mpr (hq r lo hi)⟩

end ATLstar
