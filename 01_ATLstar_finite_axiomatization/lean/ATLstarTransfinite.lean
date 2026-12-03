import ATLstarAttractor

/-! The transfinite reachability argument in s6-3-1. The height of a
well-founded branching tree represents an ordinal rank. No enumeration or
bound on branching is required. -/
namespace ATLstar.Game
universe u

inductive Height : Type (u+1) where
  | node (I : Type u) (child : I → Height)

namespace Height
def Le : Height.{u} → Height.{u} → Prop
  | .node _ a, .node _ b => ∀ i, ∃ j, Le (a i) (b j)
termination_by structural a _ => a

def Lt (a : Height.{u}) : Height.{u} → Prop
  | .node _ b => ∃ j, a.Le (b j)

theorem refl (a : Height.{u}) : a.Le a := by
  induction a with
  | node I f ih => exact fun i => ⟨i, ih i⟩

theorem trans {a b c : Height.{u}} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  induction a generalizing b c with
  | node I f ih =>
    cases b with
    | node J g =>
      cases c with
      | node K h =>
        intro i
        obtain ⟨j, hj⟩ := ab i
        obtain ⟨k, hk⟩ := bc j
        exact ⟨k, ih i hj hk⟩

theorem le_lt {a b c : Height.{u}} (ab : a.Le b) (bc : b.Lt c) : a.Lt c := by
  cases c with
  | node I f =>
    obtain ⟨i, hi⟩ := bc
    exact ⟨i, trans ab hi⟩

theorem lt_of_not_le (a b : Height.{u}) (no : ¬ a.Le b) : b.Lt a := by
  classical
  induction a generalizing b with
  | node I f ih =>
    cases b with
    | node J g =>
      have miss : ∃ i, ∀ j, ¬ (f i).Le (g j) := by
        apply Classical.byContradiction
        intro none
        apply no
        intro i
        apply Classical.byContradiction
        intro noChild
        exact none ⟨i, fun j h => noChild ⟨j,h⟩⟩
      obtain ⟨i, hi⟩ := miss
      refine ⟨i, ?_⟩
      cases eq : f i with
      | node K h =>
        intro j
        have lt := ih i (g j) (hi j)
        rw [eq] at lt
        exact lt

theorem wf : WellFounded (@Lt.{u}) := by
  have bounded (b : Height.{u}) : ∀ a, a.Le b → Acc Lt a := by
    induction b with
    | node I f ih =>
      intro a le
      cases a with
      | node J g =>
        apply Acc.intro
        intro y lt
        obtain ⟨j, hj⟩ := lt
        obtain ⟨i, hi⟩ := le j
        exact ih i y (trans hj hi)
  exact ⟨fun a => bounded a a (refl a)⟩

theorem minimum (P : Height.{u} → Prop) (ex : ∃ r, P r) :
    ∃ r, P r ∧ ∀ t, P t → r.Le t := by
  classical
  obtain ⟨r, hr⟩ := ex
  induction r using wf.induction with
  | h r ih =>
    by_cases lower : ∃ t, t.Lt r ∧ P t
    · obtain ⟨t, lt, ht⟩ := lower
      exact ih t lt ht
    · exact ⟨r, hr, fun t ht => Classical.byContradiction
        (fun no => lower ⟨t, lt_of_not_le r t no, ht⟩)⟩
end Height

variable {V : Type u} (G : Arena V) (player : Bool) (goal : V → Prop)

private inductive Ranked : V → Height.{u} → Prop
  | target {v} : goal v → Ranked v (.node (ULift.{u} Empty) (fun i => i.down.elim))
  | own {v t r} : G.owner v = player → G.edge v t → Ranked t r →
      Ranked v (.node (ULift.{u} Unit) (fun _ => r))
  | opponent {v} (r : {t : V // G.edge v t} → Height.{u}) : G.owner v ≠ player →
      (∀ t, Ranked t.val (r t)) → Ranked v (.node _ r)

private theorem rank_exists {v} (mem : Attr G player goal v) : ∃ r, Ranked G player goal v r := by
  induction mem with
  | target h => exact ⟨_, .target h⟩
  | own owner edge _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨_, .own owner edge hr⟩
  | @opponent v owner _ ih =>
    let r (t : {s : V // G.edge v s}) := (ih t.val t.property).choose
    exact ⟨_, .opponent r owner (fun t => (ih t.val t.property).choose_spec)⟩

private theorem Ranked.member {v r} (hr : Ranked G player goal v r) : Attr G player goal v := by
  induction hr with
  | target h => exact .target h
  | own owner edge _ ih => exact .own owner edge ih
  | opponent _ owner _ ih => exact .opponent owner (fun t e => ih ⟨t,e⟩)

private noncomputable def height (v : V) (h : Attr G player goal v) : Height.{u} :=
  (Height.minimum _ (rank_exists G player goal h)).choose

private theorem minimal {v} (h : Attr G player goal v) :
    Ranked G player goal v (height G player goal v h) ∧
      ∀ t, Ranked G player goal v t → (height G player goal v h).Le t :=
  (Height.minimum _ (rank_exists G player goal h)).choose_spec

private def Lower (v : V) (h : Attr G player goal v) (t : V) :=
  ∃ mem : Attr G player goal t, (height G player goal t mem).Lt (height G player goal v h)

private theorem decrease {v} (h : Attr G player goal v) (away : ¬ goal v) :
    (G.owner v = player → ∃ t, G.edge v t ∧ Lower G player goal v h t) ∧
    (G.owner v ≠ player → ∀ t, G.edge v t → Lower G player goal v h t) := by
  have build (r : Height.{u}) (hr : Ranked G player goal v r) :
      (G.owner v = player → ∃ t, G.edge v t ∧ ∃ m : Attr G player goal t,
        (height G player goal t m).Lt r) ∧
      (G.owner v ≠ player → ∀ t, G.edge v t → ∃ m : Attr G player goal t,
        (height G player goal t m).Lt r) := by
    cases hr with
    | target yes => exact (away yes).elim
    | own owner edge child =>
      have m := child.member G player goal
      exact ⟨fun _ => ⟨_, edge, m, ⟨ULift.up (), (minimal G player goal m).2 _ child⟩⟩,
        fun no => (no owner).elim⟩
    | opponent children owner all =>
      refine ⟨fun yes => (owner yes).elim, fun _ t edge => ?_⟩
      have rank := all ⟨t,edge⟩
      have m := rank.member G player goal
      exact ⟨m, ⟨⟨t,edge⟩, (minimal G player goal m).2 _ rank⟩⟩
  exact build _ (minimal G player goal h).1

/-- Positional reachability for every vertex of the unrestricted attractor.
Once the starting vertex is fixed, every compliant infinite play reaches the
target at a finite position, including when its starting rank is transfinite. -/
theorem attr_positional_closed :
    ∃ choose : V → V, (∀ v, G.edge v (choose v)) ∧
      (∀ v t, Attr G player goal v → ¬ goal v → G.edge v t →
        (G.owner v = player → t = choose v) → Attr G player goal t) ∧
      ∀ path : Nat → V, (∀ j, G.edge (path j) (path (j+1))) →
      (∀ j, G.owner (path j) = player → path (j+1) = choose (path j)) →
      Attr G player goal (path 0) → ∃ j, goal (path j) := by
  classical
  let active v := Attr G player goal v ∧ ¬ goal v ∧ G.owner v = player
  let choose v := if h : active v then ((decrease G player goal h.1 h.2.1).1 h.2.2).choose
                   else (G.serial v).choose
  have chosen {v} (h : active v) : G.edge v (choose v) ∧ Lower G player goal v h.1 (choose v) := by
    simpa [choose, h] using ((decrease G player goal h.1 h.2.1).1 h.2.2).choose_spec
  refine ⟨choose, fun v => ?_, fun v t m away edge follows => ?_, fun path edges obey start => ?_⟩
  · by_cases h : active v
    · exact (chosen h).1
    · simpa [choose, h] using (G.serial v).choose_spec
  · by_cases own : G.owner v = player
    · rw [follows own]
      exact (chosen ⟨m,away,own⟩).2.choose
    · exact ((decrease G player goal m away).2 own t edge).choose
  · have reaches (r : Height.{u}) (j : Nat) (m : Attr G player goal (path j))
        (eq : height G player goal _ m = r) : ∃ t, goal (path t) := by
      induction r using Height.wf.induction generalizing j with
      | h r ih =>
        by_cases target : goal (path j)
        · exact ⟨j, target⟩
        · have lower : Lower G player goal (path j) m (path (j+1)) := by
            by_cases owner : G.owner (path j) = player
            · rw [obey j owner]
              exact (chosen ⟨m,target,owner⟩).2
            · exact (decrease G player goal m target).2 owner _ (edges j)
          obtain ⟨next, lt⟩ := lower
          exact ih _ (eq ▸ lt) (j+1) next rfl
    exact reaches _ 0 start rfl

theorem attr_positional :
    ∃ choose : V → V, (∀ v, G.edge v (choose v)) ∧
      ∀ path : Nat → V, (∀ j, G.edge (path j) (path (j+1))) →
      (∀ j, G.owner (path j) = player → path (j+1) = choose (path j)) →
      Attr G player goal (path 0) → ∃ j, goal (path j) := by
  obtain ⟨choose, legal, _, reach⟩ := attr_positional_closed G player goal
  exact ⟨choose, legal, reach⟩

end ATLstar.Game
