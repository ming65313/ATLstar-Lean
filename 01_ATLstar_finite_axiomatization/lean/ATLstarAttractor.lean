import Std

/-! Reachability subgames in sections s6-3-1 and c9-1. Inductive membership
also handles limit stages on infinitely branching graphs. On finitely branching
graphs every member occurs at a natural stage and one positional choice suffices
simultaneously for all starting points. -/
namespace ATLstar.Game
universe u
variable {V : Type u}

structure Arena (V : Type u) where
  edge : V → V → Prop
  owner : V → Bool
  serial : ∀ v, ∃ t, edge v t

variable (G : Arena V) (player : Bool) (goal : V → Prop)

/-- Least set containing the target and closed under the two predecessor rules. -/
inductive Attr : V → Prop
  | target {v} : goal v → Attr v
  | own {v t} : G.owner v = player → G.edge v t → Attr t → Attr v
  | opponent {v} : G.owner v ≠ player → (∀ t, G.edge v t → Attr t) → Attr v

theorem attr_least (S : V → Prop) (target : ∀ v, goal v → S v)
    (own : ∀ v t, G.owner v = player → G.edge v t → S t → S v)
    (opp : ∀ v, G.owner v ≠ player → (∀ t, G.edge v t → S t) → S v)
    {v} (h : Attr G player goal v) : S v := by
  induction h with
  | target h => exact target _ h
  | own ho he _ ih => exact own _ _ ho he ih
  | opponent ho _ ih => exact opp _ ho ih

theorem outside_own {v} (out : ¬ Attr G player goal v) (owner : G.owner v = player) :
    ∀ t, G.edge v t → ¬ Attr G player goal t := fun _ edge h => out (.own owner edge h)

theorem outside_opponent {v} (out : ¬ Attr G player goal v) (owner : G.owner v ≠ player) :
    ∃ t, G.edge v t ∧ ¬ Attr G player goal t := by
  classical
  apply Classical.byContradiction
  intro no
  apply out (.opponent owner _)
  intro t edge
  exact Classical.byContradiction (fun h => no ⟨t, edge, h⟩)

theorem complement_serial {v} (out : ¬ Attr G player goal v) :
    ∃ t, G.edge v t ∧ ¬ Attr G player goal t := by
  by_cases eq : G.owner v = player
  · obtain ⟨t, edge⟩ := G.serial v
    exact ⟨t, edge, outside_own G player goal out eq t edge⟩
  · exact outside_opponent G player goal out eq

def stage : Nat → V → Prop
  | 0, v => goal v
  | k+1, v => stage k v ∨
      (G.owner v = player ∧ ∃ t, G.edge v t ∧ stage k t) ∨
      (G.owner v ≠ player ∧ ∀ t, G.edge v t → stage k t)

theorem stage_mono {a b : Nat} (le : a ≤ b) {v} (h : stage G player goal a v) :
    stage G player goal b v := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem stage_attr {k v} (h : stage G player goal k v) : Attr G player goal v := by
  induction k generalizing v with
  | zero => exact .target h
  | succ k ih =>
    rcases h with prior | ⟨owner,t,edge,mem⟩ | ⟨owner,all⟩
    · exact ih prior
    · exact .own owner edge (ih mem)
    · exact .opponent owner (fun t e => ih (all t e))

def LocallyFinite := ∀ v, ∃ xs : List V, ∀ t, G.edge v t ↔ t ∈ xs

theorem attr_finite_stage (finite : LocallyFinite G) {v} (h : Attr G player goal v) :
    ∃ k, stage G player goal k v := by
  induction h with
  | target h => exact ⟨0, h⟩
  | own owner edge _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k+1, Or.inr (Or.inl ⟨owner, _, edge, hk⟩)⟩
  | @opponent v owner _ ih =>
    obtain ⟨xs, listed⟩ := finite v
    have bound (ys : List V) (sub : ∀ t ∈ ys, G.edge v t) :
        ∃ k, ∀ t ∈ ys, stage G player goal k t := by
      induction ys with
      | nil => exact ⟨0, by simp⟩
      | cons x ys ind =>
        obtain ⟨kx, hx⟩ := ih x (sub x (by simp))
        obtain ⟨ky, hy⟩ := ind (fun t ht => sub t (List.mem_cons_of_mem _ ht))
        refine ⟨max kx ky, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | mem
        · exact stage_mono G player goal (by omega) hx
        · exact stage_mono G player goal (by omega) (hy t mem)
    obtain ⟨k, all⟩ := bound xs (fun t ht => (listed t).mpr ht)
    exact ⟨k+1, Or.inr (Or.inr ⟨owner, fun t ht => all t ((listed t).mp ht)⟩)⟩

/-- The least natural stage, with zero used outside their union. -/
private theorem least {P : Nat → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  classical
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases earlier : ∃ j, j < k ∧ P j
    · obtain ⟨j, lt, hj⟩ := earlier
      exact ih j lt hj
    · exact ⟨k, hk, fun j hj => by
        apply Classical.byContradiction
        intro no
        exact earlier ⟨j, by omega, hj⟩⟩

noncomputable def rank (v : V) : Nat := by
  classical
  exact if h : ∃ k, stage G player goal k v then (least h).choose else 0

theorem rank_spec {v} (h : ∃ k, stage G player goal k v) :
    stage G player goal (rank G player goal v) v ∧
      ∀ j, stage G player goal j v → rank G player goal v ≤ j := by
  classical
  simpa only [rank, dite_eq_left h] using (least h).choose_spec

theorem progress {v} (mem : ∃ k, stage G player goal k v) (away : ¬ goal v) :
    (G.owner v = player → ∃ t, G.edge v t ∧ ∃ k, k < rank G player goal v ∧ stage G player goal k t) ∧
    (G.owner v ≠ player → ∀ t, G.edge v t → ∃ k, k < rank G player goal v ∧ stage G player goal k t) := by
  have spec := rank_spec G player goal mem
  cases eq : rank G player goal v with
  | zero =>
    have initial : stage G player goal 0 v := eq ▸ spec.1
    exact (away initial).elim
  | succ k =>
    have step : stage G player goal (k+1) v := eq ▸ spec.1
    rcases step with old | ⟨owner,t,e,ht⟩ | ⟨owner,all⟩
    · have bound := spec.2 k old
      omega
    · exact ⟨fun _ => ⟨t, e, k, by omega, ht⟩, fun neg => (neg owner).elim⟩
    · exact ⟨fun eq => (owner eq).elim, fun _ t e => ⟨k, by omega, all t e⟩⟩

/-- One positional move function works from the entire natural-stage attractor.
The target is visited within the rank of the initial vertex. -/
theorem positional_reach :
    ∃ choose : V → V, (∀ v, G.edge v (choose v)) ∧
      ∀ path : Nat → V, (∀ j, G.edge (path j) (path (j+1))) →
      (∀ j, G.owner (path j) = player → path (j+1) = choose (path j)) →
      (∃ k, stage G player goal k (path 0)) →
      ∃ j, j ≤ rank G player goal (path 0) ∧ goal (path j) := by
  classical
  let active v := (∃ k, stage G player goal k v) ∧ ¬ goal v ∧ G.owner v = player
  let choose v := if h : active v then ((progress G player goal h.1 h.2.1).1 h.2.2).choose
                   else (G.serial v).choose
  have chosen {v} (h : active v) : G.edge v (choose v) ∧
      ∃ k, k < rank G player goal v ∧ stage G player goal k (choose v) := by
    simpa [choose, h] using ((progress G player goal h.1 h.2.1).1 h.2.2).choose_spec
  refine ⟨choose, fun v => ?_, fun path edges obey start => ?_⟩
  · by_cases h : active v
    · exact (chosen h).1
    · simpa [choose, h] using (G.serial v).choose_spec
  · have reach (r : Nat) (j : Nat) (mem : ∃ k, stage G player goal k (path j))
        (eq : rank G player goal (path j) = r) : ∃ t, t ≤ j+r ∧ goal (path t) := by
      induction r using Nat.strongRecOn generalizing j with
      | ind r ih =>
        by_cases target : goal (path j)
        · exact ⟨j, by omega, target⟩
        · have down : ∃ k, k < rank G player goal (path j) ∧ stage G player goal k (path (j+1)) := by
            by_cases owner : G.owner (path j) = player
            · rw [obey j owner]
              exact (chosen ⟨mem, target, owner⟩).2
            · exact (progress G player goal mem target).2 owner _ (edges j)
          obtain ⟨k, lt, hk⟩ := down
          have nextMem : ∃ l, stage G player goal l (path (j+1)) := ⟨k, hk⟩
          have bound := (rank_spec G player goal nextMem).2 k hk
          obtain ⟨t, ht, gt⟩ := ih _ (show rank G player goal (path (j+1)) < r by omega)
            (j+1) nextMem rfl
          exact ⟨t, by omega, gt⟩
    simpa using reach _ 0 start rfl

/-! The infinitely branching example in s6-3-1. A universal vertex chooses
a chain of arbitrary length. Its attractor membership exceeds every finite stage. -/
namespace Unbounded
inductive Vertex where
  | root
  | chain (distance : Nat)
  deriving DecidableEq

def graph : Arena Vertex where
  owner := fun _ => false
  edge := fun v t => match v with
    | .root => ∃ k, t = .chain (k+1)
    | .chain k => t = .chain (k-1)
  serial := fun v => by
    cases v with
    | root => exact ⟨.chain 1, 0, rfl⟩
    | chain k => exact ⟨.chain (k-1), rfl⟩

def target (v : Vertex) := v = .chain 0

theorem chain_stage (k d : Nat) : stage graph true target k (.chain d) ↔ d ≤ k := by
  induction k generalizing d with
  | zero => simp [stage, target]
  | succ k ih =>
    change (stage graph true target k (.chain d) ∨
      (false = true ∧ _) ∨ (false ≠ true ∧ ∀ t, t = .chain (d-1) → stage graph true target k t)) ↔ _
    simp [ih]
    omega

theorem root_beyond_finite : Attr graph true target .root ∧
    ∀ k, ¬ stage graph true target k .root := by
  constructor
  · apply Attr.opponent (by decide)
    rintro _ ⟨d, rfl⟩
    exact stage_attr _ _ _ ((chain_stage (d+1) (d+1)).mpr (Nat.le_refl _))
  · intro k
    induction k with
    | zero => intro h; cases h
    | succ k ih =>
      rintro (old | ⟨no, _⟩ | ⟨_, all⟩)
      · exact ih old
      · cases no
      · have bad := (chain_stage k (k+1)).mp (all (.chain (k+1)) ⟨k, rfl⟩)
        omega

end Unbounded
end ATLstar.Game
