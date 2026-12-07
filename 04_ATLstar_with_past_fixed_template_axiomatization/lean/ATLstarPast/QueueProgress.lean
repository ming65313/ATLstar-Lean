import ATLstarPast.MonitorOrder

/-! The order and descent arguments for persistent Streett progress items.
The local hypotheses concern the configured layers on one path, including
the actual parent prefix used for each layer. -/
namespace ATLstarPast.QueueOrder

universe u
variable {Item : Type u} [DecidableEq Item]

/-- Retained entries keep their order. Reset and new entries are appended;
an incoming duplicate of a retained entry does not move the old entry. -/
def update (queue : List Item) (retain : Item → Bool) (incoming : List Item) : List Item :=
  MonitorOrder.scan (queue.filter retain) incoming

def ahead (item : Item) (queue : List Item) : List Item :=
  queue.takeWhile (· != item)

private theorem ahead_append (item : Item) (queue tail : List Item) (mem : item ∈ queue) :
    ahead item (queue ++ tail) = ahead item queue := by
  induction queue with
  | nil => cases mem
  | cons a queue ih =>
    by_cases eq : a = item
    · subst a
      simp [ahead]
    · have below : item ∈ queue := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [ahead, List.takeWhile_cons, eq] using congrArg (a :: ·) (ih below)

private theorem ahead_filter (item : Item) (queue : List Item) (retain : Item → Bool)
    (kept : retain item = true) :
    ahead item (queue.filter retain) = (ahead item queue).filter retain := by
  induction queue with
  | nil => rfl
  | cons a queue ih =>
    by_cases eq : a = item
    · subst a
      simp [ahead, kept]
    · cases flag : retain a <;> simp [ahead, eq, flag] at ih ⊢
      all_goals exact ih

theorem ahead_update (item : Item) (queue incoming : List Item) (retain : Item → Bool)
    (mem : item ∈ queue) (kept : retain item = true) :
    ahead item (update queue retain incoming) = (ahead item queue).filter retain := by
  obtain ⟨tail, appended⟩ := MonitorOrder.scan_extends (queue.filter retain) incoming
  have retained : item ∈ queue.filter retain := List.mem_filter.mpr ⟨mem, kept⟩
  rw [update, appended, ahead_append item _ tail retained, ahead_filter item queue retain kept]

theorem persistent_prefix (queue : Nat → List Item) (retain : Nat → Item → Bool)
    (incoming : Nat → List Item) (item : Item) (start : Nat)
    (evolves : ∀ t, queue (t + 1) = update (queue t) (retain t) (incoming t))
    (persists : ∀ t, start ≤ t → item ∈ queue t ∧ retain t item = true) :
    ∃ stable, start ≤ stable ∧ ∀ t, stable ≤ t → ahead item (queue t) = ahead item (queue stable) := by
  apply eventually_constant_prefix (fun t => ahead item (queue t)) start
  intro t later
  rw [evolves, ahead_update item _ _ _ (persists t later).1 (persists t later).2]
  exact List.filter_sublist

end ATLstarPast.QueueOrder

namespace ATLstarPast.QueueProgress

universe u
variable {Item : Type u}

inductive Level where
  | good (round : Nat)
  | transition (round : Nat)
  deriving DecidableEq

def Level.index : Level → Nat
  | .good round => 2 * round
  | .transition round => 2 * round + 1

theorem Level.eq_of_index_eq {a b : Level} (same : a.index = b.index) : a = b := by
  cases a <;> cases b <;> simp [Level.index] at same ⊢ <;> omega

private theorem least_value {p : Nat → Prop} (existsValue : ∃ k, p k) :
    ∃ k, p k ∧ ∀ j < k, ¬ p j := by
  classical
  obtain ⟨k, holds⟩ := existsValue
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller : ∃ j, j < k ∧ p j
    · obtain ⟨j, lt, yes⟩ := smaller
      exact ih j lt yes
    · exact ⟨k, holds, fun j lt yes => smaller ⟨j, lt, yes⟩⟩

theorem descending_stabilizes (rank : Nat → Nat) (start : Nat)
    (descending : ∀ t, start ≤ t → rank (t + 1) ≤ rank t) :
    ∃ settles, start ≤ settles ∧ ∀ t, settles ≤ t → rank t = rank settles := by
  let occurs (r : Nat) := ∃ t, start ≤ t ∧ rank t = r
  obtain ⟨r, ⟨settles, first, eq⟩, least⟩ :=
    least_value (p := occurs) ⟨rank start, start, Nat.le_refl _, rfl⟩
  refine ⟨settles, first, fun t later => ?_⟩
  have upper (offset : Nat) : rank (settles + offset) ≤ rank settles := by
    induction offset with
    | zero => simp
    | succ offset ih =>
      exact Nat.le_trans (descending (settles + offset) (by omega)) ih
  have above : r ≤ rank t := Nat.le_of_not_gt (fun lt => least _ lt ⟨t, by omega, rfl⟩)
  have below := upper (t - settles)
  rw [show settles + (t - settles) = t by omega] at below
  omega

def Settled (layer : Nat → Item → Option Level) (item : Item) (start : Nat) : Prop :=
  ∃ round, ∀ t, start ≤ t → layer t item = some (.good round)

/-- After all earlier items have settled, the next item is configured.
Its own level never increases and a transition level cannot persist. -/
theorem settle_item (layer : Nat → Item → Option Level) (item : Item) (start : Nat)
    (configured : ∀ t, start ≤ t → ∃ l, layer t item = some l)
    (advances : ∀ t, start ≤ t → ∀ a b, layer t item = some a →
      layer (t + 1) item = some b → b.index ≤ a.index ∧
        (∀ r, a = .transition r → b.index < a.index)) :
    ∃ settles, start ≤ settles ∧ Settled layer item settles := by
  let read := fun t => (layer t item).getD (.good 0)
  have reads (t) (ht : start ≤ t) : layer t item = some (read t) := by
    obtain ⟨l, eq⟩ := configured t ht
    simp [read, eq]
  obtain ⟨settles, later, same⟩ := descending_stabilizes (fun t => (read t).index) start
    (fun t ht => (advances t ht _ _ (reads t ht) (reads (t + 1) (by omega))).1)
  have fixed (t) (ht : settles ≤ t) : read t = read settles := Level.eq_of_index_eq (same t ht)
  cases kind : read settles with
  | good round =>
    exact ⟨settles, later, round, fun t ht => by simpa [fixed t ht, kind] using reads t (by omega)⟩
  | transition round =>
    have move := (advances settles later _ _ (reads settles later) (reads (settles + 1) (by omega))).2 round kind
    rw [fixed (settles + 1) (by omega)] at move
    exact (Nat.lt_irrefl _ move).elim

/-- Induction through the fixed prefix in the fairness proof. The local
hypothesis sees the earlier items and their actual stationary levels. -/
theorem settle_prefix (layer : Nat → Item → Option Level) (order : List Item) (start : Nat)
    (relative : ∀ (i : Fin order.length) lower, start ≤ lower →
      (∀ j : Fin order.length, j < i → Settled layer order[j] lower) →
      ∃ settles, lower ≤ settles ∧ Settled layer order[i] settles) :
    ∃ settles, start ≤ settles ∧ ∀ i : Fin order.length, Settled layer order[i] settles := by
  have build (bound : Nat) (inside : bound ≤ order.length) :
      ∃ settles, start ≤ settles ∧ ∀ i : Fin order.length, i.val < bound → Settled layer order[i] settles := by
    induction bound with
    | zero => exact ⟨start, Nat.le_refl _, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ bound ih =>
      obtain ⟨lower, begins, settled⟩ := ih (by omega)
      let next : Fin order.length := ⟨bound, by omega⟩
      obtain ⟨settles, later, last⟩ := relative next lower begins (fun j before => settled j before)
      refine ⟨settles, by omega, fun i within => ?_⟩
      by_cases earlier : i.val < bound
      · obtain ⟨round, fixed⟩ := settled i earlier
        exact ⟨round, fun t ht => fixed t (by omega)⟩
      · have eq : i = next := Fin.ext (show i.val = bound by omega)
        subst i
        exact last
  obtain ⟨settles, initial, all⟩ := build order.length (Nat.le_refl _)
  exact ⟨settles, initial, fun i => all i i.isLt⟩

def InfinitelyOften (event : Nat → Prop) : Prop :=
  ∀ start, ∃ t, start ≤ t ∧ event t

/-- A shift-invariant Streett pair is met once the stable-prefix argument
gives a good layer on the tail where the reset event no longer appears. -/
theorem streett (bad reset : Nat → Prop)
    (avoids_bad : ∀ start, (∀ t, start ≤ t → ¬ reset t) →
      ∃ settles, start ≤ settles ∧ ∀ t, settles ≤ t → ¬ bad t) :
    InfinitelyOften bad → InfinitelyOften reset := by
  classical
  intro manyBad
  apply Classical.byContradiction
  intro notOften
  obtain ⟨start, stopped⟩ : ∃ start, ∀ t, start ≤ t → ¬ reset t := by
    apply Classical.byContradiction
    intro noStopping
    apply notOften
    intro start
    apply Classical.byContradiction
    intro none
    exact noStopping ⟨start, fun t late hit => none ⟨t, late, hit⟩⟩
  obtain ⟨settles, _, good⟩ := avoids_bad start stopped
  obtain ⟨t, late, fails⟩ := manyBad settles
  exact good t late fails

end ATLstarPast.QueueProgress

