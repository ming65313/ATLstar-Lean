import ATLstarPast.LastStepSoundness

/-! Read a forward finite-word test on a reversed historical segment. A
persistent guard provides the lower boundary inside the object language. -/
namespace ATLstarPast.PastMonitor
open Expr
universe u
variable {n : Nat}
local notation "F" => Formula n

inductive Future : F → Prop where
  | atom (p : Nat) : Future (.atom p)
  | bot : Future (.bot : F)
  | neg {a} : Future a → Future (neg a)
  | conj {a b} : Future a → Future b → Future (conj a b)
  | next {a} : Future a → Future (nextTime a)
  | untilCase {a b} : Future a → Future b → Future (untilF a b)

/-- Strong next and until on a finite word whose last index is bound. -/
def finiteHolds (input : Nat → Nat → Prop) (bound : Nat) : F → Nat → Prop
  | .atom p, k => input k p
  | .bot, _ => False
  | .neg a, k => ¬ finiteHolds input bound a k
  | .conj a b, k => finiteHolds input bound a k ∧ finiteHolds input bound b k
  | .nextTime a, k => k < bound ∧ finiteHolds input bound a (k + 1)
  | .untilF a b, k =>
      ∃ j, k ≤ j ∧ j ≤ bound ∧ finiteHolds input bound b j ∧
        ∀ i, k ≤ i → i < j → finiteHolds input bound a i
  | _, _ => False

/-- Atom images are the existing input tests. The guard blocks both operators
at the first position of the segment, even when the underlying history starts earlier. -/
def reflect (guard : F) (input : Nat → F) : F → F
  | .atom p => input p
  | .bot => bot
  | .neg a => neg (reflect guard input a)
  | .conj a b => conj (reflect guard input a) (reflect guard input b)
  | .nextTime a => previous (conj guard (reflect guard input a))
  | .untilF a b => since (conj guard (reflect guard input a)) (conj guard (reflect guard input b))
  | _ => bot

theorem reflect_correct (game : Game.{u} n) (valuation : game.HistoryValuation)
    (word : game.Path) (guard : F) (tests : Nat → F)
    (input : Nat → Nat → Prop) (first last : Nat)
    (on : ∀ j, first ≤ j → j ≤ last → game.HoldsWith valuation guard word j)
    (boundary : 0 < first → ¬ game.HoldsWith valuation guard word (first - 1))
    (reads : ∀ p j, first ≤ j → j ≤ last →
      (game.HoldsWith valuation (tests p) word j ↔ input (last - j) p))
    {f : F} (future : Future f) :
    ∀ k, first ≤ k → k ≤ last →
      (game.HoldsWith valuation (reflect guard tests f) word k ↔
        finiteHolds input (last - first) f (last - k)) := by
  induction future with
  | atom p => exact reads p
  | bot =>
    rintro k hlo hhi
    change False ↔ False
    rfl
  | neg _ ih =>
    rintro k lo hi
    exact not_congr (ih k lo hi)
  | conj _ _ ia ib =>
    rintro k lo hi
    exact and_congr (ia k lo hi) (ib k lo hi)
  | @next a _ ih =>
    rintro k lo hi
    change (0 < k ∧ game.HoldsWith valuation guard word (k - 1) ∧
      game.HoldsWith valuation (reflect guard tests a) word (k - 1)) ↔
      last - k < last - first ∧ finiteHolds input (last - first) a (last - k + 1)
    constructor
    · rintro ⟨pos, holdsGuard, moved⟩
      have strict : first < k := by
        by_cases same : first = k
        · subst k
          exact (boundary pos holdsGuard).elim
        · omega
      refine ⟨by omega, ?_⟩
      rw [show last - k + 1 = last - (k - 1) by omega]
      exact (ih (k - 1) (by omega) (by omega)).mp moved
    · rintro ⟨strict, moved⟩
      have below : first ≤ k - 1 := by omega
      have pos : 0 < k := by omega
      refine ⟨pos, on _ below (by omega), (ih (k - 1) below (by omega)).mpr ?_⟩
      simpa only [show last - (k - 1) = last - k + 1 by omega] using moved
  | @untilCase a b _ _ ia ib =>
    rintro k lo hi
    change (∃ t, t ≤ k ∧
      (game.HoldsWith valuation guard word t ∧ game.HoldsWith valuation (reflect guard tests b) word t) ∧
      ∀ j, t < j → j ≤ k →
        game.HoldsWith valuation guard word j ∧ game.HoldsWith valuation (reflect guard tests a) word j) ↔
      ∃ t, last - k ≤ t ∧ t ≤ last - first ∧ finiteHolds input (last - first) b t ∧
        ∀ j, last - k ≤ j → j < t → finiteHolds input (last - first) a j
    constructor
    · rintro ⟨t, ht, ⟨endGuard, dest⟩, middle⟩
      have lower : first ≤ t := by
        by_cases h : first ≤ t
        · exact h
        · have pos : 0 < first := by omega
          have no := boundary pos
          by_cases endpoint : t = first - 1
          · exact (no (endpoint ▸ endGuard)).elim
          · exact (no (middle (first - 1) (by omega) (by omega)).1).elim
      refine ⟨last - t, by omega, by omega, (ib t lower (by omega)).mp dest, ?_⟩
      intro j hj hjt
      have jp : first ≤ last - j := by omega
      have ends := (middle (last - j) (by omega) (by omega)).2
      have result := (ia (last - j) jp (by omega)).mp ends
      simpa only [show last - (last - j) = j by omega] using result
    · rintro ⟨t, ht, upto, dest, middle⟩
      let s := last - t
      have lower : first ≤ s := by dsimp [s]; omega
      have upper : s ≤ k := by dsimp [s]; omega
      have back : last - s = t := by dsimp [s]; omega
      refine ⟨s, upper, ⟨on s lower (by omega), (ib s lower (by omega)).mpr (back.symm ▸ dest)⟩, ?_⟩
      intro j hj hjk
      refine ⟨on j (by omega) (by omega), (ia j (by omega) (by omega)).mpr ?_⟩
      exact middle (last - j) (by omega) (by omega)

theorem universal_guard_persists (game : Game.{u} n) (valuation : game.HistoryValuation)
    (word : game.Path) (a : F) {first last : Nat} (order : first ≤ last)
    (started : game.HoldsWith valuation (allPaths (always a)) word first) :
    game.HoldsWith valuation (allPaths (always a)) word last := by
  apply (game.holds_allPaths valuation _ _ _).mpr
  intro result shared
  have guarantee := (game.holds_allPaths valuation _ _ _).mp started result (Game.SameHistory.mono game shared order)
  exact (Game.holds_always (game := game)).mpr
    (fun j hj => (Game.holds_always (game := game)).mp guarantee j (Nat.le_trans order hj))

/-- If the global guard holds now, its earliest occurrence supplies the
unique segment boundary for the backward translation, with no fresh letter. -/
theorem active_interval (game : Game.{u} n) (valuation : game.HistoryValuation)
    (word : game.Path) (a : F) (last : Nat)
    (now : game.HoldsWith valuation (allPaths (always a)) word last) :
    ∃ first, first ≤ last ∧
      (∀ j, first ≤ j → game.HoldsWith valuation (allPaths (always a)) word j) ∧
      (0 < first → ¬ game.HoldsWith valuation (allPaths (always a)) word (first - 1)) := by
  let holds := fun j => game.HoldsWith valuation (allPaths (always a)) word j
  obtain ⟨first, hit, earliest⟩ := least_task (pred := holds) ⟨last, now⟩
  have bound : first ≤ last := by
    classical
    exact Classical.byContradiction (fun no => earliest last (by omega) now)
  exact ⟨first, bound, fun j hj => universal_guard_persists game valuation word a hj hit,
    fun pos => earliest (first - 1) (by omega)⟩


/-- At an active position this formula identifies the first activation of the
guard. At all later active positions its previous-time test is false. -/
def activation (guard : F) := conj guard (neg (previous guard))

theorem activation_iff (game : Game.{u} n) (valuation : game.HistoryValuation)
    (word : game.Path) (a : F) (last : Nat)
    (now : game.HoldsWith valuation (allPaths (always a)) word last) :
    ∃ first, first ≤ last ∧ ∀ k, k ≤ last →
      (game.HoldsWith valuation (activation (allPaths (always a))) word k ↔ k = first) := by
  obtain ⟨first, bound, active, boundary⟩ := active_interval game valuation word a last now
  refine ⟨first, bound, fun k _ => ?_⟩
  change (game.HoldsWith valuation (allPaths (always a)) word k ∧
    ¬ (0 < k ∧ game.HoldsWith valuation (allPaths (always a)) word (k - 1))) ↔ k = first
  constructor
  · rintro ⟨on, noPast⟩
    by_cases lt : k < first
    · exact (boundary (by omega)
        (universal_guard_persists game valuation word a (show k ≤ first - 1 by omega) on)).elim
    · by_cases greater : first < k
      · exact (noPast ⟨by omega, active (k - 1) (by omega)⟩).elim
      · omega
  · rintro rfl
    exact ⟨active _ (Nat.le_refl _), fun h => boundary h.1 h.2⟩

end ATLstarPast.PastMonitor

/-! A cut in an input word does not change a Muller condition on the run if
the new initial automaton state is the one reached at the cut. -/
namespace ATLstarPast.MonitorAcceptance
universe u v
variable {Alphabet : Type u} {State : Type v}

def run (step : State → Alphabet → State) (word : Nat → Alphabet) (start : State) : Nat → State
  | 0 => start
  | k + 1 => step (run step word start k) (word k)

def prefixThen (pre : List Alphabet) (tail : Nat → Alphabet) (k : Nat) : Alphabet :=
  if h : k < pre.length then pre[k] else tail (k - pre.length)

theorem run_prefix (step : State → Alphabet → State) (pre : List Alphabet)
    (tail : Nat → Alphabet) (start : State) :
    run step (prefixThen pre tail) start pre.length = pre.foldl step start := by
  have eqUpTo (k : Nat) (hk : k ≤ pre.length) :
      run step (prefixThen pre tail) start k = (pre.take k).foldl step start := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have inPrefix : k < pre.length := by omega
      rw [run, ih (by omega)]
      rw [List.take_succ_eq_append_getElem inPrefix, List.foldl_append]
      simp [prefixThen, inPrefix]
  simpa using eqUpTo pre.length (Nat.le_refl _)

theorem run_tail (step : State → Alphabet → State) (pre : List Alphabet)
    (tail : Nat → Alphabet) (start : State) (k : Nat) :
    run step (prefixThen pre tail) start (pre.length + k) =
      run step tail (pre.foldl step start) k := by
  induction k with
  | zero => simpa [run] using run_prefix step pre tail start
  | succ k ih =>
    rw [Nat.add_succ, run, run, ih]
    simp [prefixThen, show ¬ pre.length + k < pre.length by omega]

def recurring (observed : Nat → State) (s : State) : Prop :=
  ∀ b, ∃ k, b ≤ k ∧ observed k = s

theorem recurring_tail (observed : Nat → State) (cut : Nat) (s : State) :
    recurring observed s ↔ recurring (fun k => observed (cut + k)) s := by
  constructor
  · intro infinitely b
    obtain ⟨k, bound, hit⟩ := infinitely (cut + b)
    exact ⟨k - cut, by omega, by simpa only [show cut + (k - cut) = k by omega] using hit⟩
  · intro infinitely b
    obtain ⟨k, bound, hit⟩ := infinitely b
    exact ⟨cut + k, by omega, hit⟩

def accepts (step : State → Alphabet → State) (condition : (State → Prop) → Prop)
    (start : State) (word : Nat → Alphabet) : Prop :=
  condition (recurring (run step word start))

theorem accepts_after_prefix (step : State → Alphabet → State) (condition : (State → Prop) → Prop)
    (start : State) (pre : List Alphabet) (word : Nat → Alphabet) :
    accepts step condition start (prefixThen pre word) ↔
      accepts step condition (pre.foldl step start) word := by
  have recurringEq : recurring (run step (prefixThen pre word) start) =
      recurring (run step word (pre.foldl step start)) := by
    funext s
    apply propext
    exact (recurring_tail _ pre.length s).trans (by simp only [run_tail])
  unfold accepts
  rw [recurringEq]

/-- Any reachable initial number is sound for a suffix-closed specification
recognized by the monitor from its designated initial number. -/
theorem reachable_start_sound (step : State → Alphabet → State) (condition : (State → Prop) → Prop)
    (specification : (Nat → Alphabet) → Prop) (start : State)
    (suffixClosed : ∀ pre word, specification (prefixThen pre word) → specification word)
    (sound : ∀ word, accepts step condition start word → specification word)
    (reachable : State) (pre : List Alphabet) (reaches : pre.foldl step start = reachable)
    (word : Nat → Alphabet) (accepted : accepts step condition reachable word) : specification word := by
  apply suffixClosed pre word
  apply sound
  exact (accepts_after_prefix step condition start pre word).mpr (reaches.symm ▸ accepted)

end ATLstarPast.MonitorAcceptance






