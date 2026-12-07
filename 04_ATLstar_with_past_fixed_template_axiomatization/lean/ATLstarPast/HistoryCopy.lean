import ATLstarPast.LinearWords
import ATLstarPast.GamePaths

/-! A closed copy of a concurrent game preserves its strategies when attached
to a new prefix with the same propositional observations. -/
namespace ATLstarPast
universe u
variable {n : Nat}

structure Game.Copy (g h : Game.{u} n) where
  encode : g.State → h.State
  decode : h.State → g.State
  retr : ∀ s, decode (encode s) = s
  up : ∀ s i, g.Action s i → h.Action (encode s) i
  down : ∀ s i, h.Action (encode s) i → g.Action s i
  down_up : ∀ s i a, down s i (up s i a) = a
  up_down : ∀ s i a, up s i (down s i a) = a
  step : ∀ s (joint : g.Joint s),
    h.outcome (encode s) (fun i => up s i (joint i)) = encode (g.outcome s joint)
  atom : ∀ s p, h.value p (encode s) ↔ g.value p s

namespace Game.Copy
open Expr LinearWords LinearCompleteness
variable {g h : Game.{u} n} (copy : g.Copy h)

def lower (strategy : h.Strategy) : g.Strategy :=
  fun prior s i => copy.down s i (strategy (prior.map copy.encode) (copy.encode s) i)

noncomputable def raise (strategy : g.Strategy) : h.Strategy := by
  classical
  exact fun prior s =>
    if atCopy : copy.encode (copy.decode s) = s then
      atCopy ▸ (fun i => copy.up (copy.decode s) i (strategy (prior.map copy.decode) (copy.decode s) i))
    else h.defaultStrategy prior s

theorem lower_at (strategy : h.Strategy) (prior : List g.State) (s : g.State) (i : Fin n) :
    copy.lower strategy prior s i = copy.down s i (strategy (prior.map copy.encode) (copy.encode s) i) := rfl

theorem raise_at (strategy : g.Strategy) (prior : List h.State) (s : g.State) :
    copy.raise strategy prior (copy.encode s) =
      fun i => copy.up s i (strategy (prior.map copy.decode) s i) := by
  unfold raise
  split
  · rename_i inside
    have transport (t : g.State) (same : t = s) (inside : copy.encode t = copy.encode s) :
        (inside ▸ (fun i => copy.up t i (strategy (prior.map copy.decode) t i))) =
          (fun i => copy.up s i (strategy (prior.map copy.decode) s i)) := by
      subst t
      rfl
    exact transport _ (copy.retr s) inside
  · rename_i away
    exact (away (congrArg copy.encode (copy.retr s))).elim

theorem step_down (s : g.State) (joint : h.Joint (copy.encode s)) :
    h.outcome (copy.encode s) joint = copy.encode (g.outcome s (fun i => copy.down s i (joint i))) := by
  rw [← copy.step s (fun i => copy.down s i (joint i))]
  simp [copy.up_down]

/-- Before the attachment point only the required atom values are compared.
From the attachment point onwards the state paths are identical under the copy. -/
def Related (ids : List Nat) (cut : Nat) (w : g.Path) (v : h.Path) : Prop :=
  (∀ j, j < cut → ∀ p ∈ ids, g.value p (w.val j) ↔ h.value p (v.val j)) ∧
  ∀ j, cut ≤ j → v.val j = copy.encode (w.val j)

theorem observes {ids : List Nat} {cut : Nat} {w : g.Path} {v : h.Path}
    (related : copy.Related ids cut w v) (j p : Nat) (member : p ∈ ids) :
    observe g w j p ↔ observe h v j p := by
  by_cases earlier : j < cut
  · exact related.1 j earlier p member
  · change g.value p (w.val j) ↔ h.value p (v.val j)
    rw [related.2 j (by omega)]
    exact (copy.atom _ _).symm

theorem earlier_encode {w : Nat → g.State} {v : Nat → h.State} {a b : Nat}
    (aligned : ∀ j, a ≤ j → v j = copy.encode (w j)) :
    h.earlier v a b = (g.earlier w a b).map copy.encode := by
  unfold Game.earlier
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact aligned (a + i.val) (by omega)

theorem earlier_decode {w : Nat → g.State} {v : Nat → h.State} {a b : Nat}
    (aligned : ∀ j, a ≤ j → v j = copy.encode (w j)) :
    (h.earlier v a b).map copy.decode = g.earlier w a b := by
  rw [copy.earlier_encode aligned, List.map_map]
  unfold Game.earlier
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact copy.retr _

private theorem up_matches (strategy : h.Strategy) (prior : List g.State)
    (largePrior : List h.State) (aligned : largePrior = prior.map copy.encode)
    (s : g.State) (joint : g.Joint s) (c : Coalition n)
    (agrees : ∀ i, c.getLsbD i.val = true → joint i = copy.lower strategy prior s i) :
    ∀ i, c.getLsbD i.val = true →
      copy.up s i (joint i) = strategy largePrior (copy.encode s) i := by
  intro i member
  rw [agrees i member, copy.lower_at, copy.up_down, aligned]

private theorem down_matches (strategy : g.Strategy) (prior : List g.State)
    (largePrior : List h.State) (aligned : largePrior.map copy.decode = prior)
    (s : g.State) (joint : h.Joint (copy.encode s)) (c : Coalition n)
    (agrees : ∀ i, c.getLsbD i.val = true → joint i = copy.raise strategy largePrior (copy.encode s) i) :
    ∀ i, c.getLsbD i.val = true →
      copy.down s i (joint i) = strategy prior s i := by
  intro i member
  rw [agrees i member, copy.raise_at, copy.down_up, aligned]

theorem outgoing {ids : List Nat} {cut k : Nat} {w : g.Path} {v : h.Path}
    (related : copy.Related ids cut w v) (later : cut ≤ k) (c : Coalition n)
    (strategy : h.Strategy) {out : g.Path} (good : g.Outcome w k c (copy.lower strategy) out) :
    ∃ result, h.Outcome v k c strategy result ∧ copy.Related ids cut out result := by
  let trace (j : Nat) := if j < k then v.val j else copy.encode (out.val j)
  have before (j) (hj : j ≤ k) : trace j = v.val j := by
    by_cases earlier : j < k
    · simp [trace, earlier]
    · have eq : j = k := by omega
      subst j
      simp only [trace, Nat.lt_irrefl, ite_false]
      rw [good.1 k (Nat.le_refl _), related.2 k later]
  have after (j) (hj : k ≤ j) : trace j = copy.encode (out.val j) :=
    ite_eq_right (by omega)
  have steps (j) (hj : k ≤ j) :
      ∃ move : h.Joint (trace j),
        (∀ i, c.getLsbD i.val = true → move i = strategy (h.earlier trace k j) (trace j) i) ∧
        h.outcome (trace j) move = trace (j + 1) := by
    obtain ⟨joint, agrees, edge⟩ := good.2 j hj
    have history := copy.earlier_encode (a := k) (b := j) after
    rw [after j hj, after (j + 1) (by omega)]
    refine ⟨fun i => copy.up _ i (joint i), copy.up_matches strategy _ _ history _ joint c agrees, ?_⟩
    rw [copy.step, edge]
  let result : h.Path := ⟨trace, fun j => by
    by_cases early : j < k
    · change h.Successor (trace j) (trace (j + 1))
      rw [before j (by omega), before (j + 1) (by omega)]
      exact v.property j
    · obtain ⟨move, _, edge⟩ := steps j (by omega)
      exact ⟨move, edge⟩⟩
  refine ⟨result, ⟨before, steps⟩, ?_, ?_⟩
  · intro j early p mem
    change g.value p (out.val j) ↔ h.value p (trace j)
    rw [good.1 j (by omega), before j (by omega)]
    exact related.1 j early p mem
  · intro j bound
    by_cases early : j < k
    · rw [show result.val j = trace j from rfl, before j (by omega), related.2 j bound, good.1 j (by omega)]
    · exact after j (by omega)

theorem incoming {ids : List Nat} {cut k : Nat} {w : g.Path} {v : h.Path}
    (related : copy.Related ids cut w v) (later : cut ≤ k) (c : Coalition n)
    (strategy : g.Strategy) {out : h.Path} (good : h.Outcome v k c (copy.raise strategy) out) :
    ∃ result, g.Outcome w k c strategy result ∧ copy.Related ids cut result out := by
  have inside : ∀ d, ∃ s, out.val (k + d) = copy.encode s := by
    intro d
    induction d with
    | zero => exact ⟨w.val k, (good.1 k (Nat.le_refl _)).trans (related.2 k later)⟩
    | succ d ih =>
      obtain ⟨s, atState⟩ := ih
      have transition := out.property (k + d)
      rw [atState] at transition
      obtain ⟨joint, edge⟩ := transition
      exact ⟨_, edge.symm.trans (copy.step_down s joint)⟩
  have stable (j) (hj : k ≤ j) : out.val j = copy.encode (copy.decode (out.val j)) := by
    obtain ⟨s, atState⟩ := inside (j - k)
    rw [show k + (j - k) = j by omega] at atState
    rw [atState, copy.retr]
  let trace (j : Nat) := if j < k then w.val j else copy.decode (out.val j)
  have before (j) (hj : j ≤ k) : trace j = w.val j := by
    by_cases earlier : j < k
    · simp [trace, earlier]
    · have eq : j = k := by omega
      subst j
      simp only [trace, Nat.lt_irrefl, ite_false]
      rw [good.1 k (Nat.le_refl _), related.2 k later, copy.retr]
  have after (j) (hj : k ≤ j) : out.val j = copy.encode (trace j) := by
    simpa [trace, show ¬ j < k by omega] using stable j hj
  have steps (j) (hj : k ≤ j) :
      ∃ move : g.Joint (trace j),
        (∀ i, c.getLsbD i.val = true → move i = strategy (g.earlier trace k j) (trace j) i) ∧
        g.outcome (trace j) move = trace (j + 1) := by
    have atStep := good.2 j hj
    have history := copy.earlier_decode (a := k) (b := j) after
    rw [after j hj, after (j + 1) (by omega)] at atStep
    obtain ⟨joint, agrees, edge⟩ := atStep
    refine ⟨fun i => copy.down _ i (joint i), copy.down_matches strategy _ _ history _ joint c agrees, ?_⟩
    rw [copy.step_down] at edge
    simpa only [copy.retr] using congrArg copy.decode edge
  let result : g.Path := ⟨trace, fun j => by
    by_cases early : j < k
    · change g.Successor (trace j) (trace (j + 1))
      rw [before j (by omega), before (j + 1) (by omega)]
      exact w.property j
    · obtain ⟨move, _, edge⟩ := steps j (by omega)
      exact ⟨move, edge⟩⟩
  refine ⟨result, ⟨before, steps⟩, ?_, ?_⟩
  · intro j early p mem
    change g.value p (trace j) ↔ h.value p (out.val j)
    rw [before j (by omega), good.1 j (by omega)]
    exact related.1 j early p mem
  · intro j bound
    by_cases early : j < k
    · rw [show result.val j = trace j from rfl, before j (by omega), good.1 j (by omega), related.2 j bound]
    · exact after j (by omega)

/-- Strategy operators may appear in a path goal at the current or a later
position. A linear subgoal may use both past operators freely. -/
inductive FutureStrategic : Formula n → Prop where
  | linear {a} : Linear a → FutureStrategic a
  | neg {a} : FutureStrategic a → FutureStrategic (neg a)
  | conj {a b} : FutureStrategic a → FutureStrategic b → FutureStrategic (conj a b)
  | next {a} : FutureStrategic a → FutureStrategic (nextTime a)
  | untilCase {a b} : FutureStrategic a → FutureStrategic b → FutureStrategic (untilF a b)
  | strategic (c : Coalition n) {a} : FutureStrategic a → FutureStrategic (can c a)

theorem preserves {ids : List Nat} {cut k : Nat} {w : g.Path} {v : h.Path}
    {a : Formula n} (shape : FutureStrategic a) (covered : ∀ p ∈ atoms a, p ∈ ids)
    (related : copy.Related ids cut w v) (later : cut ≤ k) :
    g.Holds a w k ↔ h.Holds a v k := by
  induction shape generalizing k w v with
  | linear linear =>
    exact (observe_correct g w linear k).symm.trans
      ((congruent linear (fun t p mem => copy.observes related t p (covered p mem)) k).trans
        (observe_correct h v linear k))
  | neg _ ih => exact not_congr (ih covered related later)
  | conj _ _ ia ib =>
    exact and_congr (ia (fun p mem => covered p (List.mem_append_left _ mem)) related later)
      (ib (fun p mem => covered p (List.mem_append_right _ mem)) related later)
  | next _ ih => exact ih covered related (Nat.le_trans later (Nat.le_succ _))
  | untilCase _ _ ia ib =>
    have ah (t) (le : k ≤ t) := ia (fun p mem => covered p (List.mem_append_left _ mem))
      related (Nat.le_trans later le)
    have bh (t) (le : k ≤ t) := ib (fun p mem => covered p (List.mem_append_right _ mem))
      related (Nat.le_trans later le)
    constructor
    · rintro ⟨t, le, yes, prior⟩
      exact ⟨t, le, (bh t le).mp yes, fun j hj ht => (ah j hj).mp (prior j hj ht)⟩
    · rintro ⟨t, le, yes, prior⟩
      exact ⟨t, le, (bh t le).mpr yes, fun j hj ht => (ah j hj).mpr (prior j hj ht)⟩
  | strategic c _ ih =>
    constructor
    · rintro ⟨strategy, wins⟩
      refine ⟨copy.raise strategy, fun result good => ?_⟩
      obtain ⟨out, legal, matched⟩ := copy.incoming related later c strategy good
      exact (ih covered matched later).mp (wins out legal)
    · rintro ⟨strategy, wins⟩
      refine ⟨copy.lower strategy, fun result good => ?_⟩
      obtain ⟨out, legal, matched⟩ := copy.outgoing related later c strategy good
      exact (ih covered matched later).mpr (wins out legal)

end Game.Copy
end ATLstarPast
