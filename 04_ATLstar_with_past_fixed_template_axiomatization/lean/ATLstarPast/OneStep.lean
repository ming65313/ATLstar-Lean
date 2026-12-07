import ATLstarPast.TemporalDerivations

/-! Derived one-step rules, each unfolded into the actual fixed templates. -/
namespace ATLstarPast.OneStep
open Expr Calculus BooleanReasoning TemporalDerivations
variable {n : Nat}
local notation "F" => Formula n

def step (c : Coalition n) (a : F) : F := can c (nextTime a)

private theorem insert_coalition {c : Coalition n} {r : Rule n}
    (member : r ∈ coalitionRules c) : r ∈ rules n := by
  simp only [rules, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, mem_coalitions c, member⟩))

/-- Monotonicity and extraction of a state condition for either polarity. -/
theorem mapOp (pol : Polarity) (c : Coalition n) {a b : F} (h : Proves (imp a b)) :
    Proves (imp (op pol c a) (op pol c b)) := by
  let r : Rule n := ⟨[imp (.atom (.path 0)) (.atom (.path 1))],
    imp (op pol c (.atom (.path 0))) (op pol c (.atom (.path 1)))⟩
  have present : r ∈ coalitionRules c := by
    cases pol <;> simp [coalitionRules, normalRules, r]
  have premises : ∀ f ∈ r.premises, Proves (Template.instantiate noStateHoles (pathImage [a, b]) f) := by
    intro f hf
    have eq : f = imp (.atom (.path 0)) (.atom (.path 1)) := by simpa [r] using hf
    subst f
    exact h
  have raw := Derivable.infer r (insert_coalition present) noStateHoles (pathImage [a, b]) premises
  cases pol <;> exact raw

theorem extractStateOp (pol : Polarity) (c : Coalition n) (a : Formula.State n) (f : F) :
    Proves (iffF (op pol c (conj a.val f)) (conj a.val (op pol c f))) := by
  let r := zeroPremise
    (iffF (op pol c (conj (.atom (.state 0)) (.atom (.path 0))))
      (conj (.atom (.state 0)) (op pol c (.atom (.path 0)))))
  have present : r ∈ coalitionRules c := by
    cases pol <;> simp [coalitionRules, normalRules, r]
  have raw := Derivable.infer r (insert_coalition present) (fun _ => a) (pathImage [f])
    (by simp [r, zeroPremise])
  cases pol <;> exact raw

theorem mapCan (c : Coalition n) {a b : F} (h : Proves (imp a b)) :
    Proves (imp (can c a) (can c b)) := mapOp .direct c h

theorem mapStep (c : Coalition n) {a b : F} (h : Proves (imp a b)) :
    Proves (imp (step c a) (step c b)) := mapCan c (mapX h)

theorem canTop (c : Coalition n) : Proves (can c (top : F)) := by
  let r := zeroPremise (can c top)
  have member : r ∈ coalitionRules c := by simp [coalitionRules, r]
  exact Derivable.infer r (insert_coalition member) noStateHoles (pathImage []) (by simp [r, zeroPremise])

theorem live (c : Coalition n) : Proves (step c (top : F)) :=
  (canTop c).mp (mapCan c (fromOne (necX Propositional.Axiom.truth.proves) (by simp)))

theorem denies (c : Coalition n) {f : F} (no : Proves (neg f)) :
    Proves (neg (can c f)) := by
  let r := zeroPremise (neg (can c bot))
  have member : r ∈ coalitionRules c := by simp [coalitionRules, r]
  have noBot : Proves (neg (can c (bot : F))) :=
    Derivable.infer r (insert_coalition member) noStateHoles (pathImage []) (by simp [r, zeroPremise])
  exact fromTwo (mapCan c (fromOne (b := imp f bot) no (by simp))) noBot (by simp; grind)

theorem safe (c : Coalition n) : Proves (neg (step c (bot : F))) :=
  denies c nextFalse

theorem mergeCan (c e : Coalition n) (disjoint : c &&& e = 0) (a b : F) :
    Proves (imp (conj (can c a) (can e b)) (can (c ||| e) (conj a b))) := by
  have member : disjointRule c e ∈ rules n := by
    simp only [rules, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨c, mem_coalitions c,
      List.mem_flatMap.mpr ⟨e, mem_coalitions e, by simp [pairRules, disjoint]⟩⟩)
  exact Derivable.infer _ member noStateHoles (pathImage [a, b])
    (by simp [disjointRule, zeroPremise])

theorem mergeStep (c e : Coalition n) (disjoint : c &&& e = 0) (a b : F) :
    Proves (imp (conj (step c a) (step e b)) (step (c ||| e) (conj a b))) :=
  fromTwo (mergeCan c e disjoint (nextTime a) (nextTime b))
    (mapCan (c ||| e) (nextConj a b)) (by simp [step]; grind)

theorem grandCan (a : F) : Proves (iffF (can (Calculus.grand n) a) (somePath a)) := by
  let r := zeroPremise (iffF (can (Calculus.grand n) (.atom (.path 0))) (somePath (.atom (.path 0))))
  have member : r ∈ rules n := by simp [rules, r]
  exact Derivable.infer r member noStateHoles (pathImage [a]) (by simp [r, zeroPremise])

theorem maximal (a : F) :
    Proves (imp (neg (step 0 (neg a))) (step (Calculus.grand n) a)) := by
  have law : Proves (iffF (step (Calculus.grand n) a) (neg (can 0 (neg (nextTime a))))) :=
    grandCan (nextTime a)
  have transfer : Proves (imp (can 0 (neg (nextTime a))) (step 0 (neg a))) :=
    mapCan 0 (fromOne (nextNot a) (by simp; grind))
  exact fromTwo law transfer (by simp; grind)

/-- Take a fixed history test outside a strategic goal. -/
theorem extractState (c : Coalition n) (a : Formula.State n) (f : F) :
    Proves (iffF (can c (conj a.val f)) (conj a.val (can c f))) :=
  extractStateOp .direct c a f


/-- Collapse two successive choices for the same one-step objective. -/
theorem nextCompose (c : Coalition n) (f : F) :
    Proves (iffF (step c f) (step c (can c f))) := by
  let arg : Template n := .atom (.path 0)
  let stepTemplate := fun (x : Template n) => can c (nextTime x)
  let r := zeroPremise (iffF (stepTemplate arg) (stepTemplate (can c arg)))
  have present : r ∈ coalitionRules c := by
    simp [coalitionRules, normalRules, r, stepTemplate, op, arg]
  exact Derivable.infer r (insert_coalition present) noStateHoles (pathImage [f])
    (by simp [r, zeroPremise])

end ATLstarPast.OneStep



