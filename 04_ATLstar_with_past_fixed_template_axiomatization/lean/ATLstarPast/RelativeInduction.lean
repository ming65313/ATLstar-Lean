import ATLstarPast.StrategicInduction
import ATLstarPast.CompletenessReduction

/-! Relativize the strategic fixed-point derivations to a state guard.
The guard may be the invariant imposed in a single canonical construction. -/
namespace ATLstarPast.RelativeInduction
open Expr Calculus BooleanReasoning OneStep StrategicInduction
open LinearCompleteness
variable {n : Nat}
local notation "F" => Formula n

private theorem compose {a b c : F} (ab : Proves (imp a b)) (bc : Proves (imp b c)) :
    Proves (imp a c) := fromTwo ab bc (by simp <;> grind)

private theorem atNext (f : F) : Proves (imp (always f) (nextTime f)) := by
  have rule : Proves (imp (always f) (conj f (conj (nextTime f) (nextTime (always f))))) :=
    TemporalDerivations.inferFuture ⟨4, by simp [futureRules]⟩ [f] (by simp [futureRules, zeroPremise])
  exact fromOne rule (by simp <;> grind)

private theorem atNextAlways (f : F) : Proves (imp (always f) (nextTime (always f))) := by
  have rule : Proves (imp (always f) (conj f (conj (nextTime f) (nextTime (always f))))) :=
    TemporalDerivations.inferFuture ⟨4, by simp [futureRules]⟩ [f] (by simp [futureRules, zeroPremise])
  exact fromOne rule (by simp <;> grind)

private theorem allNext (f : F) : Proves (imp (allPaths (nextTime f)) (nextTime (allPaths f))) := by
  let rule : Rule n := zeroPremise (imp (allPaths (nextTime (.atom (.path 0))))
    (nextTime (allPaths (.atom (.path 0)))))
  have member : rule ∈ rules n := by simp [rule, rules, pathRules]
  exact Derivable.infer rule member noStateHoles (pathImage [f]) (by simp [rule, zeroPremise])

private theorem stateAll (a : Formula.State n) : Proves (imp a.val (allPaths a.val)) := by
  let rule : Rule n := zeroPremise (imp (.atom (.state 0)) (allPaths (.atom (.state 0))))
  have member : rule ∈ rules n := by simp [rules, pathRules, rule]
  exact Derivable.infer rule member (fun _ => a) (pathImage []) (by simp [rule, zeroPremise])

/-- The entire invariant persists along every continuation, also at
arbitrary history positions. This is a derivation, not a semantic hypothesis. -/
theorem global_guard (f : F) :
    Proves (imp (allPaths (always f)) (allPaths (always (allPaths (always f))))) := by
  let guard : Formula.State n := ⟨allPaths (always f), rfl⟩
  have one : Proves (imp guard.val (nextTime guard.val)) :=
    compose (mapCan 0 (atNextAlways f)) (allNext (always f))
  have all : Proves (imp guard.val (allPaths (nextTime guard.val))) :=
    compose (stateAll guard) (mapCan 0 one)
  exact invariant .direct 0 guard all

/-- An outer state guard can supply a path hypothesis on every outcome
of the selected coalition strategy. -/
theorem under_all (c : Coalition n) {B d p q : F}
    (provides : Proves (imp B (allPaths d)))
    (law : Proves (imp (conj d p) q)) :
    Proves (imp B (imp (can c p) (can c q))) := by
  let available : Formula.State n := ⟨allPaths d, rfl⟩
  have make : Proves (imp (conj available.val p) q) := by
    apply fromTwo (pathCurrent d) law
    change ∀ v, eval v (imp (allPaths d) d) → eval v (imp (conj d p) q) →
      eval v (imp (conj (allPaths d) p) q)
    simp
    grind
  have absorb := extractState c available p
  have push := mapCan c make
  apply consequence [
    imp B (allPaths d),
    iffF (can c (conj (allPaths d) p)) (conj (allPaths d) (can c p)),
    imp (can c (conj (allPaths d) p)) (can c q)]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact provides
    · exact absorb
    · exact push
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, eval_imp, eval_iffF, eval_conj]
    grind

variable (guard : Formula.State n)

theorem next (persistent : Proves (imp guard.val (allPaths (always guard.val)))) (c : Coalition n) {a b : F}
    (within : Proves (imp guard.val (imp a b))) :
    Proves (imp guard.val (imp (step c a) (step c b))) := by
  have before : Proves (imp (conj guard.val a) b) := fromOne within (by simp <;> grind)
  have after := compose (TemporalDerivations.nextConj guard.val a) (TemporalDerivations.mapX before)
  exact under_all c (compose persistent (mapCan 0 (atNext guard.val))) after

private theorem both_at_hit (a b : Formula.State n) :
    Proves (imp (conj (always a.val) (eventually b.val)) (eventually (conj a.val b.val))) := by
  let x : F := .atom 0
  let y : F := .atom 1
  let proofX : Linear (always x) := .neg (.untilCase (.neg .bot) (.neg (.atom 0)))
  let proofY : Linear (eventually y) := .untilCase (.neg .bot) (.atom 1)
  let proofHit : Linear (eventually (conj x y)) := .untilCase (.neg .bot) (.conj (.atom 0) (.atom 1))
  have plain : Proves (imp (conj (always x) (eventually y)) (eventually (conj x y))) := by
    apply LinearCompleteness.complete.{0} (.neg (.conj (.conj proofX proofY) (.neg proofHit)))
    intro game word k
    apply (Game.holds_imp (game := game)).mpr
    intro h
    obtain ⟨j, hj, hit⟩ := (Game.holds_eventually (game := game)).mp h.2
    exact (Game.holds_eventually (game := game)).mpr
      ⟨j, hj, (Game.holds_always (game := game)).mp h.1 j hj, hit⟩
  exact Derivable.uniformSubstitution _ (fun i => if i = 0 then a else b) plain

theorem eventually (persistent : Proves (imp guard.val (allPaths (always guard.val)))) (c : Coalition n) (a b : Formula.State n)
    (within : Proves (imp guard.val (imp a.val b.val))) :
    Proves (imp guard.val (imp (can c (Expr.eventually a.val)) (can c (Expr.eventually b.val)))) := by
  have atHit : Proves (imp (conj guard.val a.val) b.val) := fromOne within (by simp <;> grind)
  exact under_all c persistent (compose (both_at_hit guard a) (mapEventually atHit))

private def outsideOr (b z : Formula.State n) : Formula.State n :=
  ⟨disj (neg b.val) z.val, by
    change (b.val.isState && z.val.isState) = true
    simp [b.property, z.property]⟩

private def stateAnd (a b : Formula.State n) : Formula.State n :=
  ⟨conj a.val b.val, Bool.and_eq_true_iff.mpr ⟨a.property, b.property⟩⟩

private def hitAndReturn (c : Coalition n) (b z : Formula.State n) : Formula.State n :=
  stateAnd b ⟨step c z.val, rfl⟩

/-- Conditional least-point induction inside a provably persistent guard. -/
theorem guarded_reach (persistent : Proves (imp guard.val (allPaths (always guard.val)))) (c : Coalition n) (b z : Formula.State n)
    (closure : Proves (imp guard.val (imp (disj b.val (step c z.val)) z.val))) :
    Proves (imp guard.val (imp (can c (Expr.eventually b.val)) z.val)) := by
  let carrier := outsideOr guard z
  have restr : Proves (imp guard.val (imp carrier.val z.val)) :=
    tautology _ (by simp [carrier, outsideOr] <;> grind)
  have restrictStep := next guard persistent c restr
  have closed : Proves (imp (disj b.val (step c carrier.val)) carrier.val) := by
    apply fromTwo closure restrictStep
    simp [carrier, outsideOr]
    grind
  exact fromTwo (reachability c b carrier closed) restr (by simp <;> grind)

/-- One outer Büchi elimination step within the guard. -/
theorem guarded_repeated_reaches (persistent : Proves (imp guard.val (allPaths (always guard.val)))) (c : Coalition n) (b z : Formula.State n)
    (within : Proves (imp guard.val (imp (can c (always (Expr.eventually b.val))) z.val))) :
    Proves (imp guard.val (imp (can c (always (Expr.eventually b.val)))
      (can c (Expr.eventually (hitAndReturn c b z).val)))) := by
  let carrier := outsideOr guard z
  have absolute : Proves (imp (can c (always (Expr.eventually b.val))) carrier.val) :=
    fromOne within (by simp [carrier, outsideOr] <;> grind)
  have restr : Proves (imp guard.val (imp carrier.val z.val)) :=
    tautology _ (by simp [carrier, outsideOr] <;> grind)
  have lower : Proves (imp guard.val (imp (hitAndReturn c b carrier).val (hitAndReturn c b z).val)) :=
    fromOne (next guard persistent c restr) (by simp [hitAndReturn, stateAnd] <;> grind)
  exact fromTwo (repeated_reaches c b carrier absolute)
    (eventually guard persistent c (hitAndReturn c b carrier) (hitAndReturn c b z) lower) (by simp [hitAndReturn, stateAnd] <;> grind)

/-- Conditional greatest-point induction within the same guard. -/
theorem guarded_repeated_visits (persistent : Proves (imp guard.val (allPaths (always guard.val)))) (c : Coalition n) (b z : Formula.State n)
    (within : Proves (imp guard.val (imp z.val (can c (Expr.eventually (hitAndReturn c b z).val))))) :
    Proves (imp guard.val (imp z.val (can c (always (Expr.eventually b.val))))) := by
  let carrier := stateAnd guard z
  have widen : Proves (imp guard.val (imp z.val carrier.val)) :=
    tautology _ (by simp [carrier, stateAnd]; exact fun _ hg hz => ⟨hg, hz⟩)
  have stretch : Proves (imp guard.val (imp (hitAndReturn c b z).val (hitAndReturn c b carrier).val)) :=
    fromOne (next guard persistent c widen) (by simp [hitAndReturn, stateAnd] <;> grind)
  have turn := eventually guard persistent c (hitAndReturn c b z) (hitAndReturn c b carrier) stretch
  have absolute : Proves (imp carrier.val (can c (Expr.eventually (hitAndReturn c b carrier).val))) :=
    fromTwo within turn (by simp [carrier, stateAnd] <;> grind)
  exact fromOne (repeated_visits c b carrier absolute) (by simp [carrier, stateAnd] <;> grind)

end ATLstarPast.RelativeInduction



