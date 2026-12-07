import ATLstarPast.OneStep
import ATLstarPast.CanonicalTypes

/-! Derived laws used when several existential path requirements must
share the same actual past. -/
namespace ATLstarPast.PathChoice
open Expr Calculus BooleanReasoning TemporalDerivations CanonicalTypes
variable {n : Nat}
local notation "F" => Formula n

theorem mapSome {a b : F} (h : Proves (imp a b)) : Proves (imp (somePath a) (somePath b)) :=
  OneStep.mapOp .dual 0 h

theorem extractSome (s : Formula.State n) (a : F) :
    Proves (iffF (somePath (conj s.val a)) (conj s.val (somePath a))) :=
  OneStep.extractStateOp .dual 0 s a

theorem someTop : Proves (somePath (top : F)) :=
  OneStep.denies 0 (f := (neg top : F)) (tautology _ (by simp))

theorem someBot : Proves (neg (somePath (bot : F))) := by
  have h : Proves (allPaths (top : F)) := OneStep.canTop 0
  exact fromOne h (by simp [somePath, top])

theorem someState (s : Formula.State n) : Proves (iffF (somePath s.val) s.val) := by
  have both : Proves (iffF (somePath (conj s.val top)) (somePath s.val)) :=
    fromTwo (mapSome (tautology (imp (conj s.val top) s.val) (by simp)))
      (mapSome (tautology (imp s.val (conj s.val top)) (by simp))) (by simp <;> grind)
  have step : Proves (iffF (somePath (conj s.val top)) s.val) :=
    fromTwo (extractSome s top) someTop (by simp <;> grind)
  exact fromTwo both step (by simp <;> grind)

theorem someOr (a b : F) : Proves (imp (somePath (disj a b)) (disj (somePath a) (somePath b))) := by
  have both : Proves (imp (conj (allPaths (neg a)) (allPaths (neg b))) (allPaths (conj (neg a) (neg b)))) :=
    by simpa [allPaths] using OneStep.mergeCan 0 0 (by simp) (neg a) (neg b)
  have deny : Proves (imp (allPaths (conj (neg a) (neg b))) (allPaths (neg (disj a b)))) :=
    OneStep.mapCan 0 (tautology _ (by simp <;> grind))
  exact fromTwo both deny (by simp [somePath]; grind)

theorem previousBot : Proves (neg (previous (bot : F))) := by
  have push := mapY (tautology (imp (bot : F) (neg top)) (by simp))
  exact fromTwo push (previousNot (top : F)) (by simp <;> grind)

private theorem previousK (a b : F) :
    Proves (imp (previous (imp a b)) (imp (previous a) (previous b))) :=
  inferPast ⟨0, by simp [pastRules]⟩ [a,b] (by simp [pastRules, zeroPremise])

theorem previousBoth (a b : F) :
    Proves (imp (conj (previous a) (previous b)) (previous (conj a b))) := by
  have lift := mapY (Propositional.Axiom.both a b).proves
  have transit : Proves (imp (previous a) (imp (previous b) (previous (conj a b)))) :=
    fromTwo lift (previousK b (conj a b)) (by simp <;> grind)
  exact fromOne transit (by simp <;> grind)

theorem previousOr (a b : F) :
    Proves (imp (previous (disj a b)) (disj (previous a) (previous b))) := by
  have deny : Proves (imp (conj (previous (neg a)) (previous (neg b))) (previous (neg (disj a b)))) :=
    fromTwo (previousBoth (neg a) (neg b))
      (mapY (tautology (imp (conj (neg a) (neg b)) (neg (disj a b))) (by simp)) ) (by simp <;> grind)
  let rules := [imp (previous (disj a b)) (previous top),
    iffF (previous (neg a)) (conj (previous top) (neg (previous a))),
    iffF (previous (neg b)) (conj (previous top) (neg (previous b))),
    iffF (previous (neg (disj a b))) (conj (previous top) (neg (previous (disj a b)))),
    imp (conj (previous (neg a)) (previous (neg b))) (previous (neg (disj a b)))]
  apply consequence rules
  · intro f mem
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact previousTop _
    · exact previousNot _
    · exact previousNot _
    · exact previousNot _
    · exact deny
  · simp [rules]
    grind

theorem orList_map (op : F → F) (falseLaw : Proves (neg (op bot)))
    (orLaw : ∀ a b, Proves (imp (op (disj a b)) (disj (op a) (op b))))
    (fs : List F) :
    Proves (imp (op (orList fs)) (orList (fs.map op))) := by
  induction fs with
  | nil => exact fromOne falseLaw (by simp [orList])
  | cons a fs ih =>
    cases fs with
    | nil => exact tautology _ (by simp [orList])
    | cons b bs =>
      have step := orLaw a (orList (b :: bs))
      change Proves (imp (op (disj a (orList (b :: bs)))) (disj (op a) (orList ((b :: bs).map op))))
      exact fromTwo step ih (by simp only [eval_imp, eval_disj]; grind)

theorem someCases (fs : List F) {f : F} (covers : Proves (imp f (orList fs))) :
    Proves (imp (somePath f) (orList (fs.map somePath))) :=
  fromTwo (mapSome covers) (orList_map somePath someBot someOr fs) (by simp <;> grind)

theorem previousCover (fs : List F) :
    Proves (imp (previous top) (orList ((cubes fs).map previous))) :=
  fromTwo (mapY (fromOne (b := imp top (orList (cubes fs))) (cover fs) (by simp))) (orList_map previous previousBot previousOr (cubes fs))
    (by simp <;> grind)

theorem previousTopState : Proves (iffF (allPaths (previous (top : F))) (previous top)) := by
  let x : Template n := .atom (.state 0)
  let r := zeroPremise (iffF (allPaths (previous x)) (previous x))
  have listed : r ∈ rules n := by simp [r, rules, pathRules, x]
  exact Derivable.infer r listed (fun _ => ⟨top, rfl⟩) (pathImage []) (by simp [r, zeroPremise])

theorem somePreviousTop : Proves (iffF (somePath (previous (top : F))) (previous top)) := by
  have eq : Proves (iffF (allPaths (previous (top : F))) (previous top)) := previousTopState
  let mark : Formula.State n := ⟨allPaths (previous top), rfl⟩
  have lift : Proves (iffF (somePath (previous (top : F))) (somePath mark.val)) :=
    fromTwo (mapSome (fromOne (b := imp (previous top) mark.val) eq (by simp [mark] <;> grind)))
      (mapSome (fromOne (b := imp mark.val (previous top)) eq (by simp [mark] <;> grind)))
      (by simp <;> grind)
  have right : Proves (iffF (somePath mark.val) (previous (top : F))) :=
    fromTwo (someState mark) eq (by simp [mark] <;> grind)
  exact fromTwo lift right (by simp <;> grind)

theorem nextSome (a : F) : Proves (imp (nextTime (somePath a)) (somePath (nextTime a))) := by
  let p : Template n := .atom (.path 0)
  let r := zeroPremise (imp (allPaths (nextTime p)) (nextTime (allPaths p)))
  have listed : r ∈ rules n := by simp [p, r, rules, pathRules]
  have ax : Proves (imp (allPaths (nextTime (neg a))) (nextTime (allPaths (neg a)))) :=
    Derivable.infer r listed noStateHoles (pathImage [neg a]) (by simp [r, zeroPremise])
  have h : Proves (imp (allPaths (neg (nextTime a))) (nextTime (allPaths (neg a)))) :=
    fromTwo (OneStep.mapCan 0 (fromOne (b := imp (neg (nextTime a)) (nextTime (neg a))) (nextNot a) (by simp <;> grind))) ax (by simp [allPaths] <;> grind)
  exact fromTwo h (nextNot (allPaths (neg a))) (by simp [somePath]; grind)

/-- An existential continuation that witnesses a yesterday requirement
gives an existential witness at the preceding history. -/
theorem somePrevious (a : F) : Proves (imp (somePath (previous a)) (previous (somePath a))) := by
  have lift : Proves (imp (nextTime (somePath (previous a))) (somePath a)) :=
    fromTwo (nextSome (previous a))
      (mapSome (fromOne (b := imp (nextTime (previous a)) a) (nextPrevious a) (by simp <;> grind))) (by simp <;> grind)
  have start : Proves (imp (somePath (previous a)) (previous top)) :=
    fromTwo (mapSome (previousTop a)) somePreviousTop (by simp <;> grind)
  have step : Proves (imp (conj (previous top) (somePath (previous a))) (previous (somePath a))) :=
    fromTwo (mapY lift) (previousNext (somePath (previous a))) (by simp <;> grind)
  exact fromTwo step start (by simp <;> grind)

theorem edge_of_some_previous {earlier target : F} {base : F}
    (consistent : Consistent (conj base (somePath (conj target (previous earlier))))) :
    Edge earlier target := by
  intro notEdge
  have before : Proves (imp (previous earlier) (previous (neg (nextTime target)))) :=
    mapY (fromOne notEdge (by simp <;> grind))
  have deny : Proves (imp (conj target (previous earlier)) bot) :=
    have no : Proves (imp (previous earlier) (neg (previous (nextTime target)))) :=
      fromTwo before (previousNot (nextTime target)) (by simp <;> grind)
    have guard : Proves (imp (conj target (previous earlier)) (previous (nextTime target))) :=
      fromTwo (previousTop earlier) (previousNext target) (by simp <;> grind)
    fromTwo no guard (by simp <;> grind)
  exact consistent (fromTwo (mapSome deny) someBot (by simp <;> grind))


/-- Choosing a continuation cannot revise the previous value of a state
formula. The implication is derivable even when that formula is strategic. -/
theorem somePreviousState (s : Formula.State n) :
    Proves (imp (somePath (previous s.val)) (previous s.val)) := by
  have remove : Proves (imp (somePath s.val) s.val) := fromOne (someState s) (by simp <;> grind)
  exact fromTwo (somePrevious s.val) (mapY remove) (by simp <;> grind)

/-- Separate consistency of yesterday requirements cannot stand in for
consistency of the conjunction of their existential closures. -/
theorem previousConflict (s : Formula.State n) :
    Proves (neg (conj (somePath (previous s.val)) (somePath (previous (neg s.val))))) := by
  have positive := somePreviousState s
  have negative := somePreviousState ⟨neg s.val, s.property⟩
  have incompatible : Proves (neg (conj (previous s.val) (previous (neg s.val)))) :=
    fromOne (previousNot s.val) (by simp <;> grind)
  have push : Proves (imp (conj (somePath (previous s.val)) (somePath (previous (neg s.val))))
      (conj (previous s.val) (previous (neg s.val)))) :=
    fromTwo positive negative (fun env first second =>
      (eval_imp ..).mpr (fun both => ⟨(eval_imp ..).mp first both.1, (eval_imp ..).mp second both.2⟩))
  exact fromTwo push incompatible (by simp <;> grind)

end ATLstarPast.PathChoice
