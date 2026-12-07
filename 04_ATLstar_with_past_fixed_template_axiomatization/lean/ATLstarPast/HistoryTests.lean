import ATLstarPast.CanonicalStrategy

/-! State representatives for tests using only Boolean connectives and the
two past operators outside their state-formula leaves. -/
namespace ATLstarPast.HistoryTests
open Expr Calculus BooleanReasoning TemporalDerivations
variable {n : Nat}
local notation "F" => Formula n

inductive Test (n : Nat) where
  | leaf (f : Formula.State n)
  | negative (a : Test n)
  | both (a b : Test n)
  | yesterday (a : Test n)
  | since (a b : Test n)

def Test.path : Test n → F
  | .leaf f => f.val
  | .negative a => neg a.path
  | .both a b => conj a.path b.path
  | .yesterday a => previous a.path
  | .since a b => Expr.since a.path b.path

def Test.state : Test n → Formula.State n
  | .leaf f => f
  | .negative a => ⟨neg a.state.val, a.state.property⟩
  | .both a b => ⟨conj a.state.val b.state.val, Bool.and_eq_true_iff.mpr ⟨a.state.property, b.state.property⟩⟩
  | .yesterday a => ⟨allPaths (previous a.state.val), rfl⟩
  | .since a b => ⟨allPaths (Expr.since a.state.val b.state.val), rfl⟩

private theorem trans {a b c : F} (left : Proves (iffF a b)) (right : Proves (iffF b c)) :
    Proves (iffF a c) := fromTwo left right (fun _ p q =>
  (eval_iffF ..).mpr (((eval_iffF ..).mp p).trans ((eval_iffF ..).mp q)))

private theorem symm {a b : F} (h : Proves (iffF a b)) : Proves (iffF b a) :=
  fromOne h (fun _ proof => (eval_iffF ..).mpr ((eval_iffF ..).mp proof).symm)

private theorem yesterday_congr {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (previous a) (previous b)) := by
  have forward : Proves (imp a b) := fromOne h (fun _ p => (eval_imp ..).mpr ((eval_iffF ..).mp p).mp)
  have backward : Proves (imp b a) := fromOne h (fun _ p => (eval_imp ..).mpr ((eval_iffF ..).mp p).mpr)
  exact fromTwo (mapY forward) (mapY backward) (by simp; grind)

private theorem since_congr {a b c d : F} (left : Proves (iffF a b)) (right : Proves (iffF c d)) :
    Proves (iffF (since a c) (since b d)) := by
  apply inferPast ⟨11, by simp [pastRules]⟩ [a, b, c, d]
  intro premise mem
  change premise ∈ [_, _] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact left
  · exact right

private theorem yesterday_state (a : Formula.State n) :
    Proves (iffF (allPaths (previous a.val)) (previous a.val)) := by
  let x : Template n := .atom (.state 0)
  let r := zeroPremise (iffF (allPaths (previous x)) (previous x))
  have member : r ∈ rules n := by simp [rules, pathRules, r, x]
  exact Derivable.infer _ member (fun _ => a) (pathImage []) (by simp [r, zeroPremise])

private theorem since_state (a b : Formula.State n) :
    Proves (iffF (allPaths (since a.val b.val)) (since a.val b.val)) := by
  let x : Template n := .atom (.state 0)
  let y : Template n := .atom (.state 1)
  let r := zeroPremise (iffF (allPaths (since x y)) (since x y))
  have member : r ∈ rules n := by simp [rules, pathRules, r, x, y]
  exact Derivable.infer _ member (fun i => if i = 0 then a else b) (pathImage []) (by simp [r, zeroPremise])

/-- Any such history test can occupy a state hole after a derivable rewrite. -/
theorem Test.equivalent (t : Test n) : Proves (iffF t.path t.state.val) := by
  induction t with
  | leaf f =>
    exact tautology _ (by simp [Test.path, Test.state])
  | negative a ih =>
    exact fromOne ih (fun _ v =>
      (eval_iffF ..).mpr (not_congr ((eval_iffF ..).mp v)))
  | both a b ia ib =>
    exact fromTwo ia ib (fun _ left right =>
      (eval_iffF ..).mpr (and_congr ((eval_iffF ..).mp left) ((eval_iffF ..).mp right)))
  | yesterday a ih =>
    exact trans (yesterday_congr ih) (symm (yesterday_state a.state))
  | since a b ia ib =>
    exact trans (since_congr ia ib) (symm (since_state a.state b.state))

end ATLstarPast.HistoryTests

