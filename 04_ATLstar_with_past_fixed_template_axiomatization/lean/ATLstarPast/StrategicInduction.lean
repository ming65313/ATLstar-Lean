import ATLstarPast.OneStep
import ATLstarPast.LinearCompleteness

/-! Strategic invariance derived by instantiating the existing cyclic rule.
The invariant is supplied as a single state formula, which may describe a
finite region and may contain strategy quantifiers and past operators. -/
namespace ATLstarPast.StrategicInduction
open Expr Calculus BooleanReasoning OneStep
open LinearCompleteness
variable {n : Nat}
local notation "F" => Formula n

private def stop (a b : F) := untilF a (conj a b)
private def round (a c d : F) := untilF a (conj a (conj c (nextTime d)))
private def cycleIn (a b c d alt : F) :=
  disj (stop a b) (disj (round a c d) (conj (always a) alt))
private def cycleOut (a b c alt : F) :=
  disj (stop a b) (conj (always a) (disj (always (eventually c)) alt))

private def cycleStates (a b c d : Formula.State n) (i : Nat) : Formula.State n :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem cycle (pol : Polarity) (coal : Coalition n)
    (a b c d : Formula.State n) (alt : F)
    (initial : Proves (imp d.val a.val))
    (shift : Proves (iffF (nextTime alt) alt))
    (repeatable : Proves (imp d.val (op pol coal (cycleIn a.val b.val c.val d.val alt)))) :
    Proves (imp d.val (op pol coal (cycleOut a.val b.val c.val alt))) := by
  let rule := (progressRules n pol coal)[3]'(by simp [progressRules])
  have localMember : rule ∈ progressRules n pol coal :=
    List.getElem_mem (by simp [progressRules])
  have relevant : rule ∈ coalitionRules coal := by
    cases pol with
    | direct => simp [coalitionRules, localMember]
    | dual => simp [coalitionRules, localMember]
  have member : rule ∈ rules n := by
    simp only [rules, List.mem_append]
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨coal, mem_coalitions coal, relevant⟩))
  have premises : ∀ p ∈ rule.premises, Proves (Template.instantiate (cycleStates a b c d) (fun _ => alt) p) := by
    intro premise seen
    change premise ∈ _ :: _ :: _ :: [] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl
    · exact initial
    · exact shift
    · cases pol <;> exact repeatable
  have raw := Derivable.infer rule member (cycleStates a b c d) (fun _ => alt) premises
  cases pol <;> exact raw

private theorem linearTop : Linear (top : F) := Linear.neg Linear.bot

private theorem linearImp {a b : F} (ha : Linear a) (hb : Linear b) : Linear (imp a b) :=
  Linear.neg (Linear.conj ha (Linear.neg hb))

private theorem linearIff {a b : F} (ha : Linear a) (hb : Linear b) : Linear (iffF a b) :=
  Linear.conj (linearImp ha hb) (linearImp hb ha)

private theorem linearOr {a b : F} (ha : Linear a) (hb : Linear b) : Linear (disj a b) :=
  Linear.neg (Linear.conj (Linear.neg ha) (Linear.neg hb))

private theorem linearG {a : F} (ha : Linear a) : Linear (always a) :=
  Linear.neg (Linear.untilCase linearTop (Linear.neg ha))

private theorem linearIn {a b c d alt : F} (ha : Linear a) (hb : Linear b) (hc : Linear c)
    (hd : Linear d) (halt : Linear alt) : Linear (cycleIn a b c d alt) :=
  linearOr (Linear.untilCase ha (Linear.conj ha hb))
    (linearOr (Linear.untilCase ha (Linear.conj ha (Linear.conj hc (Linear.next hd))))
      (Linear.conj (linearG ha) halt))

private theorem linearOut {a b c alt : F} (ha : Linear a) (hb : Linear b) (hc : Linear c)
    (halt : Linear alt) : Linear (cycleOut a b c alt) :=
  linearOr (Linear.untilCase ha (Linear.conj ha hb))
    (Linear.conj (linearG ha) (linearOr (linearG (Linear.untilCase linearTop hc)) halt))

private theorem zeroShift : Proves (iffF (nextTime (bot : F)) bot) := by
  apply LinearCompleteness.complete.{0} (linearIff (.next .bot) .bot)
  intro game word k
  exact (Game.holds_iff (game := game)).mpr Iff.rfl

private theorem canBegin (z : Formula.State n) :
    Proves (imp (conj z.val (nextTime z.val)) (cycleIn z.val bot top z.val bot)) := by
  let p : F := .atom 0
  have plain : Proves (imp (conj p (nextTime p)) (cycleIn p bot top p bot)) := by
    apply LinearCompleteness.complete.{0} (linearImp (Linear.conj (.atom 0) (.next (.atom 0)))
      (linearIn (.atom 0) .bot linearTop (.atom 0) .bot))
    intro game word k
    apply (Game.holds_imp (game := game)).mpr
    intro start
    apply (Game.holds_disj (game := game)).mpr
    right
    apply (Game.holds_disj (game := game)).mpr
    left
    exact ⟨k, Nat.le_refl _, ⟨start.1, Game.holds_top, start.2⟩, fun j hj hl => by omega⟩
  exact Derivable.uniformSubstitution _ (fun _ => z) plain

private theorem canForgetStop (z : Formula.State n) :
    Proves (imp (cycleOut z.val bot top bot) (always z.val)) := by
  let p : F := .atom 0
  have plain : Proves (imp (cycleOut p bot top bot) (always p)) := by
    apply LinearCompleteness.complete.{0} (linearImp (linearOut (.atom 0) .bot linearTop .bot)
      (linearG (.atom 0)))
    intro game word k
    apply (Game.holds_imp (game := game)).mpr
    intro outcome
    rcases (Game.holds_disj (game := game)).mp outcome with ended | continuing
    · obtain ⟨_, _, ⟨_, impossible⟩, _⟩ := ended
      exact impossible.elim
    · exact continuing.1
  exact Derivable.uniformSubstitution _ (fun _ => z) plain

/-- From a syntactically specified one-step invariant, derive strategic safety
for the same polarity and coalition using only the fixed templates. -/
theorem invariant (pol : Polarity) (coal : Coalition n) (z : Formula.State n)
    (oneStep : Proves (imp z.val (op pol coal (nextTime z.val)))) :
    Proves (imp z.val (op pol coal (always z.val))) := by
  have together := extractStateOp pol coal z (nextTime z.val)
  have advance := mapOp pol coal (canBegin z)
  have rounds : Proves (imp z.val (op pol coal (cycleIn z.val bot top z.val bot))) := by
    apply consequence [imp z.val (op pol coal (nextTime z.val)),
      iffF (op pol coal (conj z.val (nextTime z.val))) (conj z.val (op pol coal (nextTime z.val))),
      imp (op pol coal (conj z.val (nextTime z.val))) (op pol coal (cycleIn z.val bot top z.val bot))]
    · intro f mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact oneStep
      · exact together
      · exact advance
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
        eval_imp, eval_conj, eval_iffF]
      grind
  have fixed := cycle pol coal z ⟨bot, rfl⟩ ⟨top, rfl⟩ z bot
    (tautology _ (by simp)) zeroShift rounds
  exact fromTwo fixed (mapOp pol coal (canForgetStop z)) (by simp; grind)


/-- Syntactic least-point induction for strategic reachability. A region
containing the targets and closed under the one-step predecessor contains
every history from which the coalition can force eventual reachability. -/
theorem reachability (coal : Coalition n) (b z : Formula.State n)
    (closed : Proves (imp (disj b.val (step coal z.val)) z.val)) :
    Proves (imp (can coal (eventually b.val)) z.val) := by
  let r : Formula.State n := ⟨neg z.val, z.property⟩
  have switch : Proves (imp (neg (nextTime r.val)) (nextTime z.val)) :=
    fromOne (TemporalDerivations.nextNot z.val) (by simp [r]; grind)
  have transfer := mapCan coal switch
  have outside : Proves (imp r.val (op .dual coal (nextTime r.val))) :=
    fromTwo closed transfer (by simp [r, op, dual, step]; grind)
  have safe := invariant .dual coal r outside
  have excludesTarget : Proves (imp r.val (neg b.val)) :=
    fromOne closed (by simp [r]; grind)
  have stable := TemporalDerivations.mapG excludesTarget
  have doubleEventual : Proves (iffF (eventually (neg (neg b.val))) (eventually b.val)) :=
    TemporalDerivations.inferFuture ⟨0, by simp [futureRules]⟩ [b.val]
      (by simp [futureRules, zeroPremise])
  have neverAfter : Proves (imp (eventually b.val) (neg (always r.val))) :=
    fromTwo stable doubleEventual (by simp [always]; grind)
  have intoLoss := mapCan coal neverAfter
  exact fromTwo safe intoLoss (by simp [r, op, dual]; grind)


private theorem chain {a b c : F} (ab : Proves (imp a b)) (bc : Proves (imp b c)) :
    Proves (imp a c) := fromTwo ab bc (by simp; grind)

private theorem linearF {a : F} (ha : Linear a) : Linear (eventually a) :=
  Linear.untilCase linearTop ha

theorem mapEventually {a b : F} (law : Proves (imp a b)) :
    Proves (imp (eventually a) (eventually b)) := by
  have contra : Proves (imp (neg b) (neg a)) := fromOne law (by simp; grind)
  have globally := TemporalDerivations.mapG contra
  have rename (x : F) : Proves (iffF (eventually (neg (neg x))) (eventually x)) :=
    TemporalDerivations.inferFuture ⟨0, by simp [futureRules]⟩ [x] (by simp [futureRules, zeroPremise])
  have weak : Proves (imp (eventually (neg (neg a))) (eventually (neg (neg b)))) :=
    fromOne globally (by simp [always]; grind)
  exact chain (fromOne (rename a) (by simp; grind))
    (chain weak (fromOne (rename b) (by simp; grind)))

theorem reachHere (c : Coalition n) (a : Formula.State n) :
    Proves (imp a.val (can c (eventually a.val))) := by
  have topAllowed : Proves (can c (top : F)) :=
    (live c).mp (mapCan c (tautology (imp (nextTime top) top) (by simp)))
  have plain : Proves (imp (.atom 0 : F) (eventually (.atom 0))) := by
    apply LinearCompleteness.complete.{0} (linearImp (.atom 0) (linearF (.atom 0)))
    intro game word k
    apply (Game.holds_imp (game := game)).mpr
    intro hit
    exact (Game.holds_eventually (game := game)).mpr ⟨k, Nat.le_refl _, hit⟩
  have now : Proves (imp (conj a.val top) (eventually a.val)) :=
    chain (tautology (imp (conj a.val top) a.val) (by simp)) (Derivable.uniformSubstitution _ (fun _ => a) plain)
  have embed : Proves (imp a.val (can c (conj a.val top))) :=
    fromTwo topAllowed (extractState c a top) (by simp; grind)
  exact chain embed (mapCan c now)

theorem reachFromNext (c : Coalition n) (a : Formula.State n) :
    Proves (imp (step c (can c (eventually a.val))) (can c (eventually a.val))) := by
  have plain : Proves (imp (nextTime (eventually (.atom 0 : F))) (eventually (.atom 0))) := by
    apply LinearCompleteness.complete.{0} (linearImp (.next (linearF (.atom 0))) (linearF (.atom 0)))
    intro game word k
    apply (Game.holds_imp (game := game)).mpr
    intro later
    obtain ⟨j, hj, hit⟩ := (Game.holds_eventually (game := game) (k := k + 1)).mp later
    exact (Game.holds_eventually (game := game)).mpr ⟨j, by omega, hit⟩
  have remove : Proves (imp (nextTime (eventually a.val)) (eventually a.val)) :=
    Derivable.uniformSubstitution _ (fun _ => a) plain
  exact chain (fromOne (nextCompose c (eventually a.val)) (by simp [step]; grind)) (mapCan c remove)

private theorem visitShift (b : Formula.State n) :
    Proves (iffF (nextTime (always (eventually b.val))) (always (eventually b.val))) := by
  have plain : Proves (iffF (nextTime (always (eventually (.atom 0 : F)))) (always (eventually (.atom 0)))) := by
    apply LinearCompleteness.complete.{0} (linearIff (.next (linearG (linearF (.atom 0)))) (linearG (linearF (.atom 0))))
    intro game word k
    apply (Game.holds_iff (game := game)).mpr
    change game.HoldsWith _ (always (eventually (.atom 0))) word (k + 1) ↔
      game.HoldsWith _ (always (eventually (.atom 0))) word k
    simp only [Game.holds_always, Game.holds_eventually]
    constructor
    · intro later t ht
      obtain ⟨j, hj, hit⟩ := later (max t (k + 1)) (Nat.le_max_right _ _)
      exact ⟨j, Nat.le_trans (Nat.le_max_left _ _) hj, hit⟩
    · exact fun now t ht => now t (by omega)
  exact Derivable.uniformSubstitution _ (fun _ => b) plain

private theorem repeatedOntoStep (c : Coalition n) (b : Formula.State n) :
    Proves (imp (can c (always (eventually b.val))) (step c (can c (always (eventually b.val))))) := by
  let f := always (eventually b.val)
  have forward : Proves (imp f (nextTime f)) := fromOne (visitShift b) (by simp [f]; grind)
  exact chain (mapCan c forward) (fromOne (nextCompose c f) (by simp [step]; grind))

private theorem persistentVisit (c : Coalition n) (b : Formula.State n) :
    Proves (imp (can c (always (eventually b.val)))
      (can c (eventually (conj b.val (can c (always (eventually b.val))))))) := by
  let f := always (eventually b.val)
  let r : Formula.State n := ⟨can c f, rfl⟩
  let guard := conj r.val (neg (bot : F))
  let goal := disj (untilF guard (conj r.val bot)) (conj (always guard) f)
  let rule := (progressRules n .direct c)[1]'(by simp [progressRules])
  have member : rule ∈ rules n := by
    have localMember : rule ∈ progressRules n .direct c := List.getElem_mem (by simp [progressRules])
    have included : rule ∈ coalitionRules c := by simp [coalitionRules, localMember]
    simp only [rules, List.mem_append]
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, mem_coalitions c, included⟩))
  have stable : Proves (imp (neg (bot : F)) (iffF f (nextTime f))) :=
    fromOne (visitShift b) (by simp [f]; grind)
  have remembers : Proves (imp r.val (can c goal)) := by
    apply Derivable.infer rule member (fun _ => ⟨bot, rfl⟩) (fun _ => f)
    intro p mem
    change p ∈ [_] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact stable
  let a : F := .atom 0
  let z : F := .atom 1
  let temp := conj z (neg (bot : F))
  have linearTemp : Linear temp := .conj (.atom 1) linearTop
  have plain : Proves (imp
      (disj (untilF temp (conj z bot)) (conj (always temp) (always (eventually a))))
      (eventually (conj a z))) := by
    apply LinearCompleteness.complete.{0} (linearImp
      (linearOr (.untilCase linearTemp (.conj (.atom 1) .bot))
        (.conj (linearG linearTemp) (linearG (linearF (.atom 0)))))
      (linearF (.conj (.atom 0) (.atom 1))))
    intro game word k
    apply (Game.holds_imp (game := game)).mpr
    intro encountered
    rcases (Game.holds_disj (game := game)).mp encountered with impossible | continuing
    · obtain ⟨_, _, hit, _⟩ := impossible
      exact hit.2.elim
    · obtain ⟨j, hj, hit⟩ := (Game.holds_eventually (game := game)).mp
        ((Game.holds_always (game := game)).mp continuing.2 k (Nat.le_refl _))
      refine (Game.holds_eventually (game := game)).mpr ⟨j, hj, hit, ?_⟩
      exact ((Game.holds_always (game := game)).mp continuing.1 j hj).1
  have simplified : Proves (imp goal (eventually (conj b.val r.val))) :=
    Derivable.uniformSubstitution _ (fun i => if i = 0 then b else r) plain
  exact chain remembers (mapCan c simplified)

/-- A winning Büchi strategy reaches a visit from which it can enforce
one more step into any region containing the same Büchi winning condition. -/
theorem repeated_reaches (c : Coalition n) (b z : Formula.State n)
    (inside : Proves (imp (can c (always (eventually b.val))) z.val)) :
    Proves (imp (can c (always (eventually b.val)))
      (can c (eventually (conj b.val (step c z.val))))) := by
  have push := chain (repeatedOntoStep c b) (mapStep c inside)
  have destination : Proves (imp (conj b.val (can c (always (eventually b.val))))
      (conj b.val (step c z.val))) := fromOne push (by simp; grind)
  exact chain (persistentVisit c b) (mapCan c (mapEventually destination))

private theorem flattenVisit (c : Coalition n) (b z : Formula.State n) :
    Proves (imp (can c (eventually (conj b.val (step c z.val))))
      (can c (eventually (conj b.val (nextTime z.val))))) := by
  let shape := fun (t : F) => disj (eventually (disj bot t)) bot
  let before := conj b.val (step c z.val)
  let after := conj b.val (nextTime z.val)
  let rule := (progressRules n .direct c)[2]'(by simp [progressRules])
  have member : rule ∈ rules n := by
    have localMember : rule ∈ progressRules n .direct c := List.getElem_mem (by simp [progressRules])
    have included : rule ∈ coalitionRules c := by simp [coalitionRules, localMember]
    simp only [rules, List.mem_append]
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨c, mem_coalitions c, included⟩))
  have stepLaw : Proves (imp (can c (shape before)) (can c (shape after))) :=
    Derivable.infer rule member (cycleStates ⟨top, rfl⟩ ⟨bot, rfl⟩ b z) (fun _ => bot)
      (by simp [rule, progressRules, zeroPremise])
  have put : Proves (imp (eventually before) (shape before)) :=
    chain (mapEventually (tautology (imp before (disj bot before)) (by simp)))
      (tautology _ (by simp [shape]))
  have remove : Proves (imp (shape after) (eventually after)) :=
    chain (tautology (imp (shape after) (eventually (disj bot after))) (by simp [shape]))
      (mapEventually (tautology _ (by simp)))
  exact chain (mapCan c put) (chain stepLaw (mapCan c remove))

/-- Fixed-template Büchi coinduction for arbitrary state tests. -/
theorem repeated_visits (c : Coalition n) (b z : Formula.State n)
    (visits : Proves (imp z.val (can c (eventually (conj b.val (step c z.val)))))) :
    Proves (imp z.val (can c (always (eventually b.val)))) := by
  let p : F := .atom 0
  let q : F := .atom 1
  have intoRound : Proves (imp (eventually (conj b.val (nextTime z.val)))
      (cycleIn top bot b.val z.val bot)) := by
    have plain : Proves (imp (eventually (conj p (nextTime q))) (cycleIn top bot p q bot)) := by
      apply LinearCompleteness.complete.{0} (linearImp (linearF (.conj (.atom 0) (.next (.atom 1))))
        (linearIn linearTop .bot (.atom 0) (.atom 1) .bot))
      intro game word k
      apply (Game.holds_imp (game := game)).mpr
      intro near
      obtain ⟨j, hj, hit⟩ := (Game.holds_eventually (game := game)).mp near
      apply (Game.holds_disj (game := game)).mpr
      right
      apply (Game.holds_disj (game := game)).mpr
      left
      exact ⟨j, hj, ⟨Game.holds_top, hit⟩, fun _ _ _ => Game.holds_top⟩
    exact Derivable.uniformSubstitution _ (fun i => if i = 0 then b else z) plain
  have fromRound : Proves (imp (cycleOut top bot b.val bot) (always (eventually b.val))) := by
    have plain : Proves (imp (cycleOut top bot p bot) (always (eventually p))) := by
      apply LinearCompleteness.complete.{0} (linearImp (linearOut linearTop .bot (.atom 0) .bot)
        (linearG (linearF (.atom 0))))
      intro game word k
      apply (Game.holds_imp (game := game)).mpr
      intro outcome
      rcases (Game.holds_disj (game := game)).mp outcome with ended | continues
      · obtain ⟨_, _, hit, _⟩ := ended
        exact hit.2.elim
      · exact ((Game.holds_disj (game := game)).mp continues.2).resolve_right id
    exact Derivable.uniformSubstitution _ (fun _ => b) plain
  have roundProof := chain visits (chain (flattenVisit c b z) (mapCan c intoRound))
  have fixed := cycle .direct c ⟨top, rfl⟩ ⟨bot, rfl⟩ b z bot
    (tautology _ (by simp)) zeroShift roundProof
  exact chain fixed (mapCan c fromRound)


/-- At least one of two sets is hit infinitely often exactly when their
union is. This acts on a path before applying the strategic modality. -/
theorem repeatedOr (a b : Formula.State n) :
    Proves (iffF (disj (always (eventually a.val)) (always (eventually b.val)))
      (always (eventually (disj a.val b.val)))) := by
  let x : F := .atom 0
  let y : F := .atom 1
  have plain : Proves (iffF (disj (always (eventually x)) (always (eventually y)))
      (always (eventually (disj x y)))) := by
    apply LinearCompleteness.complete.{0} (linearIff
      (linearOr (linearG (linearF (.atom 0))) (linearG (linearF (.atom 1))))
      (linearG (linearF (linearOr (.atom 0) (.atom 1)))))
    intro game word k
    apply (Game.holds_iff (game := game)).mpr
    simp only [Game.holds_disj, Game.holds_always, Game.holds_eventually]
    constructor
    · intro either t ht
      rcases either with left | right
      · obtain ⟨j, hj, yes⟩ := left t ht
        exact ⟨j, hj, .inl yes⟩
      · obtain ⟨j, hj, yes⟩ := right t ht
        exact ⟨j, hj, .inr yes⟩
    · intro union
      classical
      apply Classical.byContradiction
      intro no
      simp only [not_or, Classical.not_forall, not_exists, not_and] at no
      obtain ⟨⟨i, hki, absentX⟩, ⟨j, _, absentY⟩⟩ := no
      obtain ⟨t, ht, onX | onY⟩ := union (max i j) (Nat.le_trans hki (Nat.le_max_left _ _))
      · exact absentX t (Nat.le_trans (Nat.le_max_left _ _) ht) onX
      · exact absentY t (Nat.le_trans (Nat.le_max_right _ _) ht) onY
  exact Derivable.uniformSubstitution _ (fun i => if i = 0 then a else b) plain

theorem canRepeatedOr (c : Coalition n) (a b : Formula.State n) :
    Proves (iffF (can c (disj (always (eventually a.val)) (always (eventually b.val))))
      (can c (always (eventually (disj a.val b.val))))) := by
  let left := disj (always (eventually a.val)) (always (eventually b.val))
  let right := always (eventually (disj a.val b.val))
  have law : Proves (iffF left right) := repeatedOr a b
  have forward : Proves (imp left right) := fromOne law (by simp; grind)
  have backward : Proves (imp right left) := fromOne law (by simp; grind)
  exact fromTwo (mapCan c forward) (mapCan c backward) (by simp; grind)

end ATLstarPast.StrategicInduction







