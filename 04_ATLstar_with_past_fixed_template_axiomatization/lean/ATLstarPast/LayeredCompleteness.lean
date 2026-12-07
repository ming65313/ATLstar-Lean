import ATLstarPast.GameGraft
import ATLstarPast.HistoryPrefix

/-! Finitely many layers of strategic next choice above unrestricted flat
temporal goals. Every leaf and every choice reads the same actual history. -/
namespace ATLstarPast.LayeredCompleteness
open Expr BooleanReasoning CanonicalTypes CanonicalStrategy Effectivity LinearWords
open FlatCompleteness Game.Copy
variable {n : Nat}
local notation "F" => Formula n

inductive OneLayer (child : F → Prop) : F → Prop where
  | atom (p : Nat) : OneLayer child (.atom p)
  | bot : OneLayer child bot
  | neg {a} : OneLayer child a → OneLayer child (neg a)
  | both {a b} : OneLayer child a → OneLayer child b → OneLayer child (conj a b)
  | strategic (c : Coalition n) {a} : child a → OneLayer child (can c (nextTime a))

def Layered : Nat → F → Prop
  | 0 => Flat
  | m + 1 => OneLayer (Layered m)

theorem OneLayer.state {child : F → Prop} {f : F} (h : OneLayer child f) : f.isState = true := by
  induction h with
  | atom | bot | strategic => rfl
  | neg _ ih => exact ih
  | both _ _ ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia, ib⟩

theorem Layered.state {m : Nat} {f : F} (h : Layered m f) : f.isState = true := by
  cases m with
  | zero => exact Flat.state h
  | succ _ => exact OneLayer.state h

theorem Layered.shape {m : Nat} {f : F} (h : Layered m f) : FutureStrategic f := by
  induction m generalizing f with
  | zero =>
    change Flat f at h
    induction h with
    | atom p => exact .linear (.atom p)
    | bot => exact .linear .bot
    | neg _ ih => exact .neg ih
    | both _ _ ia ib => exact .conj ia ib
    | strategic c linear => exact .strategic c (.linear linear)
  | succ m lower =>
    change OneLayer (Layered m) f at h
    induction h with
    | atom p => exact .linear (.atom p)
    | bot => exact .linear .bot
    | neg _ ih => exact .neg ih
    | both _ _ ia ib => exact .conj ia ib
    | strategic c child => exact .strategic c (.next (lower child))

theorem bot_layer (m : Nat) : Layered m (bot : F) := by
  cases m with
  | zero => exact Flat.bot
  | succ _ => exact OneLayer.bot

theorem neg_layer {m : Nat} {a : F} (aLayer : Layered m a) : Layered m (neg a) := by
  cases m with
  | zero => exact Flat.neg aLayer
  | succ _ => exact OneLayer.neg aLayer

theorem both_layer {m : Nat} {a b : F} (aLayer : Layered m a) (bLayer : Layered m b) :
    Layered m (conj a b) := by
  cases m with
  | zero => exact Flat.both aLayer bLayer
  | succ _ => exact OneLayer.both aLayer bLayer

def goals : F → List (Coalition n × F)
  | .can c (.nextTime a) => [(c, a)]
  | .neg a => goals a
  | .conj a b => goals a ++ goals b
  | _ => []

def targets (f : F) : List F := (goals f).map Prod.snd

private theorem goals_lower {m : Nat} {f : F} (h : OneLayer (Layered m) f) :
    ∀ pair ∈ goals f, Layered m pair.2 ∧ ∀ p ∈ atoms pair.2, p ∈ atoms f := by
  induction h with
  | atom | bot => simp [goals]
  | neg _ ih => exact ih
  | both _ _ ia ib =>
    intro pair mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨layer, covered⟩ := ia pair left
      exact ⟨layer, fun p hp => List.mem_append_left _ (covered p hp)⟩
    · obtain ⟨layer, covered⟩ := ib pair right
      exact ⟨layer, fun p hp => List.mem_append_right _ (covered p hp)⟩
  | strategic c child =>
    intro pair mem
    have eq := List.mem_singleton.mp mem
    subst pair
    exact ⟨child, fun _ => id⟩

private theorem letter_lower {m : Nat} {f : F} (h : OneLayer (Layered m) f)
    (code : BitVec (targets f).length) :
    Layered m (letter (targets f) code) ∧
      ∀ p ∈ atoms (letter (targets f) code), p ∈ atoms f := by
  apply FlatCompleteness.letter_closed (fun a => Layered m a ∧ ∀ p ∈ atoms a, p ∈ atoms f)
  · exact ⟨neg_layer (bot_layer m), by simp [atoms, top]⟩
  · exact fun _ h => ⟨neg_layer h.1, h.2⟩
  · exact fun _ _ a b => ⟨both_layer a.1 b.1, fun p mem =>
      (List.mem_append.mp mem).elim (a.2 p) (b.2 p)⟩
  · intro a mem
    obtain ⟨pair, inList, rfl⟩ := List.mem_map.mp mem
    exact goals_lower h pair inList

private theorem read_current {m : Nat} {f : F} (h : OneLayer (Layered m) f)
    (g : Game.{0} n) (w : g.Path) (k : Nat) (env : F → Prop)
    (atomReads : ∀ p ∈ atoms f, eval env (.atom p) ↔ g.Holds (.atom p) w k)
    (goalReads : ∀ pair ∈ goals f, eval env (query .next pair.1 pair.2) ↔
      g.Holds (query .next pair.1 pair.2) w k) :
    eval env f ↔ g.Holds f w k := by
  induction h with
  | atom p => exact atomReads p (by simp [atoms])
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih atomReads goalReads)
  | both _ _ ia ib =>
    exact and_congr
      (ia (fun p mem => atomReads p (List.mem_append_left _ mem))
        (fun x mem => goalReads x (List.mem_append_left _ mem)))
      (ib (fun p mem => atomReads p (List.mem_append_right _ mem))
        (fun x mem => goalReads x (List.mem_append_right _ mem)))
  | @strategic c a child => exact goalReads (c, a) (by simp [goals])

private theorem past_stays {ids : List Nat} {hs : List F} (tracked : HistoryPrefix.Tracked ids hs) :
    ∀ p ∈ atoms (HistoryPrefix.describe hs), p ∈ ids := by
  induction hs with
  | nil => simp [HistoryPrefix.describe, depth, atoms, top]
  | cons d rest ih =>
    intro p mem
    rcases List.mem_append.mp mem with current | earlier
    · exact FlatCompleteness.cube_atoms (tracked d List.mem_cons_self) p current
    · exact ih (fun a ha => tracked a (List.mem_cons_of_mem _ ha)) p earlier

/-- The child requirements at each layer can all be imposed on the same
game, with the exact specified prefix retained at every recursive call. -/
theorem model_from_prefix {m : Nat} {f : F} (shape : Layered m f)
    (ids : List Nat) (covered : ∀ p ∈ atoms f, p ∈ ids)
    (hs : List F) (tracked : HistoryPrefix.Tracked ids hs)
    (consistent : Consistent (conj (allPaths (HistoryPrefix.describe hs)) f)) :
    ∃ (g : Game.{0} n) (w : g.Path),
      g.Finite ∧ g.Holds (HistoryPrefix.describe hs) w hs.length ∧ g.Holds f w hs.length := by
  induction m generalizing hs f with
  | zero =>
    obtain ⟨g, w, k, finite, anchor, truth⟩ :=
      mixed_history_model shape (HistoryPrefix.pure tracked) consistent
    have atDepth := HistoryPrefix.at_depth hs g w anchor
    exact ⟨g, w, finite, atDepth ▸ anchor, atDepth ▸ truth⟩
  | succ m ih =>
    classical
    change OneLayer (Layered m) f at shape
    let xs := targets f
    let anchor := HistoryPrefix.describe hs
    obtain ⟨cube, refined⟩ := choose_initial (ids.map atom) consistent
    let source := conj (conj (allPaths anchor) f) cube.val
    have cubeState : cube.val.isState = true := cube_state _ (fun a mem => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
      rfl) cube.property.1
    have isState : Formula.isState source = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, shape.state⟩, cubeState⟩
    obtain ⟨fine, fineMem, final, T, allowed, exactPower⟩ :=
      refine_with_game_form .next refined xs
    have fullState : Formula.isState (conj source fine) = true :=
      Bool.and_eq_true_iff.mpr ⟨isState, cube_state _ (fun _ => tests_state .next xs) fineMem⟩
    let extended := cube.val :: hs
    have trackedNext : HistoryPrefix.Tracked ids extended := fun a ha =>
      (List.mem_cons.mp ha).elim (fun e => e ▸ cube.property.1) (tracked a)
    have impliesAnchor : Proves (imp (conj source fine) (conj cube.val anchor)) :=
      fromOne (Calculus.pathCurrent anchor) (by simp [source] <;> grind)
    let isAllowed := Effectivity.support (powers .next xs fine)
    have models (code : BitVec xs.length) (ok : isAllowed code) :
        ∃ b : GameGraft.Branch.{0} n,
          b.game.Holds (HistoryPrefix.describe extended) b.path (hs.length + 1) ∧
          b.game.Holds (letter xs code) b.path (hs.length + 1) := by
      have feasible := supported_successor .next fullState final xs code fineMem ok
      have historyCons := HistoryPrefix.descend (HistoryPrefix.pure trackedNext) feasible impliesAnchor
      have layer := letter_lower shape code
      obtain ⟨g, w, finite, goodPast, goodGoal⟩ :=
        ih layer.1 (fun p mem => covered p (layer.2 p mem)) extended trackedNext historyCons
      exact ⟨⟨g, w, finite⟩, goodPast, goodGoal⟩
    let backup : BitVec xs.length := T.outcome (GameGraft.sample T)
    let children : BitVec xs.length → GameGraft.Branch.{0} n := fun code =>
      if ok : isAllowed code then (models code ok).choose
      else (models backup (allowed _)).choose
    have chosen (code : BitVec xs.length) (ok : isAllowed code) :
        children code = (models code ok).choose := dite_eq_left ok
    have historyAt (code : BitVec xs.length) :
        (children code).game.Holds (HistoryPrefix.describe extended) (children code).path (hs.length + 1) := by
      by_cases ok : isAllowed code
      · rw [chosen code ok]
        exact (models code ok).choose_spec.1
      · have default : children code = (models backup (allowed _)).choose := dite_eq_right ok
        rw [default]
        exact (models backup (allowed _)).choose_spec.1
    have isLetter (code : BitVec xs.length) (ok : isAllowed code) :
        (children code).game.Holds (letter xs code) (children code).path (hs.length + 1) := by
      rw [chosen code ok]
      exact (models code ok).choose_spec.2
    let root := fun p => Member cube.val (.atom p)
    let g := GameGraft.game T hs.length (HistoryPrefix.observations hs) root children
    let w := GameGraft.initial T hs.length (HistoryPrefix.observations hs) root children
    have earlier (v : BitVec xs.length) (j : Nat) (bound : j < hs.length) (p : Nat) (hp : p ∈ ids) :
        (children v).game.value p ((children v).path.val j) ↔ HistoryPrefix.observations hs j p := by
      have prior : (children v).game.Holds anchor (children v).path hs.length := (historyAt v).2.2
      exact HistoryPrefix.reads tracked (children v).game (children v).path prior j bound p hp
    have current (v : BitVec xs.length) (p : Nat) (hp : p ∈ ids) :
        (children v).game.value p ((children v).path.val hs.length) ↔ root p :=
      HistoryPrefix.current_cube cube.property.1 (children v).game (children v).path (historyAt v).2.1 p hp
    have anchorHit : g.Holds anchor w hs.length := by
      let joint := GameGraft.sample T
      let b := children (T.outcome joint)
      have historical : b.game.Holds anchor b.path hs.length := (historyAt (T.outcome joint)).2.2
      have matched := GameGraft.related_branch T hs.length (HistoryPrefix.observations hs) root children joint ids
        (earlier _) (current _)
      have compatible (j) (bound : j ≤ hs.length) (p) (mem : p ∈ atoms anchor) :
          observe b.game b.path j p ↔ observe g w j p :=
        matched.1 j (by omega) p (past_stays tracked p mem)
      have same := past_congruent (HistoryPrefix.pure tracked) hs.length compatible
      exact (observe_correct g w (HistoryPrefix.pure tracked).linear _).mp
        (same.mp ((observe_correct b.game b.path (HistoryPrefix.pure tracked).linear _).mpr historical))
    let law (pair : Coalition n × F) := iffF (query .next pair.1 pair.2)
        (query .next pair.1 (tau xs (accepts xs pair.2)))
    have derivation (entry : Coalition n × F) (mem : entry ∈ goals f) : Proves (law entry) :=
      query_listed .next xs entry.1 (List.mem_map.mpr ⟨entry, mem, rfl⟩)
    obtain ⟨env, envTruth, laws⟩ := assignment final ((goals f).map law) (by
      intro a mem
      obtain ⟨entry, hit, rfl⟩ := List.mem_map.mp mem
      exact derivation entry hit)
    have atomReads (p : Nat) (used : p ∈ atoms f) : eval env (.atom p) ↔ g.Holds (.atom p) w hs.length := by
      have key : (.atom p : F) ∈ ids.map atom := List.mem_map_of_mem (covered p used)
      have signs := decides cube.property.1 key env envTruth.1.2
      change eval env (.atom p) ↔ g.value p (w.val hs.length)
      have atChoice : w.val hs.length = .choice := GameGraft.walk_choice ..
      rw [atChoice]
      exact signs.symm
    have goalReads (entry : Coalition n × F) (mem : entry ∈ goals f) :
        eval env (query .next entry.1 entry.2) ↔ g.Holds (query .next entry.1 entry.2) w hs.length := by
      let test := accepts xs entry.2
      have trackedGoal : entry.2 ∈ xs := List.mem_map.mpr ⟨entry, mem, rfl⟩
      have layer := goals_lower shape entry mem
      have labels (joint : Fin n → T.Action) :
          (children (T.outcome joint)).game.Holds entry.2 (children (T.outcome joint)).path (hs.length + 1) ↔
            test (T.outcome joint) := by
        let b := children (T.outcome joint)
        let valuation := fun a => b.game.Holds a b.path (hs.length + 1)
        have active := (LinearCompleteness.eval_holds b.game b.path _ _).mpr (isLetter _ (allowed joint))
        have equal := (letter_correct xs (T.outcome joint) valuation).mp active
        exact ((LinearCompleteness.eval_holds b.game b.path _ _).symm.trans
          (accepts_reading xs trackedGoal valuation).symm).trans (by rw [equal])
      have actual := GameGraft.can_iff T hs.length (HistoryPrefix.observations hs) root children
        entry.1 entry.2 test layer.1.state layer.1.shape ids
        (fun p hp => covered p (layer.2 p hp)) earlier current labels
      have asTable := (eval_iffF ..).mp (laws (law entry) (List.mem_map_of_mem mem))
      have code := decides fineMem (test_mem .next xs entry.1 test) env envTruth.2
      exact asTable.trans (code.symm.trans ((exactPower entry.1 test).symm.trans actual.symm))
    exact ⟨g, w, GameGraft.finite T hs.length (HistoryPrefix.observations hs) root children
      (finite_alphabet _), anchorHit, (read_current shape g w _ env atomReads goalReads).mp envTruth.1.1.2⟩


private theorem linear_orList (fs : List F) (linear : ∀ a ∈ fs, LinearCompleteness.Linear a) :
    LinearCompleteness.Linear (orList fs) := by
  induction fs with
  | nil => exact .bot
  | cons a rest ih =>
    cases rest with
    | nil => exact linear a List.mem_cons_self
    | cons b rest =>
      exact .neg (.conj (.neg (linear a List.mem_cons_self))
        (.neg (ih (fun f hf => linear f (List.mem_cons_of_mem _ hf)))))

private theorem some_description (ids : List Nat) (g : Game.{0} n) (w : g.Path) (k : Nat) :
    ∃ hs ∈ JointHistories.rows (ids.map atom : List F) k, g.Holds (HistoryPrefix.describe hs) w k := by
  induction k with
  | zero =>
    exact ⟨[], List.mem_singleton_self _, (depth_truth g w 0 0).mpr rfl⟩
  | succ k ih =>
    obtain ⟨past, listed, hit⟩ := ih
    let tests : List F := ids.map atom
    let env := fun a => g.Holds a w k
    have cover := (LinearCompleteness.eval_holds g w k _).mpr
      (Calculus.soundness (CanonicalTypes.cover tests) g w k)
    obtain ⟨cube, mem, truth⟩ := (eval_orList env (cubes tests)).mp cover
    have yes : g.Holds cube w k := (LinearCompleteness.eval_holds g w k cube).mp truth
    have rowMem : cube :: past ∈ JointHistories.rows tests (k + 1) :=
      List.mem_flatMap.mpr ⟨cube, mem, List.mem_map.mpr ⟨past, listed, rfl⟩⟩
    exact ⟨cube :: past, rowMem, ⟨Nat.zero_lt_succ _, yes, hit⟩⟩

private theorem history_cases (ids : List Nat) (k : Nat) :
    Proves (imp (allPaths (depth k))
      (orList ((JointHistories.rows (ids.map atom : List F) k).map (fun h => allPaths (HistoryPrefix.describe h))))) := by
  let rows := JointHistories.rows (ids.map atom : List F) k
  have shape (hs : List F) (mem : hs ∈ rows) :
      PurePast (HistoryPrefix.describe hs) := HistoryPrefix.pure (JointHistories.row_size mem).2
  have pureCover : Proves (imp (depth k) (orList (rows.map HistoryPrefix.describe))) := by
    have linearDesc : LinearCompleteness.Linear (orList (rows.map HistoryPrefix.describe)) := by
      apply linear_orList
      intro a mem
      obtain ⟨h, inRows, rfl⟩ := List.mem_map.mp mem
      exact (shape h inRows).linear
    apply LinearCompleteness.complete.{0} (.neg (.conj (depth_pure k).linear (.neg linearDesc)))
    intro g w t
    apply (Game.holds_imp (game := g)).mpr
    intro atDepth
    have eq := (depth_truth g w k t).mp atDepth
    subst t
    obtain ⟨hs, mem, yes⟩ := some_description ids g w k
    apply (LinearCompleteness.eval_holds g w k _).mp
    exact (eval_orList ..).mpr
      ⟨_, List.mem_map_of_mem mem, (LinearCompleteness.eval_holds g w k _).mpr yes⟩
  have fromPure : Proves (imp (orList (rows.map HistoryPrefix.describe))
      (orList (rows.map (fun h => allPaths (HistoryPrefix.describe h))))) := by
    apply cases_left
    intro a mem
    obtain ⟨h, inRows, rfl⟩ := List.mem_map.mp mem
    apply fromOne (SeparatedCompleteness.all_past_equivalent (shape h inRows))
    intro env equivalent
    apply (eval_imp ..).mpr
    intro here
    exact (eval_orList ..).mpr
      ⟨_, List.mem_map_of_mem inRows, (eval_iffF ..).mp equivalent |>.mpr here⟩
  have unbox : Proves (imp (allPaths (depth k)) (orList (rows.map HistoryPrefix.describe))) :=
    fromTwo (Calculus.pathCurrent (depth k : F)) pureCover (by simp <;> grind)
  exact fromTwo unbox fromPure (by simp <;> grind)

/-- For every specified evaluation depth:
arbitrarily many nested next-choice layers may sit above mixed temporal goals. -/
theorem depth_model {m : Nat} {f : F} (shape : Layered m f) (k : Nat)
    (consistent : Consistent (conj (allPaths (depth k)) f)) :
    ∃ (g : Game.{0} n) (w : g.Path), g.Finite ∧ g.Holds f w k := by
  let rows := JointHistories.rows ((atoms f).map atom : List F) k
  let cases := rows.map (fun hs => allPaths (HistoryPrefix.describe hs))
  have cover : Proves (imp (conj (allPaths (depth k)) f) (orList cases)) :=
    fromOne (history_cases (n := n) (atoms f) k) (by simp [cases, rows] <;> grind)
  obtain ⟨a, mem, joint⟩ := JointHistories.extract consistent cover
  obtain ⟨hs, recorded, rfl⟩ := List.mem_map.mp mem
  have tracks := JointHistories.row_size recorded
  have input : Consistent (conj (allPaths (HistoryPrefix.describe hs)) f) :=
    joint.consequence (tautology _ (by simp <;> grind))
  obtain ⟨g, w, finite, _, hit⟩ := model_from_prefix shape (atoms f) (fun _ => id) hs tracks.2 input
  exact ⟨g, w, finite, tracks.1 ▸ hit⟩

theorem depth_finite_iff {m : Nat} {f : F} (shape : Layered m f) (k : Nat) :
    Proves (imp (allPaths (depth k)) f) ↔
      ∀ (g : Game.{0} n) (w : g.Path), g.Finite → g.Holds f w k := by
  constructor
  · intro proof g w _
    exact (Game.holds_imp (game := g)).mp (Calculus.soundness proof g w k)
      ((all_past_iff g w k (depth_pure k)).mpr ((depth_truth g w k k).mpr rfl))
  · intro valid
    classical
    apply Classical.byContradiction
    intro no
    obtain ⟨g, w, finite, fails⟩ := depth_model (neg_layer shape) k no
    exact fails (valid g w finite)

theorem origin_finite_iff {m : Nat} {f : F} (shape : Layered m f) :
    Proves (imp (allPaths (depth 0)) f) ↔
      ∀ (g : Game.{0} n) (w : g.Path), g.Finite → g.Holds f w 0 :=
  depth_finite_iff shape 0

end ATLstarPast.LayeredCompleteness
