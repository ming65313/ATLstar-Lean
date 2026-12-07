import ATLstarPast.CanonicalOrigin
import ATLstarPast.LinearSoundness

/-! Canonical traces for the non-strategic fragment. The trace is fair for
until and starts at an origin, so since is evaluated over a finite past. -/
namespace ATLstarPast.LinearCompleteness
open Expr BooleanReasoning CanonicalTypes CanonicalWalk TemporalDerivations
universe u
variable {n : Nat}
local notation "F" => Formula n

private theorem next_at {S : List F} {a : F} (ha : a ∈ S) (hx : nextTime a ∈ S)
    {s t : Vertex S} (edge : typeEdge s t) : Member s.val (nextTime a) ↔ Member t.val a := by
  obtain ⟨law, proof, read⟩ := transport t ha
  obtain ⟨v, pair, hlaw⟩ := assignment edge [law] (by simpa using proof)
  exact (decides s.property.1 hx v pair.1).trans (read v (hlaw _ (by simp)) pair.2)

private theorem previous_at {S : List F} {a : F} (ha : a ∈ S) (hy : previous a ∈ S)
    {s t : Vertex S} (edge : typeEdge s t) : Member t.val (previous a) ↔ Member s.val a := by
  obtain ⟨law, proof, read⟩ := transport t hy
  obtain ⟨v, pair, hlaw⟩ := assignment edge [law, iffF (nextTime (previous a)) a] (by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact proof
    · exact nextPrevious a)
  exact (read v (hlaw law (by simp)) pair.2).symm.trans
    (((eval_iffF ..).mp (hlaw _ (by simp))).trans (decides s.property.1 ha v pair.1).symm)

private theorem until_at {S : List F} {a b : F} (ha : a ∈ S) (hb : b ∈ S)
    (hu : untilF a b ∈ S) {s t : Vertex S} (edge : typeEdge s t) :
    Member s.val (untilF a b) ↔ Member s.val b ∨ (Member s.val a ∧ Member t.val (untilF a b)) := by
  obtain ⟨law, proof, read⟩ := transport t hu
  let unfolding := iffF (untilF a b) (disj b (conj a (nextTime (untilF a b))))
  obtain ⟨v, pair, env⟩ := assignment edge [law, unfolding] (by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact proof
    · exact untilUnfold a b)
  have semantic := (eval_iffF ..).mp (env unfolding (by simp))
  rw [decides s.property.1 hu v pair.1, decides s.property.1 ha v pair.1, decides s.property.1 hb v pair.1]
  exact semantic.trans ((eval_disj ..).trans (or_congr Iff.rfl
    ((eval_conj ..).trans (and_congr Iff.rfl (read v (env law (by simp)) pair.2)))))

private theorem since_at {S : List F} {a b : F} (ha : a ∈ S) (hb : b ∈ S)
    (hs : since a b ∈ S) (hy : previous (since a b) ∈ S) (d : Vertex S) :
    Member d.val (since a b) ↔
      Member d.val b ∨ (Member d.val a ∧ Member d.val (previous (since a b))) := by
  let unfolding := iffF (since a b) (disj b (conj a (previous (since a b))))
  obtain ⟨v, good, env⟩ := assignment d.property.2 [unfolding] (by simpa using sinceUnfold a b)
  rw [decides d.property.1 hs v good, decides d.property.1 ha v good,
    decides d.property.1 hb v good, decides d.property.1 hy v good]
  exact ((eval_iffF ..).mp (env unfolding (by simp))).trans (by simp)

private theorem no_previous_at_root {S : List F} (d : Vertex S) (tracked : previous (top : F) ∈ S)
    (origin : ¬ Member d.val (previous top)) (a : F) : ¬ Member d.val (previous a) := by
  intro hit
  obtain ⟨v, good, env⟩ := assignment d.property.2 [imp (previous a) (previous top)] (by
    simpa using previousTop a)
  exact origin ((decides d.property.1 tracked v good).mpr
    ((eval_imp ..).mp (env _ (by simp)) (hit v good)))

private theorem reach_until {S : List F} {a b : F} (ha : a∈S) (hb : b∈S)
    (hu : untilF a b∈S) (s : Vertex S) (pending : Member s.val (untilF a b)) :
    ∃ seg : Segment typeEdge s, Member (seg.vertex seg.len).val b := by
  classical
  apply Classical.byContradiction
  intro none
  let reached (t : Vertex S) := Reach typeEdge s t
  have absent (t : Vertex S) (h : reached t) : ¬ Member t.val b := by
    obtain ⟨seg,eq⟩ := h.route
    exact fun yes => none ⟨seg,eq ▸ yes⟩
  have active (t : Vertex S) (h : reached t) : Member t.val (untilF a b) := by
    induction h with
    | start => exact pending
    | step prev edge ih => exact (((until_at ha hb hu edge).mp ih).resolve_left (absent _ prev)).2
  let keep (f : F) := ∃ t : Vertex S, t.val=f ∧ reached t
  let ds := (cubes S).filter (fun f => decide (keep f))
  let r := orList ds
  have listed (t : Vertex S) (h : reached t) : t.val∈ds :=
    List.mem_filter.mpr ⟨t.property.1,decide_eq_true ⟨t,rfl,h⟩⟩
  have recover (f : F) (h : f∈ds) : keep f := of_decide_eq_true (List.mem_filter.mp h).2
  have inclusion (t : Vertex S) (h : reached t) : Proves (imp t.val r) :=
    tautology _ (fun v => (eval_imp ..).mpr (fun env => (eval_orList v ds).mpr ⟨_,listed t h,env⟩))
  have closed : Proves (imp r (Expr.nextTime r)) := by
    apply cases_left ds
    intro f hf
    obtain ⟨t,rfl,ht⟩ := recover f hf
    apply next_region S
    intro e he edge
    exact inclusion ⟨e,he,edge_dest edge⟩ (.step ht edge)
  have alwaysPending : Proves (imp r (untilF a b)) := by
    apply cases_left
    intro f hf
    obtain ⟨t,rfl,ht⟩ := recover f hf
    exact tautology _ (fun v => (eval_imp ..).mpr (active t ht v))
  have never : Proves (imp r (Expr.neg b)) := by
    apply cases_left
    intro f hf
    obtain ⟨t,rfl,ht⟩ := recover f hf
    exact tautology _ (fun v => (eval_imp ..).mpr (fun hv yes => absent t ht ((decides t.property.1 hb v hv).mpr yes)))
  have refuted := refute_closed_until closed alwaysPending never
  exact s.property.2 (fromTwo (inclusion s .start) refuted (by simp only [eval_imp,eval_neg]; grind))


/-- The status of a pending until on a trace that services every pending task. -/
private theorem until_truth (pending left right : Nat → Prop)
    (step : ∀ k, pending k ↔ right k ∨ (left k ∧ pending (k + 1)))
    (service : ∀ k, pending k → ∃ t, k ≤ t ∧ right t) (k : Nat) :
    pending k ↔ ∃ t, k ≤ t ∧ right t ∧ ∀ j, k ≤ j → j < t → left j := by
  constructor
  · intro active
    obtain ⟨t, hkt, hit⟩ := service k active
    have bounded : ∀ d l, t = l + d → pending l →
        ∃ j, l ≤ j ∧ right j ∧ ∀ i, l ≤ i → i < j → left i := by
      intro d
      induction d with
      | zero =>
        intro l eq _
        have hl : right l := by simpa [show t = l by omega] using hit
        exact ⟨l, Nat.le_refl _, hl, by omega⟩
      | succ d ih =>
        intro l eq h
        rcases (step l).mp h with now | ⟨guard, later⟩
        · exact ⟨l, Nat.le_refl _, now, by omega⟩
        · obtain ⟨j, hj, atJ, before⟩ := ih (l + 1) (by omega) later
          refine ⟨j, by omega, atJ, fun i hi hij => ?_⟩
          by_cases eq : i = l
          · exact eq ▸ guard
          · exact before i (by omega) hij
    exact bounded (t - k) k (by omega) active
  · rintro ⟨t, hkt, rightAt, before⟩
    have reverse : ∀ d l, t = l + d → k ≤ l → pending l := by
      intro d
      induction d with
      | zero =>
        intro l eq _
        exact (step l).mpr (.inl (by simpa [show t = l by omega] using rightAt))
      | succ d ih =>
        intro l eq after
        exact (step l).mpr (.inr ⟨before l after (by omega), ih (l + 1) (by omega) (by omega)⟩)
    exact reverse (t - k) k (by omega) (Nat.le_refl _)

def required : F → List F
  | .neg a | .nextTime a | .previous a => [a]
  | .conj a b | .untilF a b => [a, b]
  | .since a b => [a, b, previous (since a b)]
  | _ => []

def support : F → List F
  | .neg a => neg a :: support a
  | .nextTime a => nextTime a :: support a
  | .previous a => previous a :: support a
  | .conj a b => conj a b :: (support a ++ support b)
  | .untilF a b => untilF a b :: (support a ++ support b)
  | .since a b => since a b :: previous (since a b) :: (support a ++ support b)
  | a => [a]

theorem self_in_support (a : F) : a ∈ support a := by
  cases a <;> simp [support]

theorem required_in_support (a : F) {f g : F} (hf : f ∈ support a) (hg : g ∈ required f) :
    g ∈ support a := by
  induction a with
  | atom | bot | can =>
    simp [support] at hf
    subst f
    simp [required] at hg
  | neg a ih | nextTime a ih | previous a ih =>
    rcases List.mem_cons.mp hf with eq | member
    · subst f
      simp [required] at hg
      subst g
      exact List.mem_cons_of_mem _ (self_in_support a)
    · exact List.mem_cons_of_mem _ (ih member)
  | conj a b ia ib | untilF a b ia ib =>
    rcases List.mem_cons.mp hf with eq | member
    · subst f
      simp [required] at hg
      rcases hg with first | second
      · rw [first]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (self_in_support a))
      · rw [second]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (self_in_support b))
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp member).imp ia ib))
  | since a b ia ib =>
    rcases List.mem_cons.mp hf with eq | member
    · subst f
      simp [required] at hg
      rcases hg with first | second | third
      · rw [first]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (self_in_support a)))
      · rw [second]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (self_in_support b)))
      · rw [third]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp member with eq | member
      · subst f
        simp [required] at hg
        subst g
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append.mpr ((List.mem_append.mp member).imp ia ib)))

def tracked (goal : F) := previous top :: top :: bot :: support goal

private theorem closed {goal f g : F} (hf : f ∈ tracked goal) (hg : g ∈ required f) :
    g ∈ tracked goal := by
  rcases List.mem_cons.mp hf with rfl | member
  · have eq : g = top := by simpa [required] using hg
    exact eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp member with rfl | member
    · have eq : g = bot := by simpa [top, required] using hg
      exact eq ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp member with rfl | member
      · simp [required] at hg
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (required_in_support _ member hg)))

/-- Extend any prescribed type segment from an origin by a fair periodic tail. -/
theorem fair_extend (goal : F) {root : Vertex (tracked goal)}
    (initial : Segment typeEdge root) :
    ∃ trace : Nat → Vertex (tracked goal), (∀ j, j ≤ initial.len → trace j = initial.vertex j) ∧
      trace 0 = root ∧ (∀ j, typeEdge (trace j) (trace (j + 1))) ∧
      UltimatelyPeriodic trace ∧ ∀ a b, untilF a b ∈ tracked goal → ∀ k,
        Member (trace k).val (untilF a b) → ∃ t, k ≤ t ∧ Member (trace t).val b := by
  classical
  let S := tracked goal
  let good : F → Vertex S → Prop
    | .untilF a b, v => Member v.val (untilF a b) → Member v.val b
    | _, _ => True
  have service (f : F) (v : Vertex S) :
      ∃ s : Segment typeEdge v, f ∈ S → good f (s.vertex s.len) := by
    let idle : Segment typeEdge v := ⟨0, fun _ => v, rfl, by simp⟩
    cases f with
    | untilF a b =>
      by_cases pending : untilF a b ∈ S ∧ Member v.val (untilF a b)
      · have ha : a ∈ S := closed pending.1 (by simp [required])
        have hb : b ∈ S := closed pending.1 (by simp [required])
        obtain ⟨s, hit⟩ := reach_until ha hb pending.1 v pending.2
        exact ⟨s, fun _ _ => hit⟩
      · exact ⟨idle, fun mem hit => (pending ⟨mem, hit⟩).elim⟩
    | _ => exact ⟨idle, fun _ => trivial⟩
  let target := initial.vertex initial.len
  let pool : List (Vertex S) := (cubes S).attach.filterMap (fun x =>
    if h : Consistent x.val then some ⟨x.val, x.property, h⟩ else none)
  have all (v : Vertex S) : v ∈ pool := by
    let x : {d // d ∈ cubes S} := ⟨v.val, v.property.1⟩
    apply List.mem_filterMap.mpr
    refine ⟨x, List.mem_attach _ _, ?_⟩
    simp [x, v.property.2]
  obtain ⟨tail, first, steps, fair, tailPeriodic⟩ :=
    fair_walk typeEdge S (fun f v => f ∈ S → good f v) serial service pool all target
  obtain ⟨trace, start, edges, agrees, stays⟩ := initial.prepend tail first steps
  have periodic : UltimatelyPeriodic trace := by
    obtain ⟨l, p, pos, repeats⟩ := tailPeriodic
    refine ⟨initial.len + l, p, pos, fun j hj => ?_⟩
    let offset := j - initial.len
    have split : initial.len + offset = j := by dsimp [offset]; omega
    have advance : initial.len + (offset + p) = j + p := by dsimp [offset]; omega
    rw [← advance, agrees, ← split, agrees]
    exact repeats _ (by dsimp [offset]; omega)
  refine ⟨trace, ?_, start, edges, periodic, ?_⟩
  · intro j bound
    by_cases earlier : j < initial.len
    · exact stays j earlier
    · have eq : j = initial.len := by omega
      subst j
      simpa [target] using (agrees 0).trans first
  intro a b mem k active
  have ha := closed mem (show a ∈ required (untilF a b) by simp [required])
  have hb := closed mem (show b ∈ required (untilF a b) by simp [required])
  apply Classical.byContradiction
  intro no
  have persists (j : Nat) : Member (trace (k + j)).val (untilF a b) := by
    induction j with
    | zero => exact active
    | succ j ih =>
      exact (((until_at ha hb mem (edges (k + j))).mp ih).resolve_left
        (fun hit => no ⟨k + j, by omega, hit⟩)).2
  obtain ⟨t, ht, goodAt⟩ := fair (untilF a b) mem k
  let j := initial.len + t
  have after : k ≤ j := by dsimp [j]; omega
  have atJ := persists (j - k)
  rw [show k + (j - k) = j by omega, agrees t] at atJ
  exact no ⟨j, after, (agrees t).symm ▸ goodAt mem atJ⟩


/-- Path formulas whose syntax has no strategy quantifier. -/
inductive Linear : F → Prop where
  | atom (p : Nat) : Linear (.atom p)
  | bot : Linear (.bot : F)
  | neg {a} : Linear a → Linear (neg a)
  | conj {a b} : Linear a → Linear b → Linear (conj a b)
  | next {a} : Linear a → Linear (nextTime a)
  | previous {a} : Linear a → Linear (previous a)
  | untilCase {a b} : Linear a → Linear b → Linear (untilF a b)
  | since {a b} : Linear a → Linear b → Linear (since a b)

theorem trace_subst_truth {goal : F} (trace : Nat → Vertex (tracked goal))
    (origin : ¬ Member (trace 0).val (previous top))
    (edges : ∀ k, typeEdge (trace k) (trace (k + 1)))
    (live : ∀ a b, untilF a b ∈ tracked goal → ∀ k,
      Member (trace k).val (untilF a b) → ∃ t, k ≤ t ∧ Member (trace t).val b)
    (game : Game.{u} n) (word : game.Path) (image : Nat → F)
    (atoms : ∀ p k, Member (trace k).val (image p) ↔ game.Holds (.atom p) word k)
    {f : F} (linear : Linear f) (member : f.subst image ∈ tracked goal) :
    ∀ k, Member (trace k).val (f.subst image) ↔ game.Holds f word k := by
  have atRoot (a : F) : ¬ Member (trace 0).val (previous a) :=
    no_previous_at_root _ (by simp [tracked]) origin a
  induction linear with
  | atom p => exact atoms p
  | bot =>
    intro k
    obtain ⟨v, env, _⟩ := assignment (trace k).property.2 [] (by simp)
    exact ⟨fun h => h v env, False.elim⟩
  | @neg a _ ih =>
    let A := a.subst image
    change neg A ∈ tracked goal at member
    have ha := closed member (show A ∈ required (neg A) by simp [required])
    intro k
    obtain ⟨v, env, _⟩ := assignment (trace k).property.2 [] (by simp)
    change Member (trace k).val (neg A) ↔ ¬game.Holds a word k
    rw [decides (trace k).property.1 member v env, eval_neg, ← decides (trace k).property.1 ha v env]
    exact not_congr (ih ha k)
  | @conj a b _ _ ia ib =>
    let A := a.subst image
    let B := b.subst image
    change conj A B ∈ tracked goal at member
    have ha := closed member (show A ∈ required (conj A B) by simp [required])
    have hb := closed member (show B ∈ required (conj A B) by simp [required])
    intro k
    obtain ⟨v, env, _⟩ := assignment (trace k).property.2 [] (by simp)
    change Member (trace k).val (conj A B) ↔ game.Holds a word k ∧ game.Holds b word k
    rw [decides (trace k).property.1 member v env, eval_conj,
      ← decides (trace k).property.1 ha v env, ← decides (trace k).property.1 hb v env]
    exact and_congr (ia ha k) (ib hb k)
  | @next a _ ih =>
    let A := a.subst image
    change nextTime A ∈ tracked goal at member
    have ha := closed member (show A ∈ required (nextTime A) by simp [required])
    intro k
    exact (next_at ha member (edges k)).trans (ih ha (k + 1))
  | @previous a _ ih =>
    let A := a.subst image
    change previous A ∈ tracked goal at member
    have ha := closed member (show A ∈ required (previous A) by simp [required])
    intro k
    cases k with
    | zero =>
      exact ⟨fun h => (atRoot _ h).elim, fun h => False.elim (Nat.lt_irrefl _ h.1)⟩
    | succ k =>
      change Member (trace (k + 1)).val (previous A) ↔ 0 < k + 1 ∧ game.Holds a word k
      exact (previous_at ha member (edges k)).trans
        ((ih ha k).trans ⟨fun h => ⟨Nat.zero_lt_succ _, h⟩, And.right⟩)
  | @untilCase a b _ _ ia ib =>
    let A := a.subst image
    let B := b.subst image
    change untilF A B ∈ tracked goal at member
    have ha := closed member (show A ∈ required (untilF A B) by simp [required])
    have hb := closed member (show B ∈ required (untilF A B) by simp [required])
    intro k
    refine (until_truth _ _ _ (fun j => until_at ha hb member (edges j)) (live A B member) k).trans ?_
    change (∃ t, k ≤ t ∧ Member (trace t).val B ∧
      ∀ j, k ≤ j → j < t → Member (trace j).val A) ↔
      ∃ t, k ≤ t ∧ game.Holds b word t ∧ ∀ j, k ≤ j → j < t → game.Holds a word j
    constructor
    · rintro ⟨t, ht, right, left⟩
      exact ⟨t, ht, (ib hb t).mp right, fun j hj endBefore => (ia ha j).mp (left j hj endBefore)⟩
    · rintro ⟨t, ht, right, left⟩
      exact ⟨t, ht, (ib hb t).mpr right, fun j hj endBefore => (ia ha j).mpr (left j hj endBefore)⟩
  | @since a b _ _ ia ib =>
    let A := a.subst image
    let B := b.subst image
    change since A B ∈ tracked goal at member
    have ha := closed member (show A ∈ required (since A B) by simp [required])
    have hb := closed member (show B ∈ required (since A B) by simp [required])
    have hy := closed member (show previous (since A B) ∈ required (since A B) by simp [required])
    intro k
    change Member (trace k).val (since A B) ↔ game.Holds (since a b) word k
    induction k with
    | zero =>
      unfold Game.Holds
      rw [since_at ha hb member hy, Game.since_unfold]
      refine or_congr (ib hb 0) (and_congr (ia ha 0) ?_)
      exact ⟨fun h => (atRoot _ h).elim, fun h => False.elim (Nat.lt_irrefl _ h.1)⟩
    | succ k ih =>
      unfold Game.Holds
      rw [since_at ha hb member hy, Game.since_unfold]
      refine or_congr (ib hb _) (and_congr (ia ha _) ?_)
      change Member (trace (k + 1)).val (previous (since A B)) ↔
        0 < k + 1 ∧ game.Holds (since a b) word k
      exact (previous_at member hy (edges k)).trans
        (ih.trans ⟨fun h => ⟨Nat.zero_lt_succ _, h⟩, And.right⟩)

theorem trace_truth {goal : F} (trace : Nat → Vertex (tracked goal))
    (origin : ¬ Member (trace 0).val (previous top))
    (edges : ∀ k, typeEdge (trace k) (trace (k + 1)))
    (live : ∀ a b, untilF a b ∈ tracked goal → ∀ k,
      Member (trace k).val (untilF a b) → ∃ t, k ≤ t ∧ Member (trace t).val b)
    (game : Game.{u} n) (word : game.Path)
    (atoms : ∀ p k, Member (trace k).val (.atom p) ↔ game.Holds (.atom p) word k)
    {f : F} (linear : Linear f) (member : f ∈ tracked goal) :
    ∀ k, Member (trace k).val f ↔ game.Holds f word k := by
  simpa using trace_subst_truth trace origin edges live game word Expr.atom atoms linear
    (by simpa using member)

/-- A countable deterministic concurrent game reading the constructed trace. -/
def traceGame {goal : F} (trace : Nat → Vertex (tracked goal)) : Game.{u} n where
  State := ULift.{u} Nat
  nonemptyState := ⟨⟨0⟩⟩
  Action := fun _ _ => PUnit
  nonemptyAction := fun _ _ => ⟨PUnit.unit⟩
  outcome := fun state _ => ⟨state.down + 1⟩
  value := fun p state => Member (trace state.down).val (.atom p)

def tracePath {goal : F} (trace : Nat → Vertex (tracked goal)) : (traceGame.{u} trace).Path :=
  ⟨fun k => ⟨k⟩, fun _ => ⟨fun _ => PUnit.unit, rfl⟩⟩

theorem periodic_model_of_consistent {f : F} (linear : Linear f) (consistent : Consistent f) :
    ∃ (game : Game.{u} n) (word : game.Path) (k : Nat), game.Holds f word k ∧
      UltimatelyPeriodic (fun t p => game.value p (word.val t)) := by
  have trackedF : f ∈ tracked f :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (self_in_support f)))
  obtain ⟨target, both⟩ := choose_initial (tracked f) consistent
  obtain ⟨v, hv, _⟩ := assignment both [] (by simp)
  have hit : Member target.val f := (decides target.property.1 trackedF v hv.2).mpr hv.1
  obtain ⟨root, rootOrigin, initial, last⟩ := reaches_from_origin target
  obtain ⟨trace, stays, first, edges, periodic, live⟩ := fair_extend f initial
  let k := initial.len
  have atTarget : trace k = target := (stays k (Nat.le_refl _)).trans last
  have origin : ¬ Member (trace 0).val (previous top) := first ▸ rootOrigin
  exact ⟨traceGame trace, tracePath trace, k,
    (trace_truth trace origin edges live (traceGame trace) (tracePath trace)
      (fun _ _ => Iff.rfl) linear trackedF k).mp (atTarget ▸ hit),
    periodic.map (fun v p => Member v.val (.atom p))⟩

theorem model_of_consistent {f : F} (linear : Linear f) (consistent : Consistent f) :
    ∃ (game : Game.{u} n) (word : game.Path) (k : Nat), game.Holds f word k := by
  obtain ⟨game, word, k, hit, _⟩ := periodic_model_of_consistent.{u} linear consistent
  exact ⟨game, word, k, hit⟩

/-- Weak completeness of the original fixed-template calculus on its full
linear fragment, including both past operators and both future operators. -/
theorem complete {f : F} (linear : Linear f) (valid : Valid.{u} f) : Proves f := by
  classical
  apply Classical.byContradiction
  intro no
  have consistent : Consistent (neg f) :=
    fun h => no (fromOne h (by simp))
  obtain ⟨game, word, k, fails⟩ := model_of_consistent.{u} (Linear.neg linear) consistent
  exact fails (valid game word k)


/-- A valid linear template can be instantiated by arbitrary path formulas,
without adding a path-substitution rule to the calculus. -/
theorem complete_subst {f : F} (linear : Linear f) (valid : Valid.{u} f)
    (image : Nat → F) : Proves (f.subst image) := by
  classical
  apply Classical.byContradiction
  intro no
  let goal := neg (f.subst image)
  have consistent : Consistent goal := fun double => no (fromOne double (by simp [goal]))
  have listed : goal ∈ tracked goal :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (self_in_support goal)))
  obtain ⟨target, both⟩ := choose_initial (tracked goal) consistent
  obtain ⟨v, hv, _⟩ := assignment both [] (by simp)
  have hit : Member target.val goal := (decides target.property.1 listed v hv.2).mpr hv.1
  obtain ⟨root, rootOrigin, initial, last⟩ := reaches_from_origin target
  obtain ⟨trace, stays, first, edges, _, live⟩ := fair_extend goal initial
  have atTarget : trace initial.len = target := (stays _ (Nat.le_refl _)).trans last
  have origin : ¬ Member (trace 0).val (previous top) := first ▸ rootOrigin
  let game : Game.{u} n := { traceGame trace with
    value := fun p state => Member (trace state.down).val (image p) }
  let word : game.Path := ⟨fun k => ⟨k⟩, fun _ => ⟨fun _ => PUnit.unit, rfl⟩⟩
  have fails := (trace_subst_truth trace origin edges live game word image
    (fun _ _ => Iff.rfl) (Linear.neg linear) listed initial.len).mp (atTarget ▸ hit)
  exact fails (valid game word _)

/-- Evaluate Boolean structure with semantic truth as the valuation of leaves. -/
theorem eval_holds (g : Game.{u} n) (w : g.Path) (k : Nat) (f : Formula n) :
    eval (fun a => g.Holds a w k) f ↔ g.Holds f w k := by
  induction f with
  | neg a ih => exact not_congr ih
  | conj a b ia ib => exact and_congr ia ib
  | _ => exact Iff.rfl

end ATLstarPast.LinearCompleteness







