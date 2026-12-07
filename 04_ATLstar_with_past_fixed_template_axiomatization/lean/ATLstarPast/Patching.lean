import ATLstarPast.Continuations

namespace ATLstarPast.Game

universe u
variable {n : Nat} (game : Game.{u} n)

/-- Once a finite history is assigned a continuation, use that continuation
    for every extension. The continuation starts at the marked state. -/
def scanPatch
    (table : List game.State → game.State → Option game.Strategy)
    (original : game.Strategy) (seen rest : List game.State)
    (current : game.State) : game.Joint current :=
  match rest with
  | [] =>
    match table seen current with
    | none => original seen current
    | some continuation => continuation [] current
  | state :: tail =>
    match table seen state with
    | none => scanPatch table original (seen ++ [state]) tail current
    | some continuation => continuation (state :: tail) current

def patch (table : List game.State → game.State → Option game.Strategy)
    (original : game.Strategy) : game.Strategy :=
  fun past state => game.scanPatch table original [] past state

theorem scan_skip
    (table : List game.State → game.State → Option game.Strategy)
    (original : game.Strategy) (seen passed rest : List game.State) (current : game.State)
    (quiet : ∀ i (hi : i < passed.length),
      table (seen ++ passed.take i) passed[i] = none) :
    game.scanPatch table original seen (passed ++ rest) current =
      game.scanPatch table original (seen ++ passed) rest current := by
  induction passed generalizing seen with
  | nil => simp
  | cons state tail ih =>
    have notMarked := quiet 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at notMarked
    rw [List.cons_append, scanPatch, notMarked]
    rw [ih]
    · simp
    · intro i hi
      have prev := quiet (i + 1) (by simpa using hi)
      change table (seen ++ state :: tail.take i) tail[i] = none at prev
      simpa [List.append_assoc] using prev

theorem earlier_take (word : Nat → game.State) {start finish i : Nat}
    (hi : i ≤ finish - start) :
    (game.earlier word start finish).take i = game.earlier word start (start + i) := by
  by_cases ht : start ≤ finish
  · have split := game.earlier_append word (show start ≤ start + i by omega)
        (show start + i ≤ finish by omega)
    have hLen : (game.earlier word start (start + i)).length = i := by simp
    rw [split]
    have takeLeft (left right : List game.State) (len : left.length = i) :
        (left ++ right).take i = left := by
      subst i
      exact List.take_left
    exact takeLeft _ _ hLen
  · have hi0 : i = 0 := by omega
    subst i
    simp

theorem scan_skip_history
    (table : List game.State → game.State → Option game.Strategy) (original : game.Strategy)
    (word : game.Path) {start cut current : Nat} (before : start ≤ cut) (after : cut ≤ current)
    (quiet : ∀ t, start ≤ t → t < cut → table (game.earlier word.val start t) (word.val t) = none) :
    game.patch table original (game.earlier word.val start current) (word.val current) =
      game.scanPatch table original (game.earlier word.val start cut)
        (game.earlier word.val cut current) (word.val current) := by
  rw [patch, game.earlier_append word.val before after]
  have h := game.scan_skip table original [] (game.earlier word.val start cut)
    (game.earlier word.val cut current) (word.val current) (fun i hi => ?_)
  · simpa using h
  · simp only [List.nil_append, game.earlier_take word.val
      (show i ≤ cut - start from by rw [game.earlier_length] at hi; omega),
      game.earlier_get]
    exact quiet (start + i) (by omega) (by rw [game.earlier_length] at hi; omega)

theorem patch_unmarked
    (table : List game.State → game.State → Option game.Strategy) (original : game.Strategy)
    (word : game.Path) {start current : Nat} (time : start ≤ current)
    (quiet : ∀ t, start ≤ t → t ≤ current →
      table (game.earlier word.val start t) (word.val t) = none) :
    game.patch table original (game.earlier word.val start current) (word.val current) =
      original (game.earlier word.val start current) (word.val current) := by
  rw [game.scan_skip_history table original word time (Nat.le_refl _)
        (fun t ht ht' => quiet t ht (Nat.le_of_lt ht')),
      game.earlier_self, scanPatch, quiet current time (Nat.le_refl _)]

theorem patch_marked
    (table : List game.State → game.State → Option game.Strategy) (original : game.Strategy)
    (word : game.Path) {start cut current : Nat} (before : start ≤ cut) (after : cut ≤ current)
    (quiet : ∀ t, start ≤ t → t < cut → table (game.earlier word.val start t) (word.val t) = none)
    {continuation : game.Strategy}
    (marked : table (game.earlier word.val start cut) (word.val cut) = some continuation) :
    game.patch table original (game.earlier word.val start current) (word.val current) =
      continuation (game.earlier word.val cut current) (word.val current) := by
  rw [game.scan_skip_history table original word before after quiet]
  by_cases eq : cut = current
  · subst current
    rw [game.earlier_self, scanPatch, marked]
  · have ht : cut + 1 ≤ current := by omega
    have split := game.earlier_append word.val (show cut ≤ cut + 1 by omega) ht
    rw [game.earlier_one] at split
    rw [split, List.singleton_append, scanPatch, marked]

theorem restrict_patch_outcome {table : List game.State → game.State → Option game.Strategy}
    {original : game.Strategy} {root word : game.Path} {C : Coalition n}
    {start cut : Nat} (before : start ≤ cut)
    (h : game.Outcome root start C (game.patch table original) word)
    (quiet : ∀ t, start ≤ t → t < cut → table (game.earlier word.val start t) (word.val t) = none)
    {continuation : game.Strategy}
    (marked : table (game.earlier word.val start cut) (word.val cut) = some continuation) :
    game.Outcome word cut C continuation word := by
  refine ⟨SameHistory.refl game _ _, fun k hk => ?_⟩
  obtain ⟨move, agrees, edge⟩ := h.2 k (Nat.le_trans before hk)
  refine ⟨move, fun i hi => ?_, edge⟩
  rw [← game.patch_marked table original word before hk quiet marked]
  exact agrees i hi

theorem patch_outcome_original {table : List game.State → game.State → Option game.Strategy}
    {original : game.Strategy} {root word : game.Path} {C : Coalition n}
    {start : Nat}
    (h : game.Outcome root start C (game.patch table original) word)
    (quiet : ∀ t, start ≤ t → table (game.earlier word.val start t) (word.val t) = none) :
    game.Outcome root start C original word := by
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨move, agrees, edge⟩ := h.2 k hk
  refine ⟨move, fun i hi => ?_, edge⟩
  rw [← game.patch_unmarked table original word hk (fun t ht _ => quiet t ht)]
  exact agrees i hi

end ATLstarPast.Game



