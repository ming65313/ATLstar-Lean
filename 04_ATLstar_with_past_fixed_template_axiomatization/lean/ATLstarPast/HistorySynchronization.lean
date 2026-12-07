import ATLstarPast.LinearWords

/-! A joint prefix for a nonempty family of separated linear objectives.
Every future witness may retain its own periodic tail. -/
namespace ATLstarPast.HistorySynchronization
open Expr LinearWords LinearCompleteness CanonicalTypes CanonicalWalk
variable {n : Nat} {I : Type}
local notation "F" => Formula n

private theorem linear_cube {ids : List Nat} {root : F}
    (cube : root ∈ cubes (ids.map atom)) : Linear root := by
  induction ids generalizing root with
  | nil =>
    have eq : root = top := List.mem_singleton.mp cube
    rw [eq]
    exact .neg .bot
  | cons p ids ih =>
    obtain ⟨d, hd, rfl | rfl⟩ := mem_cubes.mp cube
    · exact .conj (.atom p) (ih hd)
    · exact .conj (.neg (.atom p)) (ih hd)

private def startWith (root : Nat → Prop) (word : Word) : Word :=
  fun j => if j = 0 then root else word j

private theorem startWith_periodic {w : Word} (periodic : UltimatelyPeriodic w) (root : Nat → Prop) :
    UltimatelyPeriodic (startWith root w) := by
  obtain ⟨first, period, positive, same⟩ := periodic
  refine ⟨first + 1, period, positive, fun j hj => ?_⟩
  simpa [startWith, show j ≠ 0 by omega, show j + period ≠ 0 by omega] using same j (by omega)

private theorem splice_periodic (before : Word) {after : Word}
    (periodic : UltimatelyPeriodic after) (cut : Nat) :
    UltimatelyPeriodic (splice before after cut) := by
  obtain ⟨first, period, positive, same⟩ := periodic
  refine ⟨cut + first, period, positive, fun j hj => ?_⟩
  have fold : j + period - cut = (j - cut) + period := by omega
  simpa [splice, show ¬ j < cut by omega, show ¬ j + period < cut by omega, fold] using
    same (j - cut) (by omega)

/-- If each future profile is separately consistent with the same past test
and current atom description, there are witnesses for all profiles sharing
one entire finite prefix. No agreement outside the tracked atoms is required
of the input witnesses. -/
theorem synchronized (sample : I) {past root : F} (pastOnly : PurePast past)
    (ids : List Nat) (cube : root ∈ cubes (ids.map atom))
    (target : I → F) (future : ∀ i, PastMonitor.Future (target i))
    (covered : ∀ i p, p ∈ atoms (target i) → p ∈ ids)
    (each : ∀ i, Consistent (conj past (conj root (target i)))) :
    ∃ (cut : Nat) (before : Word) (witnesses : I → Word),
      holds before past cut ∧ holds before root cut ∧
      ∀ i, (∀ j, j ≤ cut → witnesses i j = before j) ∧
        holds (witnesses i) past cut ∧ holds (witnesses i) (target i) cut ∧
        UltimatelyPeriodic (witnesses i) := by
  classical
  have existsWord (i : I) : ∃ w : Word, ∃ k,
      holds w (conj past (conj root (target i))) k ∧ UltimatelyPeriodic w := by
    have shape := Linear.conj (pastOnly.linear) (Linear.conj (linear_cube cube) (future_linear (future i)))
    obtain ⟨game, path, k, satisfied, periodic⟩ := periodic_model_of_consistent.{0} shape (each i)
    exact ⟨observe game path, k, (observe_correct game path shape k).mpr satisfied, periodic⟩
  let words : I → Word := fun i => (existsWord i).choose
  let point : I → Nat := fun i => (existsWord i).choose_spec.choose
  have data (i : I) : holds (words i) (conj past (conj root (target i))) (point i) ∧
      UltimatelyPeriodic (words i) := (existsWord i).choose_spec.choose_spec
  let cut := point sample
  let before := words sample
  have pastHit : holds before past cut := (data sample).1.1
  have rootHit : holds before root cut := (data sample).1.2.1
  let continuation (i : I) : Word :=
    startWith (before cut) (fun k => words i (point i + k))
  let answer (i : I) := splice before (continuation i) cut
  have sameAtoms (i : I) (p : Nat) (mem : p ∈ ids) :
      before cut p ↔ words i (point i) p := by
    have inCube : (.atom p : F) ∈ ids.map atom := List.mem_map.mpr ⟨p, mem, rfl⟩
    have first := decides cube inCube _ ((eval_word before cut root).mpr rootHit)
    have other := decides cube inCube _ ((eval_word (words i) (point i) root).mpr (data i).1.2.1)
    exact first.symm.trans other
  refine ⟨cut, before, answer, pastHit, rootHit, fun i => ?_⟩
  have pastStill : holds (answer i) past cut :=
    (past_of_splice pastOnly (fun p _ => by simp [continuation, startWith])).mpr pastHit
  have continuationHit : holds (continuation i) (target i) 0 := by
    let right : Word := fun k => words i (point i + k)
    have base := (future_shift (words i) (point i) (future i) 0).mpr
      (by simpa using (data i).1.2.2)
    apply (congruent (future_linear (future i)) (w := continuation i) (v := right) ?_ 0).mpr base
    intro j p member
    cases j with
    | zero => simpa [continuation, startWith, right] using sameAtoms i p (covered i p member)
    | succ j => simp [continuation, startWith, right]
  refine ⟨fun j hj => ?_, pastStill, (future_of_splice (future i)).mpr continuationHit,
    splice_periodic before (startWith_periodic ((data i).2.drop (point i)) _) cut⟩
  by_cases strict : j < cut
  · simp [answer, splice, strict]
  · have eq : j = cut := by omega
    subst j
    simp [answer, splice, continuation, startWith]

end ATLstarPast.HistorySynchronization

