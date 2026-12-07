import ATLstarPast.LinearCompleteness
import ATLstarPast.PastMonitor

/-! Word semantics for the linear objectives in the flat strategic fragment. -/
namespace ATLstarPast.LinearWords
open Expr LinearCompleteness
variable {n : Nat}
local notation "F" => Formula n

abbrev Word := Nat → Nat → Prop

def atoms : F → List Nat
  | .atom p => [p]
  | .bot => []
  | .neg a | .nextTime a | .previous a | .can _ a => atoms a
  | .conj a b | .untilF a b | .since a b => atoms a ++ atoms b

def holds (w : Word) : F → Nat → Prop
  | .atom p, t => w t p
  | .bot, _ => False
  | .neg a, t => ¬ holds w a t
  | .conj a b, t => holds w a t ∧ holds w b t
  | .nextTime a, t => holds w a (t + 1)
  | .untilF a b, t =>
      ∃ j, t ≤ j ∧ holds w b j ∧ ∀ i, t ≤ i → i < j → holds w a i
  | .previous a, t => 0 < t ∧ holds w a (t - 1)
  | .since a b, t =>
      ∃ j, j ≤ t ∧ holds w b j ∧ ∀ i, j < i → i ≤ t → holds w a i
  | .can _ _, _ => False

universe u
variable (g : Game.{u} n)

def observe (path : g.Path) : Word := fun k p => g.value p (path.val k)

theorem observe_correct (path : g.Path) {f : F} (linear : Linear f) (k : Nat) :
    holds (observe g path) f k ↔ g.Holds f path k := by
  induction linear generalizing k with
  | atom | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih k)
  | conj _ _ ia ib => exact and_congr (ia k) (ib k)
  | next _ ih => exact ih (k + 1)
  | previous _ ih => exact and_congr Iff.rfl (ih (k - 1))
  | untilCase _ _ ia ib =>
    simp only [holds, Game.Holds, Game.HoldsWith, ia, ib]
  | since _ _ ia ib =>
    simp only [holds, Game.Holds, Game.HoldsWith, ia, ib]

theorem congruent {w v : Word} {f : F} (linear : Linear f)
    (same : ∀ t p, p ∈ atoms f → (w t p ↔ v t p)) :
    ∀ k, holds w f k ↔ holds v f k := by
  induction linear with
  | atom p => exact fun k => same k p (by simp [atoms])
  | bot => exact fun _ => Iff.rfl
  | neg _ ih => exact fun k => not_congr (ih same k)
  | next _ ih => exact fun k => ih same (k + 1)
  | previous _ ih => exact fun k => and_congr Iff.rfl (ih same (k - 1))
  | conj _ _ ia ib =>
    intro k
    exact and_congr (ia (fun t p mem => same t p (List.mem_append_left _ mem)) k)
      (ib (fun t p mem => same t p (List.mem_append_right _ mem)) k)
  | @untilCase a b _ _ ia ib =>
    have left := ia (fun t p mem => same t p (List.mem_append_left _ mem))
    have right := ib (fun t p mem => same t p (List.mem_append_right _ mem))
    intro k
    simp only [holds, left, right]
  | @since a b _ _ ia ib =>
    have left := ia (fun t p mem => same t p (List.mem_append_left _ mem))
    have right := ib (fun t p mem => same t p (List.mem_append_right _ mem))
    intro k
    simp only [holds, left, right]

theorem future_linear {f : F} (h : PastMonitor.Future f) : Linear f := by
  induction h with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib
  | next _ ih => exact .next ih
  | untilCase _ _ ia ib => exact .untilCase ia ib

theorem future_shift (word : Word) (start : Nat) {f : F} (h : PastMonitor.Future f) :
    ∀ k, holds (fun j => word (start + j)) f k ↔ holds word f (start + k) := by
  induction h with
  | atom | bot => exact fun _ => Iff.rfl
  | neg _ ih => exact fun k => not_congr (ih k)
  | conj _ _ ia ib => exact fun k => and_congr (ia k) (ib k)
  | next _ ih => exact fun k => ih (k + 1)
  | @untilCase a b _ _ ia ib =>
    intro k
    simp only [holds, ia, ib]
    constructor
    · rintro ⟨j, hj, hit, prior⟩
      refine ⟨start + j, by omega, hit, fun i hi hj' => ?_⟩
      have known := prior (i - start) (by omega) (by omega)
      simpa only [show start + (i - start) = i by omega] using known
    · rintro ⟨j, hj, hit, prior⟩
      refine ⟨j - start, by omega, ?_, fun i hi hj' => prior (start + i) (by omega) (by omega)⟩
      simpa only [show start + (j - start) = j by omega] using hit

theorem future_periodic_word {f : F} (future : PastMonitor.Future f)
    (consistent : CanonicalTypes.Consistent f) :
    ∃ w : Word, holds w f 0 ∧ CanonicalWalk.UltimatelyPeriodic w := by
  obtain ⟨game, path, k, hit, periodic⟩ := periodic_model_of_consistent.{0} (future_linear future) consistent
  have atK := (observe_correct game path (future_linear future) k).mpr hit
  exact ⟨fun j => observe game path (k + j),
    (future_shift (observe game path) k future 0).mpr (by simpa using atK), periodic.drop k⟩

theorem eval_word (w : Word) (k : Nat) (f : F) :
    BooleanReasoning.eval (fun a => holds w a k) f ↔ holds w f k := by
  induction f with
  | neg a ih => exact not_congr ih
  | conj a b ia ib => exact and_congr ia ib
  | _ => exact Iff.rfl


/-- Pure past over propositions. Unlike arbitrary linear formulas with past,
these tests are decided by the finite word ending at the evaluation point. -/
inductive PurePast : F → Prop where
  | atom (p : Nat) : PurePast (.atom p)
  | bot : PurePast bot
  | neg {a} : PurePast a → PurePast (neg a)
  | both {a b} : PurePast a → PurePast b → PurePast (conj a b)
  | prior {a} : PurePast a → PurePast (previous a)
  | since {a b} : PurePast a → PurePast b → PurePast (since a b)

theorem PurePast.linear {f : F} (past : PurePast f) : Linear f := by
  induction past with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | both _ _ ia ib => exact .conj ia ib
  | prior _ ih => exact .previous ih
  | since _ _ ia ib => exact .since ia ib

theorem past_congruent {w v : Word} {f : F} (past : PurePast f) :
    ∀ k, (∀ j, j ≤ k → ∀ p, p ∈ atoms f → (w j p ↔ v j p)) →
      (holds w f k ↔ holds v f k) := by
  induction past with
  | atom p => exact fun k equal => equal k (Nat.le_refl _) p (by simp [atoms])
  | bot => exact fun _ _ => Iff.rfl
  | neg _ ih => exact fun k equal => not_congr (ih k equal)
  | both _ _ ia ib =>
    intro k equal
    exact and_congr (ia k (fun j le p mem => equal j le p (List.mem_append_left _ mem)))
      (ib k (fun j le p mem => equal j le p (List.mem_append_right _ mem)))
  | prior _ ih =>
    intro k equal
    exact and_congr Iff.rfl (ih (k - 1) (fun j le p mem => equal j (by omega) p mem))
  | @since a b _ _ ia ib =>
    intro k equal
    have left (j) (le : j ≤ k) := ia j
      (fun i hi p mem => equal i (Nat.le_trans hi le) p (List.mem_append_left _ mem))
    have right (j) (le : j ≤ k) := ib j
      (fun i hi p mem => equal i (Nat.le_trans hi le) p (List.mem_append_right _ mem))
    change (∃ j, j ≤ k ∧ holds w b j ∧ ∀ i, j < i → i ≤ k → holds w a i) ↔
      ∃ j, j ≤ k ∧ holds v b j ∧ ∀ i, j < i → i ≤ k → holds v a i
    constructor
    · rintro ⟨j, hj, hit, prior⟩
      exact ⟨j, hj, (right j hj).mp hit, fun i lo hi => (left i hi).mp (prior i lo hi)⟩
    · rintro ⟨j, hj, hit, prior⟩
      exact ⟨j, hj, (right j hj).mpr hit, fun i lo hi => (left i hi).mpr (prior i lo hi)⟩

/-- Preserve the strict prefix and use the second word from the switch on. -/
def splice (before after : Word) (cut : Nat) : Word :=
  fun j => if j < cut then before j else after (j - cut)

theorem suffix_of_splice (before after : Word) (cut : Nat) :
    (fun j => splice before after cut (cut + j)) = after := by
  funext j
  simp [splice, show ¬ cut + j < cut by omega]

theorem past_of_splice {before after : Word} {cut : Nat} {f : F} (past : PurePast f)
    (aligned : ∀ p ∈ atoms f, before cut p ↔ after 0 p) :
    holds (splice before after cut) f cut ↔ holds before f cut := by
  apply past_congruent past cut
  intro j le p mem
  by_cases strict : j < cut
  · simp [splice, strict]
  · have eq : j = cut := by omega
    subst j
    simpa [splice] using (aligned p mem).symm

theorem future_of_splice {before after : Word} {cut : Nat} {f : F} (future : PastMonitor.Future f) :
    holds (splice before after cut) f cut ↔ holds after f 0 := by
  have shifted := future_shift (splice before after cut) cut future 0
  rw [suffix_of_splice] at shifted
  simpa using shifted.symm

/-- Every selected future can be attached after the same pure-past witness;
the conjunction is read at their shared position. -/
theorem splice_separated {before after : Word} {cut : Nat} {a b : F}
    (past : PurePast a) (future : PastMonitor.Future b)
    (aligned : ∀ p ∈ atoms a, before cut p ↔ after 0 p) :
    holds (splice before after cut) (conj a b) cut ↔ holds before a cut ∧ holds after b 0 :=
  and_congr (past_of_splice past aligned) (future_of_splice future)

end ATLstarPast.LinearWords




