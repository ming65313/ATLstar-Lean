import ATLstarPast.LinearWords

/-! Finite deterministic reading of an ultimately periodic word. -/
namespace ATLstarPast.LinearWords
open CanonicalWalk

structure Lasso (word : Word) where
  first : Nat
  period : Nat
  positive : 0 < period
  repeats : ∀ k, first ≤ k → word (k + period) = word k

noncomputable def Lasso.ofPeriodic {word : Word} (h : UltimatelyPeriodic word) : Lasso word :=
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩

namespace Lasso
variable {word : Word} (L : Lasso word)

def limit : Nat := L.first + L.period

def index (k : Nat) : Fin L.limit :=
  ⟨if k < L.first then k else L.first + (k - L.first) % L.period, by
    split
    · unfold limit; omega
    · have bound := Nat.mod_lt (k - L.first) L.positive
      unfold limit
      omega⟩

def advance (i : Fin L.limit) : Fin L.limit := L.index (i.val + 1)

theorem index_succ (k : Nat) : L.index (k + 1) = L.advance (L.index k) := by
  change L.index (k + 1) = L.index ((L.index k).val + 1)
  by_cases before : k < L.first
  · have eq : (L.index k).val = k := ite_eq_left before
    rw [eq]
  · have after : L.first ≤ k := by omega
    let d := k - L.first
    have phaseEq : (L.index k).val = L.first + d % L.period := ite_eq_right before
    rw [phaseEq]
    apply Fin.ext
    change (if k + 1 < L.first then k + 1 else L.first + (k + 1 - L.first) % L.period) =
      (if L.first + d % L.period + 1 < L.first then L.first + d % L.period + 1
        else L.first + (L.first + d % L.period + 1 - L.first) % L.period)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show k + 1 - L.first = d + 1 by dsimp [d]; omega]
    rw [show L.first + d % L.period + 1 - L.first = d % L.period + 1 by omega]
    rw [Nat.mod_add_mod]


private theorem modulo_reads (j : Nat) :
    word (L.first + j % L.period) = word (L.first + j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases inside : j < L.period
    · rw [Nat.mod_eq_of_lt inside]
    · have step := ih (j - L.period) (by have pos := L.positive; omega)
      have same : j % L.period = (j - L.period) % L.period := Nat.mod_eq_sub_mod (by omega)
      have unroll : L.first + j = L.first + (j - L.period) + L.period := by omega
      exact (congrArg (fun offset => word (L.first + offset)) same).trans
        (step.trans ((L.repeats _ (by omega)).symm.trans (congrArg word unroll.symm)))

theorem reads (k : Nat) : word (L.index k).val = word k := by
  by_cases before : k < L.first
  · have eq : (L.index k).val = k := ite_eq_left before
    rw [eq]
  · have split : L.first + (k - L.first) = k := by omega
    have indexEq : (L.index k).val = L.first + (k - L.first) % L.period := ite_eq_right before
    rw [indexEq, L.modulo_reads, split]


end Lasso
end ATLstarPast.LinearWords


