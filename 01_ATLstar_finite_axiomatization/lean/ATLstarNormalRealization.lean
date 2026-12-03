import ATLstarWitnessNormalForm
import ATLstarRestoreTruth

/-! Reduce the outstanding finite-model theorem to the exact fragment (c-6.7). -/
namespace ATLstar.StrategicGoal
open Formula BooleanReasoning ModalDerivations
universe u
variable {n : Nat}
local notation "F" => Formula n

theorem IsBoolean.state {a : F} (h : IsBoolean a) : a.isState=true := by
  induction a with
  | atom | bot => rfl
  | can | nextTime | untilF => cases h
  | neg a ih => exact ih h
  | conj a b ia ib => exact Bool.and_eq_true_iff.mpr ⟨ia h.1,ib h.2⟩

def normalForm (b localPart pathPart : F) := conj b (conj (ag localPart) (ag pathPart))

theorem normalForm_state {b : F} (h : IsBoolean b) (l f : F) : (normalForm b l f).isState=true :=
  Bool.and_eq_true_iff.mpr ⟨h.state,rfl⟩

theorem normalized_state (ctx : List Nat) (a : F) (state : a.isState=true) (consistent : Consistent a) :
    ∃ b gs, Reduction ctx a b gs ∧ IsBoolean b ∧ IsLocal (localRules gs) ∧
      (pathRules gs).PureLTL ∧ Consistent (normalForm b (localRules gs) (pathRules gs)) := by
  obtain ⟨b,gs,r,plain,h⟩ := normalize_state ctx a state consistent
  have forward : Entails (conditions gs top) (obligations gs) := from_one (collect_witnesses gs)
    (fun _ eq => (eval_imp ..).mpr ((eval_iffF ..).mp eq).mp)
  exact ⟨b,gs,r,plain,local_syntax gs,path_pure gs,h.consequence
    (pair_under (entails_left ..) (chain (entails_right ..) forward))⟩

theorem Reduction.restore_normal {ctx a b gs} (r : Reduction (n:=n) ctx a b gs) (M : CGS.{u} n)
    (s : M.State) (h : M.StateHolds (normalForm b (localRules gs) (pathRules gs)) s) : M.StateHolds a s := by
  let w := M.fromState s
  have equivalence := provable_valid (collect_witnesses gs) M w 0
  have all := ((M.holds_iff ..).mp equivalence).mpr h.2
  exact r.restore_state M s ⟨h.1,all⟩

def NormalFormRealization (n : Nat) : Prop :=
  ∀ b l f : Formula n, IsBoolean b → IsLocal l → f.PureLTL → Consistent (normalForm b l f) →
    ∃ M : CGS.{u} n, M.IsFinite ∧ ∃ s, M.StateHolds (normalForm b l f) s

theorem finite_state_iff_normal_form :
    FiniteStateRealization.{u} n ↔ NormalFormRealization.{u} n := by
  constructor
  · intro realizes b l f plain _ _ h
    exact realizes _ (normalForm_state plain l f) h
  · intro realizes a state consistent
    obtain ⟨b,gs,r,plain,localOK,pure,normalized⟩ := normalized_state [] a state consistent
    obtain ⟨M,finite,s,atState⟩ := realizes b _ _ plain localOK pure normalized
    exact ⟨M,finite,s,r.restore_normal M s atState⟩

theorem mainClaim_of_normal_form_realization
    (models : ∀ n, 0<n → NormalFormRealization.{u} n) : MainClaim.{u} :=
  mainClaim_of_finite_realization (fun n hn => finite_state_iff_normal_form.mpr (models n hn))

end ATLstar.StrategicGoal
