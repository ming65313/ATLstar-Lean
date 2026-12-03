import ATLstarModalDerivations

/-! Finite conjunctions and AG in the full object calculus. -/
namespace ATLstar.ModalDerivations
open Formula BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n
abbrev Entails (a b : F) := Provable (imp a b)

theorem eval_andList (v : F → Prop) (xs : List F) :
    eval v (andList xs) ↔ ∀ f∈xs,eval v f := by
  induction xs with
  | nil => simp [andList]
  | cons a xs ih =>
    cases xs with
    | nil => simp [andList]
    | cons b bs => simp only [andList,eval_conj,List.forall_mem_cons] at ih ⊢; exact and_congr Iff.rfl ih

theorem project_item {xs : List F} {f : F} (mem : f∈xs) : Entails (andList xs) f :=
  object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => (eval_andList ..).mp h f mem))

theorem entails_self (a : F) : Entails a a := object_tautology _ (by simp)
theorem entails_top (a : F) : Entails a top := object_tautology _ (by simp)
theorem entails_left (a b : F) : Entails (conj a b) a := object_tautology _ (fun _ => (eval_imp ..).mpr And.left)
theorem entails_right (a b : F) : Entails (conj a b) b := object_tautology _ (fun _ => (eval_imp ..).mpr And.right)

theorem pair_under {s a b : F} (pa : Entails s a) (pb : Entails s b) : Entails s (conj a b) :=
  from_two pa pb (fun _ ha hb => (eval_imp ..).mpr (fun h => ⟨(eval_imp ..).mp ha h,(eval_imp ..).mp hb h⟩))

theorem under_theorem (s : F) {a : F} (pr : Provable a) : Entails s a :=
  from_one pr (fun _ h => (eval_imp ..).mpr (fun _ => h))

theorem map_AG {a b : F} (h : Entails a b) : Entails (ag a) (ag b) := map_A (map_G h)

theorem combine_AG (a b : F) : Entails (conj (ag a) (ag b)) (ag (conj a b)) :=
  chain (combine_A (always a) (always b)) (map_A (combine_G a b))

theorem ag_list {s : F} (xs : List F) (each : ∀ f∈xs,Entails s (ag f)) : Entails s (ag (andList xs)) := by
  induction xs with
  | nil => exact under_theorem _ (nec_A (nec_G (.base .p4 bot bot bot 0 0 rfl)))
  | cons a xs ih =>
    cases xs with
    | nil => exact each a (by simp)
    | cons b bs =>
      have rest := ih (fun f mem => each f (List.mem_cons_of_mem _ mem))
      exact chain (pair_under (each a (by simp)) rest) (combine_AG ..)

theorem ag_all_forward (a : F) : Entails (ag (allPaths a)) (ag a) :=
  from_one (ag_all a) (fun _ p => (eval_imp ..).mpr ((eval_iffF ..).mp p).mp)

theorem ag_all_backward (a : F) : Entails (ag a) (ag (allPaths a)) :=
  from_one (ag_all a) (fun _ p => (eval_imp ..).mpr ((eval_iffF ..).mp p).mpr)

end ATLstar.ModalDerivations
