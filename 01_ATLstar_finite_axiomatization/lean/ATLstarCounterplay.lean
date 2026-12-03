import ATLstarSelectionCompleteness

/-! The Boolean names of coarse vertices and the successor disjunctions
in equations (c-10.1)--(c-10.2). -/
namespace ATLstar.Automata.Numbered
open Formula BooleanReasoning ModalDerivations StrategicGoal FineTypes Register
variable {n p : Nat} (N : Numbered (BitVec p)) (l : Formula n)
local notation "F" => Formula n

namespace Counterplay

noncomputable def tag (v : (N.context p l).Coarse) : F := letter (N.context p l).names v.val.2

theorem tag_number (v : (N.context p l).Coarse) : Entails (tag N l v) ((N.context p l).numberTest v.val.1) := by
  apply object_tautology
  intro env
  apply (eval_imp ..).mpr
  intro yes
  have here := (letter_correct ..).mp yes
  apply (tau_correct ..).mpr
  exact (N.current_read p env).symm.trans ((congrArg (N.currentCode p) here).trans (N.number_of_coarse l v))

theorem tagged_description (v : (N.context p l).Coarse) : Entails (conj (N.context p l).invariant (tag N l v)) ((N.context p l).description v.val) :=
  from_one (tag_number N l v) (fun _ rule => (eval_imp ..).mpr (fun h => ⟨⟨h.1,(eval_imp ..).mp rule h.2⟩,h.2⟩))

theorem tag_unique {v w : (N.context p l).Coarse} (env : F → Prop) (hv : eval env (tag N l v)) (hw : eval env (tag N l w)) : v=w := by
  have eq := ((letter_correct ..).mp hv).symm.trans ((letter_correct ..).mp hw)
  apply Subtype.ext
  apply Prod.ext _ eq
  exact (N.number_of_coarse l v).symm.trans ((congrArg (N.currentCode p) eq).trans (N.number_of_coarse l w))

variable (reply : (v : (N.context p l).Coarse) → (N.context p l).Fine v → (N.context p l).Coarse)

noncomputable def destinations (v : (N.context p l).Coarse) : F :=
  orList (((N.context p l).fineList v).map (fun e => tag N l (reply v e)))

theorem dest_eval (v : (N.context p l).Coarse) (env : F → Prop) :
    eval env (destinations N l reply v) ↔ ∃ e, eval env (tag N l (reply v e)) := by
  rw [destinations,eval_orList]
  constructor
  · rintro ⟨_,mem,hit⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨e,hit⟩
  · rintro ⟨e,hit⟩
    exact ⟨_,List.mem_map.mpr ⟨e,(N.context p l).fine_mem e,rfl⟩,hit⟩

theorem next_destination (v : (N.context p l).Coarse)
    (legal : ∀ e,(N.context p l).edge (.inr ⟨v,e⟩) (.inl (reply v e))) :
    Entails (conj (N.context p l).invariant (tag N l v)) (ex (destinations N l reply v)) := by
  have raw := (N.context p l).reply_formula v (reply v) legal
  have weaken : Entails (orList (((N.context p l).fineList v).map (fun e => (N.context p l).description (reply v e).val))) (destinations N l reply v) := by
    apply object_tautology
    intro env
    apply (eval_imp ..).mpr
    intro h
    obtain ⟨_,mem,hit⟩ := (eval_orList ..).mp h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact (dest_eval ..).mpr ⟨e,hit.2⟩
  exact chain (tagged_description N l v) (chain raw (map_EX weaken))

end Counterplay
end ATLstar.Automata.Numbered

namespace ATLstar.ModalDerivations
open Formula BooleanReasoning
variable {n : Nat}
local notation "F" => Formula n

theorem under_mp {s a b : F} (h : Entails s a) (rule : Entails s (imp a b)) : Entails s b :=
  from_two h rule (fun _ x f => (eval_imp ..).mpr (fun t => (eval_imp ..).mp ((eval_imp ..).mp f t) ((eval_imp ..).mp x t)))

theorem split_cases (fs : List F) (s result : F) (each : ∀ f∈fs,Entails (conj s f) result) :
    Entails (conj s (orList fs)) result := by
  induction fs with
  | nil => exact object_tautology _ (by simp [orList])
  | cons a fs ih =>
    cases fs with
    | nil => exact each a (by simp)
    | cons b bs =>
      exact from_two (each a (by simp)) (ih (fun f h => each f (List.mem_cons_of_mem _ h)))
        (fun v x y => (eval_imp ..).mpr (fun ⟨h,any⟩ => ((eval_disj ..).mp any).elim
          (fun left => (eval_imp ..).mp x ⟨h,left⟩) (fun right => (eval_imp ..).mp y ⟨h,right⟩)))

/-- Keep both global assumptions throughout the path selected by LC. -/
theorem path_under_invariants (a b s : F) (state : s.isState=true)
    (localStep : Entails (conj (ag a) (ag b)) (imp s (ex s))) :
    Entails (conj (conj (ag a) (ag b)) s) (somePath (always s)) := by
  let inv := conj (ag a) (ag b)
  have stable : Entails inv (ag inv) := chain (pair_under
    (chain (entails_left ..) (ag_invariants a).1) (chain (entails_right ..) (ag_invariants b).1)) (combine_AG ..)
  have reach := chain (chain stable (map_AG localStep)) (existential_path s state)
  exact from_one reach (fun _ r => (eval_imp ..).mpr (fun x => (eval_imp ..).mp ((eval_imp ..).mp r x.1) x.2))

end ATLstar.ModalDerivations
