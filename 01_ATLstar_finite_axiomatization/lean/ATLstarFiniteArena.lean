import ATLstarGameForm
import ATLstarActions

/-! Equip each state with its own finite one-step game form. An allowed
outcome label is sent to the designated successor state as in c11-1. -/
namespace ATLstar.Effectivity
universe u
variable {n : Nat} {S V : Type u}

structure ArenaData (n : Nat) (S V : Type u) where
  start : Nonempty S
  finiteStates : CGS.FinitelyMany S
  finiteLabels : CGS.FinitelyMany V
  powers : S → Coalition n → Target V → Prop
  laws : ∀ s, Laws (powers s)
  next : S → V → S
  value : Nat → S → Prop

namespace ArenaData
variable (D : ArenaData n S V)

noncomputable def atState (s : S) := Classical.choose (finite_game_form (D.laws s) D.finiteLabels)

theorem atState_spec (s : S) :
    (∀ joint, support (D.powers s) ((D.atState s).outcome joint)) ∧
    ∀ c X, (D.atState s).Enforces c X ↔ D.powers s c X :=
  Classical.choose_spec (finite_game_form (D.laws s) D.finiteLabels)

noncomputable def model : CGS.{u} n where
  State := S
  inhabitedState := D.start
  Action := fun s _ => (D.atState s).Action
  inhabitedAction := fun s _ => (D.atState s).available
  outcome := fun s joint => D.next s ((D.atState s).outcome joint)
  value := D.value

theorem finite_model : D.model.IsFinite := ⟨D.finiteStates,fun s _ => (D.atState s).finite⟩

theorem successor_iff (s t : S) : D.model.Successor s t ↔
    ∃ v, support (D.powers s) v ∧ D.next s v=t := by
  constructor
  · rintro ⟨joint,eq⟩
    exact ⟨_,(D.atState_spec s).1 joint,eq⟩
  · rintro ⟨v,hv,rfl⟩
    let singleton := fun x : V => x=v
    have grandPower := (grand_coalition_iff (D.laws s) D.finiteLabels singleton).mpr ⟨v,rfl,hv⟩
    obtain ⟨offer,force⟩ := ((D.atState_spec s).2 _ _).mpr grandPower
    exact ⟨offer,congrArg (D.next s) (force offer (fun _ _ => rfl))⟩

theorem holds_step_iff (a : Formula n) (state : a.isState=true) (c : Coalition n)
    (w : D.model.Path) (k) :
    D.model.Holds (Formula.step c a) w k ↔
      D.powers (w.val k) c (fun v => D.model.StateHolds a (D.next (w.val k) v)) := by
  let s := w.val k
  let X := fun v => D.model.StateHolds a (D.next s v)
  refine (D.model.holds_step state c w k).trans (Iff.trans ?_ ((D.atState_spec s).2 c X))
  constructor
  · rintro ⟨part,force⟩
    refine ⟨D.model.completeMove part,fun joint matchOffer => force joint ?_⟩
    intro i hi
    exact (matchOffer i hi).trans (D.model.completeMove_agrees part i hi)
  · rintro ⟨offer,force⟩
    exact ⟨fun i _ => offer i,fun joint matchesPart => force joint matchesPart⟩

end ArenaData
end ATLstar.Effectivity
