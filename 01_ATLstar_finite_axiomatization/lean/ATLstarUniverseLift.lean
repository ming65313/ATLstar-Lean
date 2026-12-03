import ATLstarActions

/-! Transport the concrete finite type model from Type 0 to the arbitrary
universe used by the manuscript's semantic statement. -/
namespace ATLstar.CGS
universe u
variable {n : Nat} (M : CGS.{0} n)

def raised : CGS.{u} n where
  State := ULift.{u} M.State
  inhabitedState := M.inhabitedState.elim (fun s => ⟨⟨s⟩⟩)
  Action := fun s i => ULift.{u} (M.Action s.down i)
  inhabitedAction := fun s i => (M.inhabitedAction s.down i).elim (fun a => ⟨⟨a⟩⟩)
  outcome := fun s joint => ⟨M.outcome s.down (fun i => (joint i).down)⟩
  value := fun j s => M.value j s.down

namespace Raise
def pathDown (w : M.raised.{u}.Path) : M.Path := ⟨fun k => (w.val k).down,fun k => by
  obtain ⟨act,eq⟩ := w.property k
  exact ⟨fun i => (act i).down,congrArg ULift.down eq⟩⟩

def pathUp (w : M.Path) : M.raised.{u}.Path := ⟨fun k => ⟨w.val k⟩,fun k => by
  obtain ⟨act,eq⟩ := w.property k
  exact ⟨fun i => ⟨act i⟩,congrArg ULift.up eq⟩⟩

def stratUp {c : Coalition n} (s : M.Strategy c) : M.raised.{u}.Strategy c :=
  fun h t i hi => ⟨s (h.map ULift.down) t.down i hi⟩

def stratDown {c : Coalition n} (s : M.raised.{u}.Strategy c) : M.Strategy c :=
  fun h t i hi => (s (h.map ULift.up) ⟨t⟩ i hi).down

private theorem outcomeDown {c : Coalition n} {s : M.raised.{u}.State} {strat : M.Strategy c} {v}
    (ok : M.raised.Outcome s c (stratUp M strat) v) : M.Outcome s.down c strat (pathDown M v) := by
  refine ⟨congrArg ULift.down ok.1,?_⟩
  intro k
  obtain ⟨act,agrees,moves⟩ := ok.2 k
  refine ⟨fun i => (act i).down,?_,congrArg ULift.down moves⟩
  intro i hi
  have eq := congrArg ULift.down (agrees i hi)
  change (act i).down=strat (((List.range k).map v.val).map ULift.down) (v.val k).down i hi at eq
  exact eq.trans (congrArg (fun past => strat past (v.val k).down i hi) (List.map_map ..))

private theorem outcomeUp {c : Coalition n} {s : M.State} {strat : M.raised.{u}.Strategy c} {v}
    (ok : M.Outcome s c (stratDown M strat) v) : M.raised.Outcome ⟨s⟩ c strat (pathUp M v) := by
  refine ⟨congrArg ULift.up ok.1,?_⟩
  intro k
  obtain ⟨act,agrees,moves⟩ := ok.2 k
  refine ⟨fun i => ⟨act i⟩,?_,congrArg ULift.up moves⟩
  intro i hi
  have eq := congrArg ULift.up (agrees i hi)
  change ULift.up (act i)=strat (((List.range k).map v.val).map ULift.up) ⟨v.val k⟩ i hi at eq
  exact eq.trans (congrArg (fun past => strat past ⟨v.val k⟩ i hi) (List.map_map ..))

theorem truth (a : Formula n) : ∀ (v : M.raised.{u}.Path) k,
    M.raised.Holds a v k ↔ M.Holds a (pathDown M v) k := by
  induction a with
  | atom | bot => intros; rfl
  | neg a ih => intro v k; exact not_congr (ih v k)
  | conj a b ia ib => intro v k; exact and_congr (ia v k) (ib v k)
  | nextTime a ia => intro v k; exact ia v (k+1)
  | untilF a b ia ib => intro v k; simp only [Holds,ia,ib]
  | can c a ia =>
    intro v k
    constructor
    · rintro ⟨strat,all⟩
      exact ⟨stratDown M strat,fun w hw => (ia (pathUp M w) 0).mp (all _ (outcomeUp M hw))⟩
    · rintro ⟨strat,all⟩
      exact ⟨stratUp M strat,fun w hw => (ia w 0).mpr (all _ (outcomeDown M hw))⟩

private theorem finite_up {A : Type} (h : FinitelyMany A) : FinitelyMany (ULift.{u} A) := by
  obtain ⟨k,f,onto⟩ := h
  exact ⟨k,fun j => ⟨f j⟩,fun x => by obtain ⟨j,eq⟩ := onto x.down; exact ⟨j,congrArg ULift.up eq⟩⟩

theorem finite (h : M.IsFinite) : M.raised.{u}.IsFinite := ⟨finite_up h.1,fun s i => finite_up (h.2 s.down i)⟩

theorem state_truth {a : Formula n} (state : a.isState=true) (s : M.State) :
    M.raised.{u}.StateHolds a ⟨s⟩ ↔ M.StateHolds a s :=
  (truth M a _ 0).trans (M.holds_state_congr a state _ _ 0 0 rfl)

end Raise
end ATLstar.CGS
