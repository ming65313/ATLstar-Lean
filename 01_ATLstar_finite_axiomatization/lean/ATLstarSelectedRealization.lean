import ATLstarNumberedContext

/-! In the selected model, the actual coarse numbers are exactly the run
of the numbered monitor on every path from an initial coarse type. -/
namespace ATLstar.Automata.Numbered
open Formula BooleanReasoning StrategicGoal FineTypes Register
variable {n p : Nat} (N : Numbered (BitVec p))
local notation "F" => Formula n

def winningSide (k : Nat) := if h : k<N.extra+1 then !(N.good ⟨k,h⟩) else true

theorem good_iff_parity (r : Nat → N.Idx) :
    N.GoodRun r ↔ Game.ParityWin (fun i : N.Idx => i.val) N.winningSide false r := by
  have recurring (i : N.Idx) : Game.Recurs (fun k => (r k).val=i.val) ↔ Inf r i := by
    constructor
    · intro h j; obtain ⟨t,le,eq⟩ := h j; exact ⟨t,le,Fin.ext eq⟩
    · intro h j; obtain ⟨t,le,eq⟩ := h j; exact ⟨t,le,congrArg Fin.val eq⟩
  constructor
  · rintro ⟨i,good,inf,least⟩
    refine ⟨i.val,by simp [winningSide,i.isLt,good],(recurring i).mpr inf,?_⟩
    intro d lt seen
    let h : N.Idx := ⟨d,Nat.lt_trans lt i.isLt⟩
    exact least h lt ((recurring h).mp seen)
  · rintro ⟨d,win,inf,least⟩
    obtain ⟨t,_,hit⟩ := inf 0
    have bound : d<N.extra+1 := hit ▸ (r t).isLt
    let i : N.Idx := ⟨d,bound⟩
    exact ⟨i,by simpa [winningSide,bound,i] using win,(recurring i).mp inf,
      fun h lt seen => least h.val lt ((recurring h).mpr seen)⟩

theorem number_of_coarse (l : F) (v : (N.context p l).Coarse) :
    N.currentCode p v.val.2=v.val.1 := by
  obtain ⟨w,desc,_⟩ := world_for v.property (show Provable (top : F) from .base .p4 bot bot bot 0 0 rfl)
  have value := (letter_correct ..).mp desc.2
  change reading (N.names p) w=v.val.2 at value
  rw [← value,N.current_read]
  exact (tau_correct (N.bits p) _ w).mp desc.1.2

theorem realize_selected (b l : F) (f : LTL) (reads : N.Recognizes (Linear.Connective.always f))
    (plain : IsBoolean b) (localOK : IsLocal l)
    (coverB : Covered (N.names p) b) (coverL : Covered (N.names p) l)
    (v : (N.context p l).Coarse) (start : v.val.1=N.initial) (yes : Consistent (conj b ((N.context p l).description v.val)))
    (winning : (N.context p l).WinningSelection N.winningSide) :
    ∃ M : CGS.{0} n,M.IsFinite ∧ ∃ s,M.StateHolds (normalForm b l f.embed) s := by
  classical
  let D := N.context p l
  obtain ⟨choose,wins⟩ := winning
  let M := (D.data choose v).model
  let s : M.State := ⟨v,choose v⟩
  let w := M.fromState s
  have nd : D.names.Nodup := N.names_distinct p (Nat.le_refl _)
  have sees : M.Holds b w 0 := by
    obtain ⟨env,now,_⟩ := world_for yes (show Provable (top : F) from .base .p4 bot bot bot 0 0 rfl)
    have src := (letter_correct ..).mp now.2.2
    have hit := (boolean_reading D.names b plain coverB env).mpr now.1
    rw [src] at hit
    apply (eval_holds M w 0 b).mp
    apply (boolean_reading D.names b plain coverB _).mp
    rw [D.reads_label choose v nd w 0]
    exact hit
  have globalL : M.Holds (ag l) w 0 := by
    apply (M.holds_allPaths ..).mpr
    intro path _
    apply (M.holds_always ..).mpr
    exact fun k _ => D.invariant_local choose v nd path k l localOK coverL (N.invariant_local_rule p l)
  have globalPath : M.Holds (ag f.embed) w 0 := by
    apply (M.holds_allPaths ..).mpr
    intro path atRoot
    let r := fun k => (path.val k).1.val.1
    let val := fun k (a : F) => M.Holds a path k
    let input := fun k => N.inputCode p (reading D.names (val k))
    have tracks (k) : r k=N.run N.initial input k := by
      induction k with
      | zero =>
        change (path.val 0).1.val.1=N.initial
        rw [atRoot]
        exact start
      | succ k ih =>
        obtain ⟨a,_,eq⟩ := (D.realized_edge choose v (path.property k)).1
        have pair := congrArg Prod.fst eq
        change N.step (N.currentCode p (path.val k).1.val.2) (N.inputCode p (path.val k).1.val.2) = r (k+1) at pair
        rw [N.number_of_coarse l (path.val k).1] at pair
        change r (k+1)=N.step (N.run N.initial input k) (N.inputCode p (reading D.names (val k)))
        rw [← ih,D.reads_label choose v nd path k]
        exact pair.symm
    have good := (N.good_iff_parity r).mpr (D.path_parity choose v N.winningSide wins path)
    have accept : N.GoodRun (N.run N.initial input) := (funext tracks) ▸ good
    have read := (reads input (fun k j => val k (atom j)) (fun k j hj => N.input_bit p (val k) j hj)).mp accept
    have meaning := LTL.holds_inst M path Formula.atom (Linear.Connective.always f) 0
    rw [Formula.subst_id] at meaning
    exact meaning.mpr read
  exact ⟨M,D.model_finite choose v,s,sees,globalL,globalPath⟩

end ATLstar.Automata.Numbered
