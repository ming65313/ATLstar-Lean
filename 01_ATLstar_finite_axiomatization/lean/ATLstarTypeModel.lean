import ATLstarTypePolicies
import ATLstarFiniteArena

/-! The finite CGS of c11-1 and c11-2, for a given uniform selection of
fine types. All fine types are available as initial states. After the first
move the fine component always agrees with the selection. -/
namespace ATLstar.FineTypes.TypeContext
open Formula BooleanReasoning Effectivity
variable {n m : Nat} (D : TypeContext n m)
variable (choose : (v : D.Coarse) → D.Fine v)

noncomputable def route (s : Sigma D.Fine) (a : D.Label) : Sigma D.Fine := by
  classical
  exact if h : D.allowed s.2 a then
    let v := D.successor s.2 a h
    ⟨v,choose v⟩
  else s

theorem route_allowed (s : Sigma D.Fine) (a : D.Label) (h : D.allowed s.2 a) :
    D.route choose s a=⟨D.successor s.2 a h,choose _⟩ := by simp [route,h]

variable (initial : D.Coarse)
noncomputable def data : ArenaData n (Sigma D.Fine) D.Label where
  start := ⟨⟨initial,choose initial⟩⟩
  finiteStates := D.finite_pairs
  finiteLabels := finite_alphabet _
  powers := fun s => FineTypes.powers D.names s.2.val
  laws := fun s => D.local_laws s.2
  next := D.route choose
  value := fun j s => s.1.val.2.getLsbD (D.names.idxOf j)=true

theorem model_finite : (D.data choose initial).model.IsFinite := (D.data choose initial).finite_model

private theorem actual_eval (M : CGS n) (w : M.Path) (k) (a : Formula n) :
    eval (fun f => M.Holds f w k) a ↔ M.Holds a w k := by
  induction a with
  | atom | bot | can | nextTime | untilF => rfl
  | neg a ia => exact not_congr ia
  | conj a b ia ib => exact and_congr ia ib

theorem reads_label (nd : D.names.Nodup) (w : (D.data choose initial).model.Path) (k) :
    reading D.names (fun f => (D.data choose initial).model.Holds f w k)=(w.val k).1.val.2 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let i : Fin D.names.length := ⟨j,hj⟩
  have bit := read_bit D.names (fun f => (D.data choose initial).model.Holds f w k) i
  change _ ↔ (w.val k).1.val.2.getLsbD (D.names.idxOf D.names[j])=true at bit
  rw [nd.idxOf_getElem j hj] at bit
  change ((reading D.names _).getLsbD j)=(w.val k).1.val.2.getLsbD j
  exact Bool.eq_iff_iff.mpr bit

theorem target_truth (nd : D.names.Nodup) (s : Sigma D.Fine) (X : Target D.Label) :
    (D.data choose initial).model.StateHolds (tau D.names X) s ↔ X s.1.val.2 := by
  let M := (D.data choose initial).model
  let w := M.fromState s
  have truth := (actual_eval M w 0 (tau D.names X)).symm.trans (tau_correct D.names X _)
  rw [D.reads_label choose initial nd w 0] at truth
  exact truth

/-- Each signed one-step formula has exactly its prescribed truth value in the actual CGS. -/
theorem step_truth (nd : D.names.Nodup) (w : (D.data choose initial).model.Path) (k)
    (c : Coalition n) (X : Target D.Label) :
    (D.data choose initial).model.Holds (step c (tau D.names X)) w k ↔
      powers D.names (w.val k).2.val c X := by
  let s := w.val k
  let D' := D.data choose initial
  let Y := fun a : D.Label => D'.model.StateHolds (tau D.names X) (D.route choose s a)
  have agree (a) (h : D.allowed s.2 a) : Y a ↔ X a := by
    dsimp only [Y]
    rw [D.route_allowed choose s a h]
    exact D.target_truth choose initial nd _ X
  have eq : meet Y (support (powers D.names s.2.val))=meet X (support (powers D.names s.2.val)) := by
    funext a
    apply propext
    exact ⟨fun h => ⟨(agree a h.2).mp h.1,h.2⟩,fun h => ⟨(agree a h.2).mpr h.1,h.2⟩⟩
  have restrict := restrict_to_support (D.local_laws s.2) (finite_alphabet _) c
  refine (D'.holds_step_iff _ (tau_state ..) c w k).trans ?_
  change powers D.names s.2.val c Y ↔ powers D.names s.2.val c X
  rw [restrict Y,restrict X,eq]

theorem realized_edge {s t : Sigma D.Fine} (edge : (D.data choose initial).model.Successor s t) :
    D.edge (.inr s) (.inl t.1) ∧ t.2=choose t.1 := by
  obtain ⟨a,allowed,eq⟩ := ((D.data choose initial).successor_iff s t).mp edge
  change D.route choose s a=t at eq
  rw [D.route_allowed choose s a allowed] at eq
  subst t
  exact ⟨⟨a,allowed,rfl⟩,rfl⟩

/-- The initially arbitrary fine component is harmless for the tail objective. -/
theorem path_parity (side : Nat → Bool)
    (wins : ∀ path : Nat → D.Coarse,
      (∀ k, D.edge (.inr ⟨path k,choose (path k)⟩) (.inl (path (k+1)))) → D.roundWin side false path)
    (w : (D.data choose initial).model.Path) :
    D.roundWin side false (fun k => (w.val k).1) := by
  apply (Game.parity_shift (fun v : D.Coarse => v.val.1.val) side false _ 1).mp
  apply wins
  intro k
  have previous := (D.realized_edge choose initial (w.property k)).2
  have next := (D.realized_edge choose initial (w.property (k+1))).1
  have edge : D.edge (.inr ⟨(w.val (k+1)).1,choose (w.val (k+1)).1⟩) (.inl (w.val (k+1+1)).1) := by
    rw [← previous]
    exact next
  change D.edge (.inr ⟨(w.val (1+k)).1,choose (w.val (1+k)).1⟩) (.inl (w.val (1+(k+1))).1)
  rw [Nat.add_comm 1 (k+1),Nat.add_comm 1 k]
  exact edge

end ATLstar.FineTypes.TypeContext
