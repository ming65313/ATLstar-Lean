import ATLstarCounterPath
import ATLstarProofEnumeration

/-! Exclude the responding player's region (c10-4) and close the paper's
finite completeness and main theorems with no remaining premises. -/
namespace ATLstar
open Formula BooleanReasoning ModalDerivations StrategicGoal FineTypes FineTypes.Register
open Automata Automata.Numbered Automata.Numbered.Counterplay CounterMemory
universe u
variable {n : Nat}

theorem no_numbered_spoiler : NoNumberedSpoiler n := by
  classical
  intro p N l spoiling
  let D := N.context p l
  obtain ⟨J,reply,⟨v0,lost⟩,legal,closed,bad⟩ := spoiling
  let vertices := D.coarseList.filter (fun v => decide (J v))
  let vertex := fun i : Fin vertices.length => vertices[i]
  have inJ (i) : J (vertex i) := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  have listed (v : D.Coarse) (h : J v) : ∃ i,vertex i=v :=
    List.mem_iff_get.mp (List.mem_filter.mpr ⟨D.coarse_mem v,decide_eq_true h⟩)
  let rows : Rows n vertices.length := {
    source := fun i => tag N l (vertex i)
    dest := fun i => destinations N l reply (vertex i)
    sourceBool := fun i => letter_boolean D.names (vertex i).val.2
    destBool := fun i => Rows.bool_orList _ (fun _ mem => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
      exact letter_boolean D.names (reply (vertex i) e).val.2) }
  have region (v : D.Coarse) (hv : J v) : Entails (tag N l v) rows.region := by
    obtain ⟨i,eq⟩ := listed v hv
    apply object_tautology
    intro env
    apply (eval_imp ..).mpr
    intro h
    apply (eval_orList ..).mpr
    refine ⟨rows.source i, List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩, ?_⟩
    change eval env (tag N l (vertex i))
    rwa [eq]
  have inside (i) : Entails (rows.dest i) rows.region := by
    apply object_tautology
    intro env
    apply (eval_imp ..).mpr
    intro h
    obtain ⟨e,tagged⟩ := (dest_eval ..).mp h
    obtain ⟨j,eq⟩ := listed _ (closed _ (inJ i) e)
    apply (eval_orList ..).mpr
    refine ⟨rows.source j, List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩, ?_⟩
    change eval env (tag N l (vertex j))
    rwa [eq]
  have overlap (i j) (env : Formula n → Prop) (hi : eval env (rows.source i)) (hj : eval env (rows.source j)) :
      rows.dest i=rows.dest j := congrArg (destinations N l reply) (tag_unique N l env hi hj)
  have path := rows.path_rule (N.body p l) (fun i => next_destination N l reply (vertex i) (legal _)) inside overlap
  have incompatible : Entails rows.gamma (neg (N.parityFormula (n:=n) p)) := by
    apply Formula.PureLTL.provable.{0} (show (imp rows.gamma (neg (N.parityFormula (n:=n) p))).PureLTL from
      ⟨rows.gamma_pure,N.parity_pure p⟩)
    intro M w k
    apply (M.holds_imp ..).mpr
    intro gamma pi
    let val := fun t (a : Formula n) => M.Holds a w (k+t)
    have each (t : Nat) : ∃ i,eval (val t) (rows.source i) := by
      have h := (M.holds_always ..).mp gamma.1 (k+t) (by omega)
      obtain ⟨_,mem,yes⟩ := (M.holds_orList ..).mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨i,(eval_holds M w _ _).mpr yes⟩
    let idx := fun t => (each t).choose
    let walk := fun t => vertex (idx t)
    have tagged (t) : eval (val t) (tag N l (walk t)) := (each t).choose_spec
    have follows (t : Nat) : ∃ e,reply (walk t) e=walk (t+1) := by
      have edges := (M.holds_always ..).mp gamma.2 (k+t) (by omega)
      have law := (M.holds_andList ..).mp edges _ (List.mem_map.mpr ⟨idx t,List.mem_finRange _,rfl⟩)
      have next := (M.holds_imp ..).mp law ((eval_holds M w _ _).mp (tagged t))
      change M.Holds (rows.dest (idx t)) w (k+t+1) at next
      rw [Nat.add_assoc] at next
      obtain ⟨e,he⟩ := (dest_eval N l reply (walk t) (val (t+1))).mp ((eval_holds M w _ _).mpr next)
      exact ⟨e,tag_unique N l _ he (tagged (t+1))⟩
    have obs : (fun t => N.observed p M w (k+t)) = fun t => (walk t).val.1 := by
      funext t
      have eq := (letter_correct ..).mp (tagged t)
      exact (N.current_read p (val t)).symm.trans ((congrArg (N.currentCode p) eq).trans (N.number_of_coarse l _))
    have good := (N.good_iff_parity _).mp ((N.parity_at p M w k).mp pi)
    have shifted := (Game.parity_shift (fun i : N.Idx => i.val) N.winningSide false (N.observed p M w) k).mpr good
    rw [obs] at shifted
    have lostRun := bad walk (inJ (idx 0)) follows
    have impossible : false=true := Game.parity_unique shifted
      (show Game.ParityWin (fun i : N.Idx => i.val) N.winningSide true (fun t => (walk t).val.1) from lostRun)
    contradiction
  let source := conj D.invariant rows.region
  have denied : Entails source (somePath (neg (N.parityFormula p))) := chain path (map_E incompatible)
  have pos : Entails source (allPaths (N.parityFormula p)) := chain (entails_left ..) (N.invariant_parity_rule p l)
  have dne : Entails (N.parityFormula (n:=n) p) (neg (neg (N.parityFormula p))) := object_tautology _ (by simp)
  have noSource : Provable (neg source) := from_two denied (chain pos (map_A dne))
    (by simp only [somePath,eval_neg,eval_imp]; exact fun _ x y s => x s (y s))
  have initial : Consistent source := v0.property.consequence (pair_under
    (object_tautology _ (fun _ => (eval_imp ..).mpr (fun h => h.1.1)))
    (chain (entails_right ..) (region v0 lost)))
  exact initial noSource

/-- Every consistent state formula has a finite concurrent game structure. -/
theorem finiteStateRealization (n : Nat) : FiniteStateRealization.{u} n :=
  finite_state_iff_normal_form.mpr (normal_realization_of_no_spoiler no_numbered_spoiler)

/-- The manuscript's full three-way equivalence and its proof-list checker. -/
theorem mainClaim : MainClaim.{u} :=
  mainClaim_of_finite_realization (fun n _ => finiteStateRealization n)

/-- Failure of derivability always has a finite counterexample, also for path formulas. -/
theorem unprovable_iff_finite_countermodel (hn : 0 < n) (a : Formula n) :
    ¬ Provable a ↔ ∃ M : CGS.{u} n, M.IsFinite ∧ ∃ (w : M.Path) (k : Nat), ¬ M.Holds a w k := by
  classical
  rw [(mainClaim.{u} n hn a).2.1]
  simp [FiniteValid]

/-- The semantic validity relation is recognized by enumeration of proof numbers. -/
theorem valid_iff_proof_number (hn : 0 < n) (a : Formula n) :
    Valid.{u} a ↔ ∃ k, ProofEnumeration.checkCode k a = true :=
  ((mainClaim.{u} n hn a).2.1.trans (mainClaim.{u} n hn a).2.2).symm.trans
    (ProofEnumeration.provable_iff_code a)

end ATLstar
