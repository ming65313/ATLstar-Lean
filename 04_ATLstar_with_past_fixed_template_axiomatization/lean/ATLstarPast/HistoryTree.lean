import ATLstarPast.QueueConfig
import ATLstarPast.JointAction
import ATLstarPast.QueueProgress

/-! Sections 9 and 10 of the paper:
    - Stepped request system interface connecting Section 6 to Section 9
    - One-step joint successor selection via `JointAction` and `QueueConfig`
    - History-tree concurrent game construction (`treeGame`)
    - Persistence and Streett fairness along every triggered path (Lemma 10.1)
    - Positive strategy realization and negative counter-path realization. -/
namespace ATLstarPast.HistoryTree
open Expr Calculus BooleanReasoning TemporalDerivations OneStep
open LinearCompleteness CanonicalTypes CanonicalStrategy Effectivity
open OriginAndPastState QueueProgress RelativeLayering QueueConfig JointSuccessor JointAction
universe u

/-! ### Stepped Request System (Section 6.3 + Section 9.1 interface) -/

/-- A `RequestSystem` equipped with the deterministic next-rank transition `nextReq`
    and one-step residual laws (Equation 6.3) from Section 6.3. -/
structure SteppedRequestSystem (n : Nat) extends RequestSystem n where
  base_has_W : ∀ r : toRequestSystem.ReqId, (toRequestSystem.spec r).W.val ∈ base
  base_has_d : ∀ r : toRequestSystem.ReqId, (toRequestSystem.spec r).d.val ∈ base
  base_has_P : ∀ it : toRequestSystem.Item, (toRequestSystem.itemP it).val ∈ base
  base_has_Q : ∀ it : toRequestSystem.Item, (toRequestSystem.itemQ it).val ∈ base
  rank : toRequestSystem.ReqId → Nat
  nextReq : Formula n → toRequestSystem.ReqId → toRequestSystem.ReqId
  nextReq_pos : ∀ t i, ∃ i', nextReq t (.inl i) = .inl i' ∧ (posReq i').coal = (posReq i).coal
  nextReq_neg : ∀ t j, ∃ j', nextReq t (.inr j) = .inr j' ∧ (negReq j').coal = (negReq j).coal
  nextReq_same : ∀ t ∈ cubes base, Consistent t → ∀ r : toRequestSystem.ReqId,
    ¬ Member t (toRequestSystem.spec r).d.val → nextReq t r = r
  nextReq_rank_le : ∀ t ∈ cubes base, Consistent t → ∀ r : toRequestSystem.ReqId,
    rank (nextReq t r) ≤ rank r
  nextReq_rank_lt : ∀ t ∈ cubes base, Consistent t → ∀ r : toRequestSystem.ReqId,
    Member t (toRequestSystem.spec r).d.val → rank (nextReq t r) < rank r
  nextReq_step : ∀ t ∈ cubes base, Consistent t → ∀ r : toRequestSystem.ReqId,
    Member t (toRequestSystem.spec r).W.val →
    Proves (imp t (op (toRequestSystem.spec r).pol (toRequestSystem.spec r).coal
      (nextTime (toRequestSystem.spec (nextReq t r)).W.val)))

namespace SteppedRequestSystem

variable {n : Nat} (S : SteppedRequestSystem n)
local notation "F" => Formula n

abbrev sys := S.toRequestSystem

/-- Fixed finite enumeration of all progress items. -/
def allItems : List S.sys.Item :=
  ((List.finRange S.numPos).map Sum.inl ++ (List.finRange S.numNeg).map Sum.inr).flatMap fun r =>
    (List.finRange (S.sys.spec r).streett.length).map fun idx => ⟨r, idx⟩

theorem mem_allItems (it : S.sys.Item) : it ∈ S.allItems := by
  apply List.mem_flatMap.mpr
  refine ⟨it.1, ?_, List.mem_map.mpr ⟨it.2, List.mem_finRange _, rfl⟩⟩
  cases h : it.1 with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
  | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)

/-- Compatibility of a queue of progress items (Section 8.1). -/
def QueueCompat (queue : List S.sys.Item) : Prop :=
  (∀ it1 ∈ queue, ∀ it2 ∈ queue, ∀ i1 i2, it1.1 = .inl i1 → it2.1 = .inl i2 → i1 ≠ i2 →
    (S.posReq i1).coal &&& (S.posReq i2).coal = 0) ∧
  (∀ it1 ∈ queue, ∀ it2 ∈ queue, ∀ j1 j2, it1.1 = .inr j1 → it2.1 = .inr j2 → j1 = j2) ∧
  (∀ it1 ∈ queue, ∀ it2 ∈ queue, ∀ i j, it1.1 = .inl i → it2.1 = .inr j →
    ((S.posReq i).coal &&& (S.negReq j).coal) = (S.posReq i).coal)

/-! ### Bitwise OR invariant for Modality.posCoal -/

def orCoalList (ids : List (Fin S.numPos)) : Coalition n :=
  ids.foldr (fun i acc => (S.posReq i).coal ||| acc) 0

theorem goodPrefix_posCoal_eq {m : S.sys.Modality} (P : S.sys.GoodPrefix m) :
    m.posCoal = S.orCoalList m.posIds := by
  induction P with
  | empty => rfl
  | @cons mp parent item _ _ ih =>
    cases hIt : item.1 with
    | inl i =>
      unfold RequestSystem.Modality.add
      by_cases hIn : i ∈ mp.posIds
      · simp [hIn, ih]
      · simp only [hIn, ↓reduceIte, orCoalList, List.foldr_cons]
        rw [ih, BitVec.or_comm]
        rfl
    | inr j =>
      unfold RequestSystem.Modality.add
      cases hNeg : mp.negId <;> simp [ih]

theorem configuredPrefix_posCoal_eq (C : S.sys.ConfiguredPrefix) :
    C.mod.posCoal = S.orCoalList C.mod.posIds := by
  cases C with
  | good P => exact S.goodPrefix_posCoal_eq P
  | @trans mp parent item _ _ =>
    have ih := S.goodPrefix_posCoal_eq parent
    cases hIt : item.1 with
    | inl i =>
      simp only [RequestSystem.ConfiguredPrefix.mod, hIt, RequestSystem.Modality.add]
      by_cases hIn : i ∈ mp.posIds
      · simp [hIn, ih]
      · simp only [hIn, ↓reduceIte, orCoalList, List.foldr_cons]
        rw [ih, BitVec.or_comm]
        rfl
    | inr j =>
      simp only [RequestSystem.ConfiguredPrefix.mod, hIt, RequestSystem.Modality.add]
      cases hNeg : mp.negId <;> simp [ih]

theorem orCoalList_disjoint {ids : List (Fin S.numPos)} {c : Coalition n}
    (h : ∀ i ∈ ids, (S.posReq i).coal &&& c = 0) :
    S.orCoalList ids &&& c = 0 := by
  induction ids with
  | nil => simp [orCoalList]
  | cons a rest ih =>
    change ((S.posReq a).coal ||| S.orCoalList rest) &&& c = 0
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    apply BitVec.eq_of_getElem_eq
    intro k hk
    have e1 := congrArg (fun x : Coalition n => x[k]) h1
    have e2 := congrArg (fun x : Coalition n => x[k]) h2
    simp only [BitVec.getElem_and, BitVec.getElem_or] at e1 e2 ⊢
    cases ha : (S.posReq a).coal[k] <;> cases hr : (S.orCoalList rest)[k] <;> cases hc : c[k] <;> simp_all

theorem orCoalList_sub {ids : List (Fin S.numPos)} {d : Coalition n}
    (h : ∀ i ∈ ids, ((S.posReq i).coal &&& d) = (S.posReq i).coal) :
    (S.orCoalList ids &&& d) = S.orCoalList ids := by
  induction ids with
  | nil => simp [orCoalList]
  | cons a rest ih =>
    simp only [orCoalList, List.foldr_cons]
    exact sub_or_left (h a List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem queueCompat_implies_compatible {queue : List S.sys.Item}
    (hCompat : S.QueueCompat queue) {m : S.sys.Modality} (P : S.sys.GoodPrefix m)
    (hSub : ∀ it ∈ P.items, it ∈ queue) {item : S.sys.Item} (hItem : item ∈ queue) :
    m.compatible item.1 := by
  by_cases hMem : m.mem item.1
  · exact Or.inl hMem
  · right
    have hCoalEq := S.goodPrefix_posCoal_eq P
    cases hIt : item.1 with
    | inl i =>
      refine ⟨?_, ?_⟩
      · rw [hCoalEq]
        apply S.orCoalList_disjoint
        intro i' hi'
        have hm' : m.mem (.inl i') := hi'
        obtain ⟨it', hit', hEq'⟩ := (P.mod_mem_iff (.inl i')).mp hm'
        have hne : i' ≠ i := fun eq => hMem (hIt ▸ (eq ▸ hi'))
        exact hCompat.1 it' (hSub it' hit') item hItem i' i hEq' hIt hne
      · intro j hj
        have hm' : m.mem (.inr j) := hj
        obtain ⟨it', hit', hEq'⟩ := (P.mod_mem_iff (.inr j)).mp hm'
        exact hCompat.2.2 item hItem it' (hSub it' hit') i j hIt hEq'
    | inr j =>
      refine ⟨?_, ?_⟩
      · cases hNeg : m.negId with
        | none => rfl
        | some j' =>
          have hm' : m.mem (.inr j') := hNeg
          obtain ⟨it', hit', hEq'⟩ := (P.mod_mem_iff (.inr j')).mp hm'
          have hEqj : j' = j := hCompat.2.1 it' (hSub it' hit') item hItem j' j hEq' hIt
          exact (hMem (hIt ▸ (hEqj ▸ hNeg))).elim
      · rw [hCoalEq]
        apply S.orCoalList_sub
        intro i' hi'
        have hm' : m.mem (.inl i') := hi'
        obtain ⟨it', hit', hEq'⟩ := (P.mod_mem_iff (.inl i')).mp hm'
        exact hCompat.2.2 it' (hSub it' hit') item hItem i' j hEq' hIt

/-! ### Prefix retention and greedy extension -/

/-- Longest prefix of a `GoodPrefix` whose items all satisfy `retain`. -/
def retainGoodPrefix (retain : S.sys.Item → Bool) :
    {m : S.sys.Modality} → S.sys.GoodPrefix m → Σ m', S.sys.GoodPrefix m'
  | _, .empty => ⟨_, .empty⟩
  | _, .cons parent item hCompat r =>
    if (RequestSystem.GoodPrefix.cons parent item hCompat r).items.all retain then
      ⟨_, .cons parent item hCompat r⟩
    else
      retainGoodPrefix retain parent

theorem retainGoodPrefix_current (retain : S.sys.Item → Bool) {m : S.sys.Modality}
    (P : S.sys.GoodPrefix m) :
    Proves (imp P.cert.J.val (S.retainGoodPrefix retain P).2.cert.J.val) := by
  induction P with
  | empty => exact tautology _ (by simp [retainGoodPrefix])
  | cons parent item hCompat r ih =>
    simp only [retainGoodPrefix]
    by_cases hAll : (RequestSystem.GoodPrefix.cons parent item hCompat r).items.all retain = true
    · rw [ite_eq_left hAll]
      exact tautology _ (by simp)
    · rw [ite_eq_right hAll]
      exact imp_trans (RequestSystem.GoodPrefix.J_implies_parent parent item hCompat r) ih

theorem retainGoodPrefix_all (retain : S.sys.Item → Bool) {m : S.sys.Modality}
    (P : S.sys.GoodPrefix m) :
    ∀ it ∈ (S.retainGoodPrefix retain P).2.items, retain it = true := by
  induction P with
  | empty => intro _ h; cases h
  | cons parent item hCompat r ih =>
    simp only [retainGoodPrefix]
    by_cases hAll : (RequestSystem.GoodPrefix.cons parent item hCompat r).items.all retain = true
    · rw [ite_eq_left hAll]
      exact fun it hit => List.all_eq_true.mp hAll it hit
    · rw [ite_eq_right hAll]
      exact ih

theorem retainGoodPrefix_prefix (retain : S.sys.Item → Bool) {m : S.sys.Modality}
    (P : S.sys.GoodPrefix m) :
    ∃ tail, P.items = (S.retainGoodPrefix retain P).2.items ++ tail := by
  induction P with
  | empty => exact ⟨[], rfl⟩
  | cons parent item hCompat r ih =>
    simp only [retainGoodPrefix]
    by_cases hAll : (RequestSystem.GoodPrefix.cons parent item hCompat r).items.all retain = true
    · rw [ite_eq_left hAll]
      exact ⟨[], by simp⟩
    · rw [ite_eq_right hAll]
      obtain ⟨tail, hEq⟩ := ih
      exact ⟨tail ++ [item], by simp [RequestSystem.GoodPrefix.items, hEq, List.append_assoc]⟩

theorem retainGoodPrefix_levelOf (retain : S.sys.Item → Bool) {m : S.sys.Modality}
    (P : S.sys.GoodPrefix m) (hNodup : P.items.Nodup)
    {it : S.sys.Item} (hMem : it ∈ (S.retainGoodPrefix retain P).2.items) :
    (S.retainGoodPrefix retain P).2.levelOf it = P.levelOf it := by
  induction P with
  | empty => cases hMem
  | cons parent item hCompat r ih =>
    simp only [retainGoodPrefix] at hMem ⊢
    by_cases hAll : (RequestSystem.GoodPrefix.cons parent item hCompat r).items.all retain = true
    · rw [ite_eq_left hAll]
    · rw [ite_eq_right hAll] at hMem ⊢
      have hSplit := RequestSystem.GoodPrefix.items_nodup_cons hNodup
      obtain ⟨tail, hTail⟩ := S.retainGoodPrefix_prefix retain parent
      have hInPar : it ∈ parent.items := hTail ▸ List.mem_append_left _ hMem
      have hne : item ≠ it := fun h => hSplit.2 (h ▸ hInPar)
      simpa [RequestSystem.GoodPrefix.levelOf, hne] using ih hSplit.1 hMem

theorem retainGoodPrefix_eq_self (retain : S.sys.Item → Bool) {m : S.sys.Modality}
    (P : S.sys.GoodPrefix m) (hAll : ∀ it ∈ P.items, retain it = true) :
    (S.retainGoodPrefix retain P).2.items = P.items ∧
    ∀ it, (S.retainGoodPrefix retain P).2.levelOf it = P.levelOf it := by
  cases P with
  | empty => exact ⟨rfl, fun _ => rfl⟩
  | cons parent item hCompat r =>
    have hb : (RequestSystem.GoodPrefix.cons parent item hCompat r).items.all retain = true :=
      List.all_eq_true.mpr hAll
    simp only [retainGoodPrefix]
    rw [ite_eq_left hb]
    exact ⟨rfl, fun _ => rfl⟩

/-- Helper: if `W, d, q ∈ base` and `Member t W`, `¬ Member t (q ∨ d)`, and `Consistent (conj t J)`,
    then `Consistent (conj t (conj J (conj (conj W (neg d)) (neg q))))`. -/
private theorem consistent_extend_item {t J : F} (ht : t ∈ cubes S.base)
    (it : S.sys.Item) (hCons : Consistent (conj t J))
    (hW : Member t (S.sys.spec it.1).W.val)
    (hNoQD : ¬ Member t (disj (S.sys.itemQ it).val (S.sys.spec it.1).d.val)) :
    Consistent (conj t (conj J
      (conj (conj (S.sys.spec it.1).W.val (neg (S.sys.spec it.1).d.val))
            (neg (S.sys.itemQ it).val)))) := by
  have hImpW : Proves (imp t (S.sys.spec it.1).W.val) :=
    tautology _ (fun v => (eval_imp ..).mpr (hW v))
  have hImpNd : Proves (imp t (neg (S.sys.spec it.1).d.val)) := by
    apply tautology
    intro v
    apply (eval_imp ..).mpr
    intro htv hdv
    apply hNoQD
    intro w htw
    exact (eval_disj ..).mpr (Or.inr
      ((decides ht (S.base_has_d it.1) w htw).mp ((decides ht (S.base_has_d it.1) v htv).mpr hdv)))
  have hImpNq : Proves (imp t (neg (S.sys.itemQ it).val)) := by
    apply tautology
    intro v
    apply (eval_imp ..).mpr
    intro htv hqv
    apply hNoQD
    intro w htw
    exact (eval_disj ..).mpr (Or.inl
      ((decides ht (S.base_has_Q it) w htw).mp ((decides ht (S.base_has_Q it) v htv).mpr hqv)))
  apply hCons.consequence
  exact consequence [imp t (S.sys.spec it.1).W.val,
    imp t (neg (S.sys.spec it.1).d.val), imp t (neg (S.sys.itemQ it).val)] _
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hImpW
      · exact hImpNd
      · exact hImpNq)
    (by simp; grind)

/-- Greedily extend a good prefix `P` along the remaining queue `rem`, stopping at the first
    transition layer or the first item whose `q ∨ d` holds at `t`. -/
noncomputable def greedyExtend {t : F} (ht : t ∈ cubes S.base)
    (queue : List S.sys.Item) (hNodup : queue.Nodup) (hCompat : S.QueueCompat queue)
    (hW : ∀ it ∈ queue, Member t (S.sys.spec it.1).W.val)
    {m : S.sys.Modality} (P : S.sys.GoodPrefix m)
    (rem : List S.sys.Item) (hSplit : queue = P.items ++ rem)
    (hCons : Consistent (conj t P.cert.J.val)) :
    { C : S.sys.ConfiguredPrefix //
      Consistent (conj t C.current.val) ∧
      (∃ tail, queue = C.items ++ tail) ∧
      (∀ it ∈ P.items, C.levelOf it = P.levelOf it) ∧
      (∀ {m'} (Q : S.sys.GoodPrefix m') (next : S.sys.Item) (rest : List S.sys.Item),
        C = .good Q → queue = Q.items ++ next :: rest →
        Member t (disj (S.sys.itemQ next).val (S.sys.spec next.1).d.val)) } := by
  classical
  induction rem generalizing m P with
  | nil =>
    refine ⟨.good P, hCons, ⟨[], hSplit⟩, fun _ _ => rfl, ?_⟩
    intro m' Q next rest hEq hQ
    cases hEq
    rw [List.append_nil] at hSplit
    have hLen := congrArg List.length (hSplit.symm.trans hQ)
    simp at hLen
  | cons item rest ih =>
    by_cases hQD : Member t (disj (S.sys.itemQ item).val (S.sys.spec item.1).d.val)
    · refine ⟨.good P, hCons, ⟨item :: rest, hSplit⟩, fun _ _ => rfl, ?_⟩
      intro m' Q next rest' hEq hQ
      cases hEq
      have hTail := List.append_cancel_left (hSplit.symm.trans hQ)
      have hNextEq : item = next := (List.cons.inj hTail).1
      exact hNextEq ▸ hQD
    · have hItemNotInP : item ∉ P.items := by
        have hnd := hSplit ▸ hNodup
        intro hMem
        exact (List.nodup_append.mp hnd).2.2 item hMem item List.mem_cons_self rfl
      have hPSub : ∀ it ∈ P.items, it ∈ queue := fun it hit => hSplit ▸ List.mem_append_left _ hit
      have hItemMem : item ∈ queue := hSplit ▸ List.mem_append_right _ List.mem_cons_self
      have hModCompat : m.compatible item.1 := S.queueCompat_implies_compatible hCompat P hPSub hItemMem
      have hExtCons := S.consistent_extend_item ht item hCons (hW item hItemMem) hQD
      obtain ⟨C1, hC1Cons, hC1Items, hC1Old, _⟩ :=
        S.sys.extendPrefix P item hModCompat ht hExtCons
      cases hC1 : C1 with
      | good P1 =>
        rw [hC1] at hC1Cons hC1Items hC1Old
        simp only [RequestSystem.ConfiguredPrefix.items] at hC1Items
        have hSplit1 : queue = P1.items ++ rest := by
          rw [hSplit, hC1Items, List.append_assoc, List.singleton_append]
        obtain ⟨C2, hC2Cons, hC2Pref, hC2Old, hC2Max⟩ := ih P1 hSplit1 hC1Cons
        refine ⟨C2, hC2Cons, hC2Pref, ?_, hC2Max⟩
        intro it hit
        have hItInP1 : it ∈ P1.items := hC1Items ▸ List.mem_append_left _ hit
        have hNe : it ≠ item := fun eq => hItemNotInP (eq ▸ hit)
        exact (hC2Old it hItInP1).trans (hC1Old it hNe)
      | trans par1 it1 hc1 r1 =>
        rw [hC1] at hC1Cons hC1Items hC1Old
        refine ⟨.trans par1 it1 hc1 r1, hC1Cons,
          ⟨rest, by rw [hSplit, hC1Items, List.append_assoc, List.singleton_append]⟩, ?_, ?_⟩
        · intro it hit
          have hNe : it ≠ item := fun eq => hItemNotInP (eq ▸ hit)
          exact hC1Old it hNe
        · intro _ _ _ _ hEq; cases hEq

/-! ### TreeNode and one-step joint successor selection (Sections 9 & 10.1) -/

/-- State invariant carried by every node in the constructed history tree. -/
structure TreeNode (S : SteppedRequestSystem n) where
  cube : Formula n
  cube_mem : cube ∈ cubes S.base
  queue : List S.sys.Item
  queue_nodup : queue.Nodup
  queue_compat : S.QueueCompat queue
  queue_W : ∀ it ∈ queue, Member cube (S.sys.spec it.1).W.val
  cfg : S.sys.ConfiguredPrefix
  cfg_prefix : ∃ tail, queue = cfg.items ++ tail
  cfg_cons : Consistent (conj cube cfg.current.val)
  cfg_max : ∀ {m} (P : S.sys.GoodPrefix m) (next : S.sys.Item) (rest : List S.sys.Item),
    cfg = .good P → queue = P.items ++ next :: rest →
    Member cube (disj (S.sys.itemQ next).val (S.sys.spec next.1).d.val)

theorem TreeNode.cube_cons (u : TreeNode S) : Consistent u.cube :=
  u.cfg_cons.consequence (tautology _ (by simp; intro _ h _; exact h))

theorem TreeNode.cfg_nodup (u : TreeNode S) : u.cfg.items.Nodup := by
  obtain ⟨tail, hEq⟩ := u.cfg_prefix
  exact (List.nodup_append.mp (hEq ▸ u.queue_nodup)).1

/-- Root node of the history tree: empty queue and empty configured prefix. -/
def rootNode (root : Vertex S.base) : TreeNode S where
  cube := root.val
  cube_mem := root.property.1
  queue := []
  queue_nodup := List.nodup_nil
  queue_compat := ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  queue_W := fun _ h => by cases h
  cfg := .good .empty
  cfg_prefix := ⟨[], rfl⟩
  cfg_cons := root.property.2.consequence (tautology _ (by simp [RequestSystem.ConfiguredPrefix.current,
    RequestSystem.GoodPrefix.cert, RequestSystem.emptyCert]))
  cfg_max := fun _ _ _ _ hEq => by
    have hLen := congrArg List.length hEq
    simp at hLen

/-- All step targets of a `GoodPrefix` and its strict prefixes (finite list). -/
noncomputable def goodStepTargets : {m : S.sys.Modality} → S.sys.GoodPrefix m → List F
  | _, .empty => [(RequestSystem.GoodPrefix.empty (sys := S.sys)).stepTarget.val]
  | _, .cons parent item hCompat r =>
      (RequestSystem.GoodPrefix.cons parent item hCompat r).stepTarget.val :: goodStepTargets parent

noncomputable def cfgStepTargets : S.sys.ConfiguredPrefix → List F
  | .good P => S.goodStepTargets P
  | .trans parent item hCompat r =>
      (RequestSystem.ConfiguredPrefix.trans parent item hCompat r).stepTarget.val ::
        S.goodStepTargets parent

theorem activePrefix_stepTarget_mem_good (active : S.sys.ReqId → Prop)
    {m : S.sys.Modality} (P : S.sys.GoodPrefix m) :
    (P.activePrefix active).stepTarget.val ∈ S.goodStepTargets P := by
  induction P with
  | empty => simp [RequestSystem.GoodPrefix.activePrefix, RequestSystem.ConfiguredPrefix.stepTarget, goodStepTargets]
  | cons parent item hCompat r ih =>
    unfold RequestSystem.GoodPrefix.activePrefix
    split
    · simp [RequestSystem.ConfiguredPrefix.stepTarget, goodStepTargets]
    · exact List.mem_cons_of_mem _ ih

theorem activePrefix_stepTarget_mem (active : S.sys.ReqId → Prop) (C : S.sys.ConfiguredPrefix) :
    (C.activePrefix active).stepTarget.val ∈ S.cfgStepTargets C := by
  classical
  cases C with
  | good P => exact S.activePrefix_stepTarget_mem_good active P
  | trans parent item hCompat r =>
    simp only [RequestSystem.ConfiguredPrefix.activePrefix]
    by_cases hAll : ∀ it ∈ (RequestSystem.ConfiguredPrefix.trans parent item hCompat r).items, active it.1
    · rw [ite_eq_left hAll]; simp [cfgStepTargets]
    · rw [ite_eq_right hAll]; exact List.mem_cons_of_mem _ (S.activePrefix_stepTarget_mem_good active parent)

/-- Target refinement formula list for node `u`. -/
noncomputable def nodeNames (u : TreeNode S) : List F :=
  S.base ++ S.cfgStepTargets u.cfg

private theorem cube_eval_congr {fs : List F} {t : F} (ht : t ∈ cubes fs)
    {v w : F → Prop} (hSame : ∀ f ∈ fs, eval v f ↔ eval w f) :
    eval v t ↔ eval w t := by
  induction fs generalizing t with
  | nil =>
    have hEq : t = top := by simpa [cubes] using ht
    subst hEq; simp
  | cons a rest ih =>
    obtain ⟨t', ht', rfl | rfl⟩ := mem_cubes.mp ht
    · exact and_congr (hSame a List.mem_cons_self)
        (ih ht' (fun f hf => hSame f (List.mem_cons_of_mem _ hf)))
    · exact and_congr (not_congr (hSame a List.mem_cons_self))
        (ih ht' (fun f hf => hSame f (List.mem_cons_of_mem _ hf)))

/-- Extract the unique base cube entailed by `letter names code` when `S.base ⊆ names`. -/
theorem extract_base_cube {names : List F} (hSub : ∀ f ∈ S.base, f ∈ names)
    (code : BitVec names.length) (hCons : Consistent (letter names code)) :
    ∃ t ∈ cubes S.base, Proves (imp (letter names code) t) := by
  obtain ⟨v, hCode, hRules⟩ := assignment hCons [orList (cubes S.base)] (by simpa using cover S.base)
  obtain ⟨t, ht, htv⟩ := (eval_orList v (cubes S.base)).mp (hRules _ List.mem_cons_self)
  refine ⟨t, ht, tautology _ (fun w => (eval_imp ..).mpr (fun hw => ?_))⟩
  have hEqRead : reading names v = reading names w :=
    ((letter_correct names code v).mp hCode).trans ((letter_correct names code w).mp hw).symm
  refine (cube_eval_congr ht (fun f hf => ?_)).mp htv
  have hfNames : f ∈ names := hSub f hf
  have h1 := (accepts_reading names hfNames v).symm
  have h2 := (accepts_reading names hfNames w).symm
  rw [hEqRead] at h1
  exact h1.trans h2.symm

/-! ### Joint activation and one-step successor selection (Section 9) -/

def activePos (joint : Profile n S.numPos S.numNeg) (i : Fin S.numPos) : Prop :=
  ∀ a, Reports.Member (S.posReq i).coal a → (joint a).1 = some i

def activeNeg (joint : Profile n S.numPos S.numNeg) (j : Fin S.numNeg) : Prop :=
  (Reports.tally (fun a => (joint a).2) (List.finRange n)).toNat = j.val ∧
    ∀ a, ¬ Reports.Member (S.negReq j).coal a → (joint a).1 = none

def activeReq (joint : Profile n S.numPos S.numNeg) : S.sys.ReqId → Prop
  | .inl i => S.activePos joint i
  | .inr j => S.activeNeg joint j

noncomputable def nodeReqs (u : TreeNode S) :
    JointAction.Requests n S.numPos S.numNeg (BitVec (S.nodeNames u).length) where
  positive i := ⟨(S.posReq i).coal, by
    classical
    exact if Member u.cube (S.posReq i).W.val then
      accepts (S.nodeNames u) (S.sys.spec (S.nextReq u.cube (.inl i))).W.val
    else whole⟩
  negative j := ⟨(S.negReq j).coal, by
    classical
    exact if Member u.cube (S.negReq j).W.val then
      accepts (S.nodeNames u) (S.sys.spec (S.nextReq u.cube (.inr j))).W.val
    else whole⟩

/-- One fixed source refinement row for node `u` (Section 9.1). -/
noncomputable def nodeRow (u : TreeNode S) :
    { row : F // row ∈ cubes (tests .next (S.nodeNames u)) ∧
      Consistent (conj (conj u.cube u.cfg.current.val) row) } := by
  classical
  have h := choose_initial (tests .next (S.nodeNames u)) u.cfg_cons
  let d := Classical.choose h
  have hd := Classical.choose_spec h
  exact ⟨d.val, d.property.1, hd⟩

private theorem coal_of_posIds (u : TreeNode S) (ids : List (Fin S.numPos)) :
    coalitionOf (ids.map (S.nodeReqs u).positive) = S.orCoalList ids := by
  induction ids with
  | nil => rfl
  | cons a rest ih =>
    change (S.posReq a).coal ||| coalitionOf (rest.map (S.nodeReqs u).positive) =
      (S.posReq a).coal ||| S.orCoalList rest
    rw [ih]

/-- Select the joint target atom `code` for node `u` and joint profile `joint` (Lemma 9.1). -/
noncomputable def selectCode (u : TreeNode S) (joint : Profile n S.numPos S.numNeg) :
    { code : BitVec (S.nodeNames u).length //
      let Cact := u.cfg.activePrefix (S.activeReq joint)
      let row := (S.nodeRow u).val
      let power := powers .next (S.nodeNames u) row
      let plan : JointAction.Prefix S.numPos S.numNeg (BitVec (S.nodeNames u).length) :=
        ⟨Cact.mod.posIds, Cact.mod.negId, accepts (S.nodeNames u) Cact.stepTarget.val⟩
      Selected (S.nodeReqs u) joint plan power code } := by
  classical
  let names := S.nodeNames u
  let row := (S.nodeRow u).val
  have hRowMem := (S.nodeRow u).property.1
  have hRowCons := (S.nodeRow u).property.2
  have hRowOnlyCons : Consistent row := hRowCons.consequence (tautology _ (by simp [row]))
  let power := powers .next names row
  have hLaws : Laws power := type_laws .next names hRowMem hRowOnlyCons
  let Cact := u.cfg.activePrefix (S.activeReq joint)
  let plan : JointAction.Prefix S.numPos S.numNeg (BitVec names.length) :=
    ⟨Cact.mod.posIds, Cact.mod.negId, accepts names Cact.stepTarget.val⟩
  have hReady : plan.Ready (S.nodeReqs u) joint power := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact u.cfg.activePrefix_mod_active (S.activeReq joint) (.inl i) hi
    · intro j hj
      exact u.cfg.activePrefix_mod_active (S.activeReq joint) (.inr j) hj
    · have hStepListed : Cact.stepTarget.val ∈ names :=
        List.mem_append_right _ (S.activePrefix_stepTarget_mem (S.activeReq joint) u.cfg)
      have hStepImp : Proves (imp (conj u.cube u.cfg.current.val)
          (op Cact.mod.pol Cact.mod.coal (nextTime Cact.stepTarget.val))) :=
        imp_trans (tautology _ (by simp))
          (imp_trans (u.cfg.activePrefix_current (S.activeReq joint)) Cact.stepCert)
      have hCoalEq : plan.coalition (S.nodeReqs u) = Cact.mod.posCoal :=
        (S.coal_of_posIds u Cact.mod.posIds).trans (S.configuredPrefix_posCoal_eq Cact).symm
      cases hNeg : Cact.mod.negId with
      | none =>
        have hPol : Cact.mod.pol = .direct := by simp [RequestSystem.Modality.pol, hNeg]
        have hCoal : Cact.mod.coal = Cact.mod.posCoal := by simp [RequestSystem.Modality.coal, hNeg]
        rw [hPol, hCoal] at hStepImp
        simp only [plan, hNeg]
        rw [show JointAction.Prefix.coalition ⟨Cact.mod.posIds, none, accepts names Cact.stepTarget.val⟩ (S.nodeReqs u) = Cact.mod.posCoal from hCoalEq]
        exact positive_from_source names hRowMem hRowCons Cact.mod.posCoal hStepListed hStepImp
      | some j =>
        have hPol : Cact.mod.pol = .dual := by simp [RequestSystem.Modality.pol, hNeg]
        have hCoal : Cact.mod.coal = (S.negReq j).coal &&& ~~~Cact.mod.posCoal := by
          simp [RequestSystem.Modality.coal, hNeg]
        rw [hPol, hCoal] at hStepImp
        simp only [plan, hNeg]
        rw [show JointAction.Prefix.coalition ⟨Cact.mod.posIds, some j, accepts names Cact.stepTarget.val⟩ (S.nodeReqs u) = Cact.mod.posCoal from hCoalEq]
        exact negative_from_source names hRowMem hRowCons
          ((S.negReq j).coal &&& ~~~Cact.mod.posCoal) hStepListed hStepImp
  have hPosPower : ∀ i, power ((S.nodeReqs u).positive i).coalition ((S.nodeReqs u).positive i).target := by
    intro i
    change power (S.posReq i).coal _
    by_cases hW : Member u.cube (S.posReq i).W.val
    · simp only [nodeReqs, hW, ↓reduceIte]
      have hListed : (S.sys.spec (S.nextReq u.cube (.inl i))).W.val ∈ names :=
        List.mem_append_left _ (S.base_has_W _)
      have hStep := S.nextReq_step u.cube u.cube_mem u.cube_cons (.inl i) hW
      have hPol := S.pos_pol i
      simp only [RequestSystem.spec, hPol, op] at hStep
      exact positive_from_source names hRowMem hRowCons (S.posReq i).coal hListed
        (imp_trans (tautology _ (by simp; grind)) hStep)
    · simp only [nodeReqs, hW, ↓reduceIte]
      exact hLaws.live _
  have hNegPower : ∀ j, Hit power ((S.nodeReqs u).negative j) := by
    intro j
    by_cases hW : Member u.cube (S.negReq j).W.val
    · have hListed : (S.sys.spec (S.nextReq u.cube (.inr j))).W.val ∈ names :=
        List.mem_append_left _ (S.base_has_W _)
      have hStep := S.nextReq_step u.cube u.cube_mem u.cube_cons (.inr j) hW
      have hPol := S.neg_pol j
      simp only [RequestSystem.spec, hPol, op] at hStep
      have hHit := negative_from_source names hRowMem hRowCons (S.negReq j).coal hListed
        (imp_trans (tautology _ (by simp; grind)) hStep)
      simpa only [nodeReqs, hW, ↓reduceIte] using hHit
    · intro X hX
      apply Classical.byContradiction
      intro hEmpty
      apply hLaws.safe (S.negReq j).coal
      exact hLaws.up _ X empty (fun v hv => hEmpty ⟨v, hv, by simp [nodeReqs, hW, whole]⟩) hX
  have hSel := JointAction.select (S.nodeReqs u) joint plan hLaws (finite_alphabet _)
    hReady hPosPower hNegPower
  exact ⟨Classical.choose hSel, Classical.choose_spec hSel⟩

/-! ### Queue update and successor TreeNode construction (Sections 9.4 & 10.1) -/

/-- Whether an old queue item is retained in place (Section 10.1 item 2). -/
noncomputable def retainFlag (u : TreeNode S) (joint : Profile n S.numPos S.numNeg)
    (tNext : F) (it : S.sys.Item) : Bool := by
  classical
  exact decide (S.activeReq joint it.1 ∧
    ¬ Member u.cube (S.sys.spec it.1).d.val ∧
    ¬ Member tNext (disj (S.sys.itemQ it).val (S.sys.spec it.1).d.val))

/-- Incoming items appended at the tail: all items of updated active true requests. -/
noncomputable def incomingItems (u : TreeNode S) (joint : Profile n S.numPos S.numNeg) :
    List S.sys.Item := by
  classical
  exact S.allItems.filter fun it =>
    decide (∃ r : S.sys.ReqId, Member u.cube (S.sys.spec r).W.val ∧
      S.activeReq joint r ∧ S.nextReq u.cube r = it.1)

private theorem scan_nodup {α : Type _} [DecidableEq α] {seen rest : List α} (h : seen.Nodup) :
    (MonitorOrder.scan seen rest).Nodup := by
  induction rest generalizing seen with
  | nil => exact h
  | cons a rest ih =>
    unfold MonitorOrder.scan
    split
    · exact ih h
    · rename_i hNot
      apply ih
      exact List.nodup_append.mpr ⟨h, List.pairwise_singleton _ a,
        fun x hx y hy heq => hNot (by subst heq; rw [List.mem_singleton.mp hy] at hx; exact hx)⟩

private theorem mem_scan_iff {α : Type _} [DecidableEq α] {seen rest : List α} {x : α} :
    x ∈ MonitorOrder.scan seen rest ↔ x ∈ seen ∨ x ∈ rest := by
  constructor
  · intro hx
    induction rest generalizing seen with
    | nil => exact Or.inl hx
    | cons a rest ih =>
      unfold MonitorOrder.scan at hx
      split at hx
      · rcases ih hx with hs | hr
        · exact Or.inl hs
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases ih hx with hs | hr
        · rcases List.mem_append.mp hs with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_singleton.mp h2 ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ hr)
  · exact MonitorOrder.mem_scan seen rest

private theorem queue_update_mem_origin (u : TreeNode S) (joint : Profile n S.numPos S.numNeg)
    (tNext : F) {it : S.sys.Item}
    (hMem : it ∈ QueueOrder.update u.queue (S.retainFlag u joint tNext) (S.incomingItems u joint)) :
    ∃ r : S.sys.ReqId, Member u.cube (S.sys.spec r).W.val ∧
      S.activeReq joint r ∧ S.nextReq u.cube r = it.1 := by
  classical
  rcases mem_scan_iff.mp hMem with hRet | hInc
  · obtain ⟨hInQ, hFlag⟩ := List.mem_filter.mp hRet
    obtain ⟨hAct, hNd, _⟩ := of_decide_eq_true hFlag
    exact ⟨it.1, u.queue_W it hInQ, hAct, S.nextReq_same u.cube u.cube_mem u.cube_cons it.1 hNd⟩
  · exact of_decide_eq_true (List.mem_filter.mp hInc).2

private theorem queue_update_compat (u : TreeNode S) (joint : Profile n S.numPos S.numNeg)
    (tNext : F) :
    S.QueueCompat (QueueOrder.update u.queue (S.retainFlag u joint tNext) (S.incomingItems u joint)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro it1 h1 it2 h2 i1 i2 e1 e2 hne
    obtain ⟨r1, _, hAct1, hNext1⟩ := S.queue_update_mem_origin u joint tNext h1
    obtain ⟨r2, _, hAct2, hNext2⟩ := S.queue_update_mem_origin u joint tNext h2
    cases r1 with
    | inr j1 =>
      obtain ⟨j1', hEq, _⟩ := S.nextReq_neg u.cube j1
      rw [hEq, e1] at hNext1; cases hNext1
    | inl k1 =>
      obtain ⟨k1', hEq1, hCoal1⟩ := S.nextReq_pos u.cube k1
      have hk1 : k1' = i1 := Sum.inl.inj (hEq1.symm.trans (hNext1.trans e1))
      cases r2 with
      | inr j2 =>
        obtain ⟨j2', hEq, _⟩ := S.nextReq_neg u.cube j2
        rw [hEq, e2] at hNext2; cases hNext2
      | inl k2 =>
        obtain ⟨k2', hEq2, hCoal2⟩ := S.nextReq_pos u.cube k2
        have hk2 : k2' = i2 := Sum.inl.inj (hEq2.symm.trans (hNext2.trans e2))
        have hneK : k1 ≠ k2 := by
          intro hEqK
          apply hne
          rw [← hk1, ← hk2]
          exact Sum.inl.inj (hEq1.symm.trans (hEqK ▸ hEq2))
        rw [← hk1, ← hk2, hCoal1, hCoal2]
        exact JointAction.positive_disjoint (S.nodeReqs u) joint hAct1 hAct2 hneK
  · intro it1 h1 it2 h2 j1 j2 e1 e2
    obtain ⟨r1, _, hAct1, hNext1⟩ := S.queue_update_mem_origin u joint tNext h1
    obtain ⟨r2, _, hAct2, hNext2⟩ := S.queue_update_mem_origin u joint tNext h2
    cases r1 with
    | inl i1 =>
      obtain ⟨i1', hEq, _⟩ := S.nextReq_pos u.cube i1
      rw [hEq, e1] at hNext1; cases hNext1
    | inr k1 =>
      obtain ⟨k1', hEq1, _⟩ := S.nextReq_neg u.cube k1
      have hk1 : k1' = j1 := Sum.inr.inj (hEq1.symm.trans (hNext1.trans e1))
      cases r2 with
      | inl i2 =>
        obtain ⟨i2', hEq, _⟩ := S.nextReq_pos u.cube i2
        rw [hEq, e2] at hNext2; cases hNext2
      | inr k2 =>
        obtain ⟨k2', hEq2, _⟩ := S.nextReq_neg u.cube k2
        have hk2 : k2' = j2 := Sum.inr.inj (hEq2.symm.trans (hNext2.trans e2))
        have hEqK : k1 = k2 := JointAction.negative_unique (S.nodeReqs u) joint hAct1 hAct2
        rw [← hk1, ← hk2]
        exact Sum.inr.inj (hEq1.symm.trans (hEqK ▸ hEq2))
  · intro it1 h1 it2 h2 i j e1 e2
    obtain ⟨r1, _, hAct1, hNext1⟩ := S.queue_update_mem_origin u joint tNext h1
    obtain ⟨r2, _, hAct2, hNext2⟩ := S.queue_update_mem_origin u joint tNext h2
    cases r1 with
    | inr j1 =>
      obtain ⟨j1', hEq, _⟩ := S.nextReq_neg u.cube j1
      rw [hEq, e1] at hNext1; cases hNext1
    | inl k1 =>
      obtain ⟨k1', hEq1, hCoal1⟩ := S.nextReq_pos u.cube k1
      have hk1 : k1' = i := Sum.inl.inj (hEq1.symm.trans (hNext1.trans e1))
      cases r2 with
      | inl i2 =>
        obtain ⟨i2', hEq, _⟩ := S.nextReq_pos u.cube i2
        rw [hEq, e2] at hNext2; cases hNext2
      | inr k2 =>
        obtain ⟨k2', hEq2, hCoal2⟩ := S.nextReq_neg u.cube k2
        have hk2 : k2' = j := Sum.inr.inj (hEq2.symm.trans (hNext2.trans e2))
        rw [← hk1, ← hk2, hCoal1, hCoal2]
        apply BitVec.eq_of_getElem_eq
        intro b hb
        simp only [BitVec.getElem_and]
        cases hBit : (S.posReq k1).coal[b] with
        | false => simp
        | true =>
          have hMem : Reports.Member (S.posReq k1).coal ⟨b, hb⟩ := hBit
          have hIn := JointAction.positive_inside_negative (S.nodeReqs u) joint hAct1 hAct2 hMem
          change (S.negReq k2).coal[b] = true at hIn
          simp [hIn]

private theorem prefix_of_filter_update {α : Type _} [DecidableEq α]
    {q pref tail inc : List α} {ret : α → Bool}
    (hSplit : q = pref ++ tail) (hAll : ∀ x ∈ pref, ret x = true) :
    ∃ rest, QueueOrder.update q ret inc = pref ++ rest := by
  have hFilt : q.filter ret = pref ++ tail.filter ret := by
    rw [hSplit, List.filter_append]
    congr 1
    exact List.filter_eq_self.mpr hAll
  obtain ⟨suf, hScan⟩ := MonitorOrder.scan_extends (q.filter ret) inc
  exact ⟨tail.filter ret ++ suf, by rw [QueueOrder.update, hScan, hFilt, List.append_assoc]⟩

/-- Helper: `activePrefix` of a `GoodPrefix` is a prefix of `P.items`. -/
private theorem goodPrefix_active_is_prefix (active : S.sys.ReqId → Prop)
    {m : S.sys.Modality} (P : S.sys.GoodPrefix m) :
    ∃ tail, P.items = (P.activePrefix active).items ++ tail := by
  classical
  induction P with
  | empty => exact ⟨[], rfl⟩
  | cons parent item hCompat r ih =>
    unfold RequestSystem.GoodPrefix.activePrefix
    by_cases hAll : ∀ it ∈ (RequestSystem.GoodPrefix.cons parent item hCompat r).items, active it.1
    · rw [ite_eq_left hAll]; exact ⟨[], by simp [RequestSystem.ConfiguredPrefix.items]⟩
    · rw [ite_eq_right hAll]
      obtain ⟨tail, hEq⟩ := ih
      exact ⟨tail ++ [item], by simp [RequestSystem.GoodPrefix.items, hEq, List.append_assoc]⟩

private theorem cfg_active_is_prefix (active : S.sys.ReqId → Prop) (C : S.sys.ConfiguredPrefix) :
    ∃ tail, C.items = (C.activePrefix active).items ++ tail := by
  classical
  cases C with
  | good P => exact S.goodPrefix_active_is_prefix active P
  | trans parent item hCompat r =>
    simp only [RequestSystem.ConfiguredPrefix.activePrefix]
    by_cases hAll : ∀ it ∈ (RequestSystem.ConfiguredPrefix.trans parent item hCompat r).items, active it.1
    · rw [ite_eq_left hAll]; exact ⟨[], by simp⟩
    · rw [ite_eq_right hAll]
      obtain ⟨tail, hEq⟩ := S.goodPrefix_active_is_prefix active parent
      exact ⟨tail ++ [item], by simp [RequestSystem.ConfiguredPrefix.items, hEq, List.append_assoc]⟩

/-- Helper: `GoodPrefix.cert.J` entails `¬d_r` for every `r` in `P`'s modality. -/
private theorem cfg_not_d (u : TreeNode S) (C : S.sys.ConfiguredPrefix)
    (hCurr : Proves (imp u.cfg.current.val C.current.val))
    {r : S.sys.ReqId} (hMem : C.mod.mem r) :
    ¬ Member u.cube (S.sys.spec r).d.val := by
  intro hd
  have hImp : Proves (imp (conj u.cube u.cfg.current.val) (neg (S.sys.spec r).d.val)) := by
    have hCImp : Proves (imp C.current.val (neg (S.sys.spec r).d.val)) := by
      cases C with
      | good P => exact imp_trans (P.cert.J_implies_W r hMem) (tautology _ (by simp))
      | trans par it hc rnd =>
        let M := S.sys.mergeCert par.cert it.1 hc
        have h1 : Proves (imp (RequestSystem.ConfiguredPrefix.trans par it hc rnd).current.val M.J.val) :=
          tautology _ (by simp [RequestSystem.ConfiguredPrefix.current, transFormula, F0]; grind)
        exact imp_trans h1 (imp_trans (M.J_implies_W r hMem) (tautology _ (by simp)))
    exact imp_trans (tautology _ (by simp)) (imp_trans hCurr hCImp)
  obtain ⟨v, ⟨hCube, hCur⟩, hRules⟩ := assignment u.cfg_cons [imp (conj u.cube u.cfg.current.val) (neg (S.sys.spec r).d.val)]
    (by simpa using hImp)
  exact (eval_imp ..).mp (hRules _ List.mem_cons_self) ⟨hCube, hCur⟩ (hd v hCube)

/-- Packaging the one-step transition data and invariants for `stepNode`. -/
structure StepResult (u : TreeNode S) (joint : Profile n S.numPos S.numNeg) where
  next : TreeNode S
  edge : Edge u.cube next.cube
  queue_eq : next.queue = QueueOrder.update u.queue (S.retainFlag u joint next.cube) (S.incomingItems u joint)
  decomp_outcome : S.sys.DecompOutcome next.cube (u.cfg.activePrefix (S.activeReq joint))
  /-- Level preservation & progress wrt the active prefix `Cact`. -/
  level_of_kept : ∀ {m} (P : S.sys.GoodPrefix m) (heq : u.cfg.activePrefix (S.activeReq joint) = .good P)
      (hcons : Consistent (conj next.cube P.cert.J.val)),
      decomp_outcome = .kept P heq hcons →
      ∀ it ∈ (S.retainGoodPrefix (S.retainFlag u joint next.cube) P).2.items,
        next.cfg.levelOf it = P.levelOf it
  level_of_dropped : ∀ {m} (par : S.sys.GoodPrefix m) (item : S.sys.Item)
      (hc : m.compatible item.1) (oldL : Level) (nextC : S.sys.ConfiguredPrefix)
      (oh : (u.cfg.activePrefix (S.activeReq joint)).levelOf item = some oldL)
      (ps : ∀ it, it ∈ par.items → (u.cfg.activePrefix (S.activeReq joint)).levelOf it = par.levelOf it)
      (pe : ∃ tl, (u.cfg.activePrefix (S.activeReq joint)).items = par.items ++ item :: tl)
      (ni : nextC.items = par.items ++ [item])
      (np : ∀ it, it ≠ item → nextC.levelOf it = par.levelOf it)
      (nl : ∃ newL, nextC.levelOf item = some newL ∧ newL.index < oldL.index)
      (nip : Proves (imp nextC.current.val par.cert.J.val))
      (hcns : Consistent (conj next.cube nextC.current.val)),
      decomp_outcome = .dropped par item hc oldL nextC oh ps pe ni np nl nip hcns →
      (∀ it ∈ (S.retainGoodPrefix (S.retainFlag u joint next.cube) par).2.items,
        next.cfg.levelOf it = par.levelOf it) ∧
      ((∀ it ∈ par.items, S.retainFlag u joint next.cube it = true) →
        S.retainFlag u joint next.cube item = true →
        ∀ it ∈ nextC.items, next.cfg.levelOf it = nextC.levelOf it)
  level_of_reset : ∀ {m} (par : S.sys.GoodPrefix m) (item : S.sys.Item)
      (ps : ∀ it, it ∈ par.items → (u.cfg.activePrefix (S.activeReq joint)).levelOf it = par.levelOf it)
      (pe : ∃ tl, (u.cfg.activePrefix (S.activeReq joint)).items = par.items ++ item :: tl)
      (hit : Member next.cube (disj (S.sys.itemQ item).val (S.sys.spec item.1).d.val))
      (hcns : Consistent (conj next.cube par.cert.J.val)),
      decomp_outcome = .reset par item ps pe hit hcns →
      ∀ it ∈ (S.retainGoodPrefix (S.retainFlag u joint next.cube) par).2.items,
        next.cfg.levelOf it = par.levelOf it

/-- Build the successor node and verify all one-step invariants (Sections 9.4 & 10.1). -/
noncomputable def stepResult (u : TreeNode S) (joint : Profile n S.numPos S.numNeg) :
    S.StepResult u joint := by
  classical
  let names := S.nodeNames u
  let row := (S.nodeRow u).val
  have hRowMem := (S.nodeRow u).property.1
  have hRowCons := (S.nodeRow u).property.2
  let Cact := u.cfg.activePrefix (S.activeReq joint)
  let sel := S.selectCode u joint
  let code := sel.val
  have hSel := sel.property
  let xi := letter names code
  have hSourceState : Formula.isState (conj (conj u.cube u.cfg.current.val) row) = true :=
    conj_isState (conj_isState (cube_state S.base S.baseState u.cube_mem) u.cfg.current.property)
      (cube_state _ (fun _ hf => tests_state .next names hf) hRowMem)
  have hSuccCons : Consistent (conj (conj (conj u.cube u.cfg.current.val) row) (nextTime xi)) :=
    supported_successor .next hSourceState hRowCons names code hRowMem hSel.1
  have hXiCons : Consistent xi := by
    intro hNo
    have hXNeg : Proves (imp (nextTime (neg xi)) (neg (nextTime xi))) := by
      have hLin : Linear (imp (nextTime (neg (.atom 0))) (neg (nextTime (.atom 0))) : Formula n) :=
        linearImp (.next (.neg (.atom 0))) (.neg (.next (.atom 0)))
      simpa [Expr.subst, imp, neg] using
        proves_subst_of_word_valid hLin (fun w k => by simp [LinearWords.holds]) (fun _ => xi)
    have hNegX : Proves (neg (nextTime xi)) := fromTwo hXNeg (necX hNo) (by simp)
    exact hSuccCons (fromOne hNegX (by simp [xi]; grind))
  have hBaseSub : ∀ f ∈ S.base, f ∈ names := fun f hf => List.mem_append_left _ hf
  have hBaseEx := S.extract_base_cube hBaseSub code hXiCons
  let t' := Classical.choose hBaseEx
  have ht'Mem : t' ∈ cubes S.base := (Classical.choose_spec hBaseEx).1
  have hXiT' : Proves (imp xi t') := (Classical.choose_spec hBaseEx).2
  have hEdge : Edge u.cube t' :=
    hSuccCons.consequence (fromOne (mapX hXiT') (by simp; grind))
  have hStepListed : Cact.stepTarget.val ∈ names :=
    List.mem_append_right _ (S.activePrefix_stepTarget_mem (S.activeReq joint) u.cfg)
  have hXiStep : Proves (imp xi Cact.stepTarget.val) :=
    label_entails_target names hStepListed hSel.2.1
  have hNextW : ∀ r : S.sys.ReqId, Member u.cube (S.sys.spec r).W.val → S.activeReq joint r →
      Member t' (S.sys.spec (S.nextReq u.cube r)).W.val := by
    intro r hW hAct
    have hXiW : Proves (imp xi (S.sys.spec (S.nextReq u.cube r)).W.val) := by
      by_cases hInC : Cact.mod.mem r
      · have hNd := S.cfg_not_d u Cact (u.cfg.activePrefix_current (S.activeReq joint)) hInC
        rw [S.nextReq_same u.cube u.cube_mem u.cube_cons r hNd]
        exact imp_trans hXiStep (Cact.stepTarget_implies_W r hInC)
      · cases r with
        | inl i =>
          have hTarget := hSel.2.2.1 i hAct hInC
          have hW' : Member u.cube (S.posReq i).W.val := hW
          dsimp only [nodeReqs] at hTarget
          rw [ite_eq_left hW'] at hTarget
          exact label_entails_target names (List.mem_append_left _ (S.base_has_W _)) hTarget
        | inr j =>
          have hTarget := hSel.2.2.2 j hAct hInC
          have hW' : Member u.cube (S.negReq j).W.val := hW
          dsimp only [nodeReqs] at hTarget
          rw [ite_eq_left hW'] at hTarget
          exact label_entails_target names (List.mem_append_left _ (S.base_has_W _)) hTarget
    obtain ⟨v, hv, hRules⟩ := assignment hXiCons [imp xi t', imp xi (S.sys.spec (S.nextReq u.cube r)).W.val] (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact hXiT'
      · exact hXiW)
    have htv := (eval_imp ..).mp (hRules _ List.mem_cons_self) hv
    have hWv := (eval_imp ..).mp (hRules _ (List.mem_cons_of_mem _ List.mem_cons_self)) hv
    exact (decides ht'Mem (S.base_has_W _) v htv).mpr hWv
  let ret := S.retainFlag u joint t'
  let inc := S.incomingItems u joint
  let queue' := QueueOrder.update u.queue ret inc
  have hQueueNodup : queue'.Nodup := scan_nodup (u.queue_nodup.filter _)
  have hQueueCompat : S.QueueCompat queue' := S.queue_update_compat u joint t'
  have hQueueW : ∀ it ∈ queue', Member t' (S.sys.spec it.1).W.val := by
    intro it hit
    obtain ⟨r, hW, hAct, hNext⟩ := S.queue_update_mem_origin u joint t' hit
    rw [← hNext]
    exact hNextW r hW hAct
  have hCactPrefix : ∃ tail, u.queue = Cact.items ++ tail := by
    obtain ⟨t1, h1⟩ := u.cfg_prefix
    obtain ⟨t2, h2⟩ := S.cfg_active_is_prefix (S.activeReq joint) u.cfg
    exact ⟨t2 ++ t1, by rw [h1, h2, List.append_assoc]⟩
  let outcome := S.sys.decomposeStep (fun it => ⟨S.base_has_Q it, S.base_has_d it.1⟩)
    Cact (u.cfg.activePrefix_nodup (S.activeReq joint) u.cfg_nodup) ht'Mem hXiCons hXiT' hXiStep
  let finishGood : ∀ {m : S.sys.Modality} (P : S.sys.GoodPrefix m),
      (∃ tail, u.queue = P.items ++ tail) → Consistent (conj t' P.cert.J.val) →
      { C : S.sys.ConfiguredPrefix //
        Consistent (conj t' C.current.val) ∧
        (∃ tail, queue' = C.items ++ tail) ∧
        (∀ it ∈ (S.retainGoodPrefix ret P).2.items, C.levelOf it = P.levelOf it) ∧
        (∀ {m'} (Q : S.sys.GoodPrefix m') (next : S.sys.Item) (rest : List S.sys.Item),
          C = .good Q → queue' = Q.items ++ next :: rest →
          Member t' (disj (S.sys.itemQ next).val (S.sys.spec next.1).d.val)) } := by
    intro m P hPref hCons
    let Pret := S.retainGoodPrefix ret P
    have hConsRet : Consistent (conj t' Pret.2.cert.J.val) :=
      hCons.consequence (fromOne (S.retainGoodPrefix_current ret P) (by simp; grind))
    have hPNodup : P.items.Nodup := by
      obtain ⟨tl, hEq⟩ := hPref
      exact (List.nodup_append.mp (hEq ▸ u.queue_nodup)).1
    have hPretPrefU : ∃ tl, u.queue = Pret.2.items ++ tl := by
      obtain ⟨t1, h1⟩ := hPref
      obtain ⟨t2, h2⟩ := S.retainGoodPrefix_prefix ret P
      exact ⟨t2 ++ t1, by rw [h1, h2, List.append_assoc]⟩
    let t1 := Classical.choose hPretPrefU
    have h1 : u.queue = Pret.2.items ++ t1 := Classical.choose_spec hPretPrefU
    have hRemEx : ∃ rem, queue' = Pret.2.items ++ rem :=
      prefix_of_filter_update h1 (S.retainGoodPrefix_all ret P)
    let rem := Classical.choose hRemEx
    have hRem : queue' = Pret.2.items ++ rem := Classical.choose_spec hRemEx
    let res := S.greedyExtend ht'Mem queue' hQueueNodup hQueueCompat hQueueW Pret.2 rem hRem hConsRet
    exact ⟨res.val, res.property.1, res.property.2.1,
      fun it hit => (res.property.2.2.1 it hit).trans (S.retainGoodPrefix_levelOf ret P hPNodup hit),
      res.property.2.2.2⟩
  cases hOut : outcome with
  | kept P heq hcons =>
    have hPref : ∃ tail, u.queue = P.items ++ tail := by
      obtain ⟨tl, htl⟩ := hCactPrefix
      exact ⟨tl, by simpa [heq, RequestSystem.ConfiguredPrefix.items] using htl⟩
    let res := finishGood P hPref hcons
    exact
      { next := ⟨t', ht'Mem, queue', hQueueNodup, hQueueCompat, hQueueW, res.val,
          res.property.2.1, res.property.1, res.property.2.2.2⟩
        edge := hEdge
        queue_eq := rfl
        decomp_outcome := outcome
        level_of_kept := fun P' heq' hcons' hEqO => by
          rw [hOut] at hEqO; cases hEqO; exact res.property.2.2.1
        level_of_dropped := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO
        level_of_reset := fun _ _ _ _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO }
  | dropped par item hc oldL nextC oh ps pe ni np nl nip hcns =>
    have hParPref : ∃ tl, u.queue = par.items ++ tl := by
      obtain ⟨tl1, h1⟩ := pe
      obtain ⟨tl2, h2⟩ := hCactPrefix
      exact ⟨item :: tl1 ++ tl2, by rw [h2, h1, List.append_assoc]⟩
    have hItemNotInPar : item ∉ par.items := by
      obtain ⟨tl1, h1⟩ := pe
      obtain ⟨tl2, h2⟩ := hCactPrefix
      have hnd := u.queue_nodup
      rw [h2, h1, List.append_assoc] at hnd
      intro hMem
      exact (List.nodup_append.mp hnd).2.2 item hMem item List.mem_cons_self rfl
    have hRetParSub : ∀ it ∈ (S.retainGoodPrefix ret par).2.items, it ∈ par.items := fun it hit => by
      obtain ⟨tl, htl⟩ := S.retainGoodPrefix_prefix ret par
      exact htl ▸ List.mem_append_left _ hit
    by_cases hNextPref : ∃ rem, queue' = nextC.items ++ rem
    · cases hNC : nextC with
      | good P' =>
        rw [hNC] at hcns hNextPref ni np
        let rem := Classical.choose hNextPref
        have hRem : queue' = P'.items ++ rem := Classical.choose_spec hNextPref
        let res := S.greedyExtend ht'Mem queue' hQueueNodup hQueueCompat hQueueW P' rem hRem hcns
        exact
          { next := ⟨t', ht'Mem, queue', hQueueNodup, hQueueCompat, hQueueW, res.val,
              res.property.2.1, res.property.1, res.property.2.2.2⟩
            edge := hEdge
            queue_eq := rfl
            decomp_outcome := outcome
            level_of_kept := fun _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO
            level_of_dropped := fun par' it' hc' oldL' nextC' oh' ps' pe' ni' np' nl' nip' hcns' hEqO => by
              rw [hOut] at hEqO; cases hEqO
              have niP : P'.items = par.items ++ [item] := ni
              refine ⟨fun it hit => ?_, fun _ _ it hit => ?_⟩
              · have hInPar := hRetParSub it hit
                have hInP' : it ∈ P'.items := niP ▸ List.mem_append_left _ hInPar
                have hne : it ≠ item := fun eq => hItemNotInPar (eq ▸ hInPar)
                exact (res.property.2.2.1 it hInP').trans (np it hne)
              · rw [hNC] at hit
                simpa [hNC, RequestSystem.ConfiguredPrefix.items, RequestSystem.ConfiguredPrefix.levelOf]
                  using res.property.2.2.1 it hit
            level_of_reset := fun _ _ _ _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO }
      | trans par' it' hc' r' =>
        rw [hNC] at hcns hNextPref ni np
        exact
          { next := ⟨t', ht'Mem, queue', hQueueNodup, hQueueCompat, hQueueW,
              .trans par' it' hc' r', hNextPref, hcns, fun _ _ _ hEq _ => by cases hEq⟩
            edge := hEdge
            queue_eq := rfl
            decomp_outcome := outcome
            level_of_kept := fun _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO
            level_of_dropped := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hEqO => by
              rw [hOut] at hEqO; cases hEqO
              refine ⟨fun it hit => ?_, fun _ _ it _ => by simp [hNC]⟩
              have hInPar := hRetParSub it hit
              have hne : it ≠ item := fun eq => hItemNotInPar (eq ▸ hInPar)
              exact np it hne
            level_of_reset := fun _ _ _ _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO }
    · have hParCons : Consistent (conj t' par.cert.J.val) :=
        hcns.consequence (fromOne nip (by simp; grind))
      let res := finishGood par hParPref hParCons
      exact
        { next := ⟨t', ht'Mem, queue', hQueueNodup, hQueueCompat, hQueueW, res.val,
            res.property.2.1, res.property.1, res.property.2.2.2⟩
          edge := hEdge
          queue_eq := rfl
          decomp_outcome := outcome
          level_of_kept := fun _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO
          level_of_dropped := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hEqO => by
            rw [hOut] at hEqO; cases hEqO
            refine ⟨res.property.2.2.1, fun hRetPar hRetIt => ?_⟩
            exfalso
            apply hNextPref
            obtain ⟨tl1, h1⟩ := pe
            obtain ⟨tl2, h2⟩ := hCactPrefix
            have hUeq : u.queue = nextC.items ++ (tl1 ++ tl2) := by
              simp [h2, h1, ni, List.append_assoc]
            have hAllRet : ∀ it ∈ nextC.items, ret it = true := by
              intro it hit
              rw [ni, List.mem_append, List.mem_singleton] at hit
              exact hit.elim (hRetPar it) (fun eq => eq ▸ hRetIt)
            exact prefix_of_filter_update hUeq hAllRet
          level_of_reset := fun _ _ _ _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO }
  | reset par item ps pe hit hcns =>
    have hParPref : ∃ tl, u.queue = par.items ++ tl := by
      obtain ⟨tl1, h1⟩ := pe
      obtain ⟨tl2, h2⟩ := hCactPrefix
      exact ⟨item :: tl1 ++ tl2, by rw [h2, h1, List.append_assoc]⟩
    let res := finishGood par hParPref hcns
    exact
      { next := ⟨t', ht'Mem, queue', hQueueNodup, hQueueCompat, hQueueW, res.val,
          res.property.2.1, res.property.1, res.property.2.2.2⟩
        edge := hEdge
        queue_eq := rfl
        decomp_outcome := outcome
        level_of_kept := fun _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO
        level_of_dropped := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hEqO => by rw [hOut] at hEqO; cases hEqO
        level_of_reset := fun _ _ _ _ _ _ hEqO => by
          rw [hOut] at hEqO; cases hEqO; exact res.property.2.2.1 }

noncomputable def stepNode (u : TreeNode S) (joint : Profile n S.numPos S.numNeg) : TreeNode S :=
  (S.stepResult u joint).next

/-! ### History-Tree Concurrent Game (Section 10.1) -/

/-- Node reached by executing a sequence of joint profiles (most recent at head) from `root`. -/
noncomputable def nodeAt (root : Vertex S.base) :
    List (Profile n S.numPos S.numNeg) → TreeNode S
  | [] => S.rootNode root
  | joint :: hist => S.stepNode (nodeAt root hist) joint

/-- The history-tree concurrent game model for a consistent root base cube. -/
noncomputable def treeGame (root : Vertex S.base) : Game.{u} n where
  State := ULift.{u} (List (Profile n S.numPos S.numNeg))
  nonemptyState := ⟨⟨[]⟩⟩
  Action := fun _ _ => ULift.{u} (Vote S.numPos S.numNeg)
  nonemptyAction := fun _ _ => ⟨⟨(none, 0)⟩⟩
  outcome := fun state move => ⟨(fun a => (move a).down) :: state.down⟩
  value := fun p state => Member (S.nodeAt root state.down).cube (.atom p)

theorem treeGame_step_profile (root : Vertex S.base) (word : (S.treeGame.{u} root).Path) (k : Nat) :
    ∃ joint : Profile n S.numPos S.numNeg,
      (word.val (k + 1)).down = joint :: (word.val k).down ∧
      S.nodeAt root (word.val (k + 1)).down = S.stepNode (S.nodeAt root (word.val k).down) joint := by
  obtain ⟨move, hMove⟩ := word.property k
  have hDown : (word.val (k + 1)).down = (fun a => (move a).down) :: (word.val k).down :=
    congrArg ULift.down hMove.symm
  refine ⟨fun a => (move a).down, hDown, ?_⟩
  rw [hDown]
  rfl

theorem treeGame_edge (root : Vertex S.base) (word : (S.treeGame.{u} root).Path) (k : Nat) :
    Edge (S.nodeAt root (word.val k).down).cube (S.nodeAt root (word.val (k + 1)).down).cube := by
  obtain ⟨joint, _, hNode⟩ := S.treeGame_step_profile root word k
  rw [hNode]
  exact (S.stepResult (S.nodeAt root (word.val k).down) joint).edge

/-! ### Lemma 10.1: Persistent Request Fairness -/

private theorem ahead_prefix_eq {α : Type _} [DecidableEq α] {pref tail : List α} {x : α}
    (hx : x ∈ pref) : QueueOrder.ahead x (pref ++ tail) = QueueOrder.ahead x pref := by
  induction pref with
  | nil => cases hx
  | cons a pref ih =>
    by_cases heq : a = x
    · subst heq; simp [QueueOrder.ahead]
    · have hMem : x ∈ pref := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      simpa [QueueOrder.ahead, List.takeWhile_cons, heq] using congrArg (a :: ·) (ih hMem)

private theorem ahead_split {α : Type _} [DecidableEq α] {xs : List α} {x : α} (hx : x ∈ xs) :
    ∃ tail, xs = QueueOrder.ahead x xs ++ x :: tail := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    by_cases heq : a = x
    · subst heq; exact ⟨xs, by simp [QueueOrder.ahead]⟩
    · have hMem : x ∈ xs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      obtain ⟨tl, htl⟩ := ih hMem
      exact ⟨tl, by simp only [QueueOrder.ahead, List.takeWhile_cons, bne_iff_ne, ne_eq,
        heq, not_false_eq_true, ↓reduceIte]; exact congrArg (a :: ·) htl⟩

private theorem ahead_not_mem {α : Type _} [DecidableEq α] {xs : List α} {x : α} :
    x ∉ QueueOrder.ahead x xs := by
  induction xs with
  | nil => simp [QueueOrder.ahead]
  | cons a xs ih =>
    by_cases hax : a = x
    · subst hax; simp [QueueOrder.ahead]
    · simp only [QueueOrder.ahead, List.takeWhile_cons, bne_iff_ne, ne_eq, hax,
        not_false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hax, ih⟩

private theorem ahead_of_mem_ahead {α : Type _} [DecidableEq α] {xs : List α} {x y : α}
    (hxy : y ∈ QueueOrder.ahead x xs) :
    ∃ tail, QueueOrder.ahead x xs = QueueOrder.ahead y xs ++ y :: tail := by
  have hSub : QueueOrder.ahead y (QueueOrder.ahead x xs) = QueueOrder.ahead y xs := by
    induction xs with
    | nil => cases hxy
    | cons a xs ih =>
      by_cases hax : a = x
      · subst hax; simp [QueueOrder.ahead] at hxy
      · simp only [QueueOrder.ahead, List.takeWhile_cons, bne_iff_ne, ne_eq, hax,
          not_false_eq_true, ↓reduceIte] at hxy ⊢
        by_cases hay : a = y
        · subst hay; simp
        · have hy' : y ∈ QueueOrder.ahead x xs :=
            (List.mem_cons.mp hxy).resolve_left (Ne.symm hay)
          have hRec := congrArg (a :: ·) (ih hy')
          simpa [QueueOrder.ahead, List.takeWhile_cons, hay] using hRec
  obtain ⟨tl, htl⟩ := ahead_split hxy
  rw [hSub] at htl
  exact ⟨tl, htl⟩

private theorem nodup_prefix_eq {α : Type _} {p1 p2 t1 t2 : List α} {x : α}
    (hnd : (p1 ++ x :: t1).Nodup) (hEq : p1 ++ x :: t1 = p2 ++ x :: t2) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons b p2' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, hTail⟩ := hEq
      have hNotIn := (List.nodup_cons.mp hnd).1
      exact (hNotIn (hTail ▸ List.mem_append_right _ List.mem_cons_self)).elim
  | cons a p1' ih =>
    cases p2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
      obtain ⟨rfl, hTail⟩ := hEq
      have hNotIn := (List.nodup_cons.mp hnd).1
      exact (hNotIn (List.mem_append_right _ List.mem_cons_self)).elim
    | cons b p2' =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      obtain ⟨rfl, hTail⟩ := hEq
      exact congrArg (a :: ·) (ih (List.nodup_cons.mp hnd).2 hTail)

private theorem goodPrefix_active_preserves_level (active : S.sys.ReqId → Prop)
    {m : S.sys.Modality} (P : S.sys.GoodPrefix m) (hNodup : P.items.Nodup)
    {it : S.sys.Item} (hIn : it ∈ P.items)
    (hAct : ∀ x ∈ QueueOrder.ahead it P.items ++ [it], active x.1) :
    (P.activePrefix active).levelOf it = P.levelOf it := by
  classical
  induction P with
  | empty => cases hIn
  | cons parent item hCompat r ih =>
    unfold RequestSystem.GoodPrefix.activePrefix
    by_cases hAll : ∀ x ∈ (RequestSystem.GoodPrefix.cons parent item hCompat r).items, active x.1
    · rw [ite_eq_left hAll]; rfl
    · rw [ite_eq_right hAll]
      have hSplit := RequestSystem.GoodPrefix.items_nodup_cons hNodup
      simp only [RequestSystem.GoodPrefix.items, List.mem_append, List.mem_singleton] at hIn
      rcases hIn with hOld | hEqIt
      · have hne : item ≠ it := fun eq => hSplit.2 (eq ▸ hOld)
        have hAhEq : QueueOrder.ahead it (parent.items ++ [item]) = QueueOrder.ahead it parent.items :=
          ahead_prefix_eq hOld
        have hActPar : ∀ x ∈ QueueOrder.ahead it parent.items ++ [it], active x.1 := by
          intro x hx; exact hAct x (hAhEq.symm ▸ hx)
        simpa [RequestSystem.GoodPrefix.levelOf, hne] using ih hSplit.1 hOld hActPar
      · subst hEqIt
        exfalso
        apply hAll
        intro x hx
        apply hAct
        have hAh : QueueOrder.ahead it (parent.items ++ [it]) = parent.items := by
          obtain ⟨tl, htl⟩ := ahead_split (xs := parent.items ++ [it]) (x := it) (by simp)
          exact nodup_prefix_eq (htl ▸ (by simpa [RequestSystem.GoodPrefix.items] using hNodup)) htl.symm
        simpa [RequestSystem.GoodPrefix.items, hAh] using hx

private theorem cfg_active_preserves_level (active : S.sys.ReqId → Prop)
    (C : S.sys.ConfiguredPrefix) (hNodup : C.items.Nodup)
    {it : S.sys.Item} (hIn : it ∈ C.items)
    (hAct : ∀ x ∈ QueueOrder.ahead it C.items ++ [it], active x.1) :
    (C.activePrefix active).levelOf it = C.levelOf it := by
  classical
  cases C with
  | good P => exact S.goodPrefix_active_preserves_level active P hNodup hIn hAct
  | trans parent item hCompat r =>
    simp only [RequestSystem.ConfiguredPrefix.activePrefix]
    by_cases hAll : ∀ x ∈ (RequestSystem.ConfiguredPrefix.trans parent item hCompat r).items, active x.1
    · rw [ite_eq_left hAll]
    · rw [ite_eq_right hAll]
      have hSplit : parent.items.Nodup ∧ item ∉ parent.items := by
        simp only [RequestSystem.ConfiguredPrefix.items] at hNodup
        exact ⟨(List.nodup_append.mp hNodup).1, fun hmem =>
          (List.nodup_append.mp hNodup).2.2 item hmem item List.mem_cons_self rfl⟩
      simp only [RequestSystem.ConfiguredPrefix.items, List.mem_append, List.mem_singleton] at hIn
      rcases hIn with hOld | hEqIt
      · have hne : item ≠ it := fun eq => hSplit.2 (eq ▸ hOld)
        have hAhEq : QueueOrder.ahead it (parent.items ++ [item]) = QueueOrder.ahead it parent.items :=
          ahead_prefix_eq hOld
        have hActPar : ∀ x ∈ QueueOrder.ahead it parent.items ++ [it], active x.1 := by
          intro x hx; exact hAct x (hAhEq.symm ▸ hx)
        simpa [RequestSystem.ConfiguredPrefix.levelOf, hne] using
          S.goodPrefix_active_preserves_level active parent hSplit.1 hOld hActPar
      · subst hEqIt
        exfalso
        apply hAll
        intro x hx
        apply hAct
        have hAh : QueueOrder.ahead it (parent.items ++ [it]) = parent.items := by
          obtain ⟨tl, htl⟩ := ahead_split (xs := parent.items ++ [it]) (x := it) (by simp)
          exact nodup_prefix_eq (htl ▸ (by simpa [RequestSystem.ConfiguredPrefix.items] using hNodup)) htl.symm
        simpa [RequestSystem.ConfiguredPrefix.items, hAh] using hx

private theorem cfg_mem_items_of_levelOf_some {C : S.sys.ConfiguredPrefix} {it : S.sys.Item}
    {lvl : Level} (h : C.levelOf it = some lvl) : it ∈ C.items := by
  cases C with
  | good P => exact RequestSystem.GoodPrefix.mem_items_of_levelOf_some h
  | trans parent item _ _ =>
    simp only [RequestSystem.ConfiguredPrefix.levelOf] at h
    by_cases hEq : item = it
    · subst hEq; simp [RequestSystem.ConfiguredPrefix.items]
    · simp only [hEq, ↓reduceIte] at h
      exact List.mem_append_left _ (RequestSystem.GoodPrefix.mem_items_of_levelOf_some h)

private theorem cfg_levelOf_some_of_mem {C : S.sys.ConfiguredPrefix} {it : S.sys.Item}
    (h : it ∈ C.items) : ∃ lvl, C.levelOf it = some lvl := by
  have helper : ∀ {m} (P : S.sys.GoodPrefix m), it ∈ P.items → ∃ r, P.levelOf it = some (.good r) := by
    intro m P
    induction P with
    | empty => intro h; cases h
    | cons par item _ r ih =>
      intro hMem
      simp only [RequestSystem.GoodPrefix.items, List.mem_append, List.mem_singleton] at hMem
      by_cases hEq : item = it
      · exact ⟨r, by simp [RequestSystem.GoodPrefix.levelOf, hEq]⟩
      · have hOld := hMem.resolve_right (Ne.symm hEq)
        obtain ⟨r', hr'⟩ := ih hOld
        exact ⟨r', by simp [RequestSystem.GoodPrefix.levelOf, hEq, hr']⟩
  cases C with
  | good P =>
    obtain ⟨r, hr⟩ := helper P h
    exact ⟨.good r, hr⟩
  | trans par item _ r =>
    simp only [RequestSystem.ConfiguredPrefix.items, List.mem_append, List.mem_singleton] at h
    by_cases hEq : item = it
    · exact ⟨.transition r, by simp [RequestSystem.ConfiguredPrefix.levelOf, hEq]⟩
    · obtain ⟨r', hr'⟩ := helper par (h.resolve_right (Ne.symm hEq))
      exact ⟨.good r', by simp [RequestSystem.ConfiguredPrefix.levelOf, hEq, hr']⟩

private theorem retainGoodPrefix_mem_of_ahead (ret : S.sys.Item → Bool)
    {m : S.sys.Modality} (Q : S.sys.GoodPrefix m) (hnd : Q.items.Nodup)
    {item : S.sys.Item} (hMem : item ∈ Q.items)
    (hRetAll : ∀ x ∈ QueueOrder.ahead item Q.items ++ [item], ret x = true) :
    item ∈ (S.retainGoodPrefix ret Q).2.items := by
  induction Q with
  | empty => cases hMem
  | cons p it' hc' r' ih =>
    simp only [retainGoodPrefix]
    by_cases hAll : (RequestSystem.GoodPrefix.cons p it' hc' r').items.all ret = true
    · rw [ite_eq_left hAll]; exact hMem
    · rw [ite_eq_right hAll]
      have hSp := RequestSystem.GoodPrefix.items_nodup_cons hnd
      simp only [RequestSystem.GoodPrefix.items, List.mem_append, List.mem_singleton] at hMem
      rcases hMem with hOldM | rfl
      · apply ih hSp.1 hOldM
        intro x hx
        have hEqA : QueueOrder.ahead item (p.items ++ [it']) = QueueOrder.ahead item p.items :=
          ahead_prefix_eq hOldM
        exact hRetAll x (hEqA.symm ▸ hx)
      · exfalso
        have hAhPar : QueueOrder.ahead item (p.items ++ [item]) = p.items := by
          obtain ⟨tl, htl⟩ := ahead_split (xs := p.items ++ [item]) (x := item) (by simp)
          exact nodup_prefix_eq (htl ▸ (by simpa [RequestSystem.GoodPrefix.items] using hnd)) htl.symm
        exact hAll (List.all_eq_true.mpr (fun x hx =>
          hRetAll x (by simpa [RequestSystem.GoodPrefix.items, hAhPar] using hx)))

private theorem goodPrefix_levelOf_is_good {m : S.sys.Modality} (Q : S.sys.GoodPrefix m)
    {item : S.sys.Item} {lvl : Level} (h : Q.levelOf item = some lvl) :
    ∃ r, lvl = .good r := by
  induction Q with
  | empty => cases h
  | cons p it' _ r ih =>
    simp only [RequestSystem.GoodPrefix.levelOf] at h
    by_cases hEq : it' = item
    · rw [ite_eq_left hEq] at h
      exact ⟨r, Option.some.inj h.symm⟩
    · rw [ite_eq_right hEq] at h
      exact ih h

private theorem takeWhile_append_all {α : Type _} (p : α → Bool) (xs ys : List α)
    (hAll : ∀ x ∈ xs, p x = true) :
    (xs ++ ys).takeWhile p = xs ++ ys.takeWhile p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, List.takeWhile_cons, hAll a List.mem_cons_self, ↓reduceIte,
      ih (fun z hz => hAll z (List.mem_cons_of_mem _ hz))]

/-- One-step level progress for an item whose predecessors are settled in good layers
    and all items up to it (inclusive) are retained at this step. -/
private theorem stepNode_level_progress (u : TreeNode S) (joint : Profile n S.numPos S.numNeg)
    (item : S.sys.Item) (hInQ : item ∈ u.queue)
    (oldLvl newLvl : Level)
    (hOld : u.cfg.levelOf item = some oldLvl)
    (hNew : (S.stepNode u joint).cfg.levelOf item = some newLvl)
    (hRetAhead : ∀ x ∈ QueueOrder.ahead item u.queue,
      S.retainFlag u joint (S.stepNode u joint).cube x = true)
    (hRetSelf : S.retainFlag u joint (S.stepNode u joint).cube item = true)
    (hSettledAhead : ∀ x ∈ QueueOrder.ahead item u.queue,
      ∃ r, u.cfg.levelOf x = some (.good r) ∧ (S.stepNode u joint).cfg.levelOf x = some (.good r)) :
    newLvl.index ≤ oldLvl.index ∧ (∀ r, oldLvl = .transition r → newLvl.index < oldLvl.index) := by
  classical
  let sr := S.stepResult u joint
  have hNextEq : sr.next = S.stepNode u joint := rfl
  let Cact := u.cfg.activePrefix (S.activeReq joint)
  have hInCfg : item ∈ u.cfg.items := S.cfg_mem_items_of_levelOf_some hOld
  have hAhCfg : QueueOrder.ahead item u.cfg.items = QueueOrder.ahead item u.queue := by
    obtain ⟨tl, htl⟩ := u.cfg_prefix
    exact (htl ▸ ahead_prefix_eq hInCfg).symm
  have hActUpTo : ∀ x ∈ QueueOrder.ahead item u.cfg.items ++ [item], S.activeReq joint x.1 := by
    intro x hx
    rw [hAhCfg, List.mem_append, List.mem_singleton] at hx
    rcases hx with hBef | rfl
    · exact (of_decide_eq_true (hRetAhead x hBef)).1
    · exact (of_decide_eq_true hRetSelf).1
  have hCactOld : Cact.levelOf item = some oldLvl :=
    (S.cfg_active_preserves_level (S.activeReq joint) u.cfg u.cfg_nodup hInCfg hActUpTo).trans hOld
  have hInCact : item ∈ Cact.items := S.cfg_mem_items_of_levelOf_some hCactOld
  have hCactPrefQ : ∃ tl, u.queue = Cact.items ++ tl := by
    obtain ⟨t1, h1⟩ := u.cfg_prefix
    obtain ⟨t2, h2⟩ := S.cfg_active_is_prefix (S.activeReq joint) u.cfg
    exact ⟨t2 ++ t1, by rw [h1, h2, List.append_assoc]⟩
  have hAhCact : QueueOrder.ahead item Cact.items = QueueOrder.ahead item u.queue := by
    obtain ⟨tl, htl⟩ := hCactPrefQ
    exact (htl ▸ ahead_prefix_eq hInCact).symm
  have hCactAhead : ∀ x ∈ QueueOrder.ahead item u.queue, Cact.levelOf x = u.cfg.levelOf x := by
    intro x hx
    obtain ⟨r, hr, _⟩ := hSettledAhead x hx
    have hxInCfg : x ∈ u.cfg.items := S.cfg_mem_items_of_levelOf_some hr
    apply S.cfg_active_preserves_level (S.activeReq joint) u.cfg u.cfg_nodup hxInCfg
    intro y hy
    obtain ⟨tl, htl⟩ := u.cfg_prefix
    have hyQ : y ∈ QueueOrder.ahead x u.queue ++ [x] := by
      have := (htl ▸ ahead_prefix_eq hxInCfg).symm
      rwa [this] at hy
    rw [List.mem_append, List.mem_singleton] at hyQ
    rcases hyQ with hyAh | hEqY
    · obtain ⟨tlx, htlx⟩ := ahead_of_mem_ahead hx
      exact (of_decide_eq_true (hRetAhead y (htlx ▸ List.mem_append_left _ hyAh))).1
    · subst hEqY; exact (of_decide_eq_true (hRetAhead y hx)).1
  cases hOut : sr.decomp_outcome with
  | kept P heq hcons =>
    have hOldP : P.levelOf item = some oldLvl := by
      simpa [Cact, heq, RequestSystem.ConfiguredPrefix.levelOf] using hCactOld
    have hOldIsGood : ∃ r, oldLvl = .good r := S.goodPrefix_levelOf_is_good P hOldP
    have hPnd : P.items.Nodup := by
      have := u.cfg.activePrefix_nodup (S.activeReq joint) u.cfg_nodup
      simpa [Cact, heq, RequestSystem.ConfiguredPrefix.items] using this
    have hInP : item ∈ P.items := by simpa [Cact, heq, RequestSystem.ConfiguredPrefix.items] using hInCact
    have hAhP : QueueOrder.ahead item P.items = QueueOrder.ahead item u.queue := by
      simpa [Cact, heq, RequestSystem.ConfiguredPrefix.items] using hAhCact
    have hInRet : item ∈ (S.retainGoodPrefix (S.retainFlag u joint sr.next.cube) P).2.items :=
      S.retainGoodPrefix_mem_of_ahead _ P hPnd hInP (fun x hx => by
        rw [hAhP, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hRetAhead x) (fun eq => eq ▸ hRetSelf))
    have hKept := sr.level_of_kept P heq hcons hOut item hInRet
    have hSame : newLvl = oldLvl := Option.some.inj (hNew.symm.trans (hKept.trans hOldP))
    subst hSame
    obtain ⟨rg, hrg⟩ := hOldIsGood
    exact ⟨Nat.le_refl _, fun r hr => by rw [hrg] at hr; cases hr⟩
  | dropped par it' hc oldL nextC oh ps pe ni np nl nip hcns =>
    obtain ⟨tl1, htl1⟩ := pe
    obtain ⟨tl2, htl2⟩ := hCactPrefQ
    have hQSplit : u.queue = par.items ++ it' :: (tl1 ++ tl2) := by
      rw [htl2, htl1, List.append_assoc]; rfl
    have hAhIt' : QueueOrder.ahead it' u.queue = par.items := by
      obtain ⟨tl, htl⟩ := ahead_split (xs := u.queue) (hQSplit ▸ List.mem_append_right _ List.mem_cons_self)
      exact (nodup_prefix_eq (hQSplit ▸ u.queue_nodup) (hQSplit.symm.trans htl)).symm
    by_cases hEq : it' = item
    · subst hEq
      have hParEq : par.items = QueueOrder.ahead it' u.queue := hAhIt'.symm
      have hOldEq : oldL = oldLvl := Option.some.inj (oh.symm.trans hCactOld)
      have hDrop := (sr.level_of_dropped par it' hc oldL nextC oh ps ⟨tl1, htl1⟩ ni np nl nip hcns hOut).2
        (fun x hx => hRetAhead x (hParEq ▸ hx)) hRetSelf it' (ni ▸ List.mem_append_right _ List.mem_cons_self)
      obtain ⟨nl', hnl', hlt⟩ := nl
      have hNewEq : newLvl = nl' := Option.some.inj (hNew.symm.trans (hDrop.trans hnl'))
      rw [hNewEq, ← hOldEq]
      exact ⟨Nat.le_of_lt hlt, fun _ _ => hlt⟩
    · by_cases hInPar : item ∈ par.items
      · have hParOld : par.levelOf item = some oldLvl := (ps item hInPar).symm.trans hCactOld
        have hOldIsGood : ∃ r, oldLvl = .good r := S.goodPrefix_levelOf_is_good par hParOld
        have hParNd : par.items.Nodup := (List.nodup_append.mp (hQSplit ▸ u.queue_nodup)).1
        have hAhPar : QueueOrder.ahead item par.items = QueueOrder.ahead item u.queue :=
          (hQSplit ▸ ahead_prefix_eq hInPar).symm
        have hInRet : item ∈ (S.retainGoodPrefix (S.retainFlag u joint sr.next.cube) par).2.items :=
          S.retainGoodPrefix_mem_of_ahead _ par hParNd hInPar (fun x hx => by
            rw [hAhPar, List.mem_append, List.mem_singleton] at hx
            exact hx.elim (hRetAhead x) (fun eq => eq ▸ hRetSelf))
        have hKeptPar := (sr.level_of_dropped par it' hc oldL nextC oh ps ⟨tl1, htl1⟩ ni np nl nip hcns hOut).1 item hInRet
        have hSame : newLvl = oldLvl := Option.some.inj (hNew.symm.trans (hKeptPar.trans hParOld))
        subst hSame
        obtain ⟨rg, hrg⟩ := hOldIsGood
        exact ⟨Nat.le_refl _, fun r hr => by rw [hrg] at hr; cases hr⟩
      · have hIt'Ah : it' ∈ QueueOrder.ahead item u.queue := by
          have hPref : u.queue = (par.items ++ [it']) ++ (tl1 ++ tl2) := by
            rw [hQSplit, List.append_assoc]; rfl
          have hNotInFirst : item ∉ par.items ++ [it'] := by simp [hInPar, Ne.symm hEq]
          have hAllNe : ∀ x ∈ par.items ++ [it'], (x != item) = true :=
            fun x hx => bne_iff_ne.mpr (fun eq => hNotInFirst (eq ▸ hx))
          have hTake : QueueOrder.ahead item u.queue =
              (par.items ++ [it']) ++ QueueOrder.ahead item (tl1 ++ tl2) := by
            rw [hPref]; exact takeWhile_append_all _ _ _ hAllNe
          rw [hTake]
          exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        have hParSubAh : ∀ x ∈ par.items, x ∈ QueueOrder.ahead item u.queue := by
          intro x hx
          obtain ⟨tlx, htlx⟩ := ahead_of_mem_ahead hIt'Ah
          exact htlx ▸ List.mem_append_left _ (hAhIt'.symm ▸ hx)
        have hDrop := (sr.level_of_dropped par it' hc oldL nextC oh ps ⟨tl1, htl1⟩ ni np nl nip hcns hOut).2
          (fun x hx => hRetAhead x (hParSubAh x hx)) (hRetAhead it' hIt'Ah)
          it' (ni ▸ List.mem_append_right _ List.mem_cons_self)
        obtain ⟨r0, hOld0, hNew0⟩ := hSettledAhead it' hIt'Ah
        have hCact0 : Cact.levelOf it' = some (.good r0) := (hCactAhead it' hIt'Ah).trans hOld0
        have hOldEq : oldL = .good r0 := Option.some.inj (oh.symm.trans hCact0)
        obtain ⟨nl', hnl', hlt⟩ := nl
        have hNewEq : Level.good r0 = nl' := Option.some.inj (hNew0.symm.trans (hDrop.trans hnl'))
        rw [← hNewEq, hOldEq] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
  | reset par it' ps pe hit hcns =>
    have hNotRet : S.retainFlag u joint (S.stepNode u joint).cube it' = false := by
      rw [← hNextEq]
      simp [retainFlag, hit]
    have hNe : it' ≠ item := by
      intro eq; subst eq; rw [hRetSelf] at hNotRet; cases hNotRet
    have hNotAh : it' ∉ QueueOrder.ahead item u.queue := by
      intro hAh; rw [hRetAhead it' hAh] at hNotRet; cases hNotRet
    obtain ⟨tl1, htl1⟩ := pe
    obtain ⟨tl2, htl2⟩ := hCactPrefQ
    have hQSplit : u.queue = par.items ++ it' :: (tl1 ++ tl2) := by
      rw [htl2, htl1, List.append_assoc]; rfl
    have hInPar : item ∈ par.items := by
      apply Classical.byContradiction
      intro hNotPar
      apply hNotAh
      have hPref : u.queue = (par.items ++ [it']) ++ (tl1 ++ tl2) := by
        rw [hQSplit, List.append_assoc]; rfl
      have hNotInFirst : item ∉ par.items ++ [it'] := by simp [hNotPar, Ne.symm hNe]
      have hAllNe : ∀ x ∈ par.items ++ [it'], (x != item) = true :=
        fun x hx => bne_iff_ne.mpr (fun eq => hNotInFirst (eq ▸ hx))
      have hTake : QueueOrder.ahead item u.queue =
          (par.items ++ [it']) ++ QueueOrder.ahead item (tl1 ++ tl2) := by
        rw [hPref]; exact takeWhile_append_all _ _ _ hAllNe
      rw [hTake]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hParOld : par.levelOf item = some oldLvl := (ps item hInPar).symm.trans hCactOld
    have hOldIsGood : ∃ r, oldLvl = .good r := S.goodPrefix_levelOf_is_good par hParOld
    have hParNd : par.items.Nodup := (List.nodup_append.mp (hQSplit ▸ u.queue_nodup)).1
    have hAhPar : QueueOrder.ahead item par.items = QueueOrder.ahead item u.queue :=
      (hQSplit ▸ ahead_prefix_eq hInPar).symm
    have hInRet : item ∈ (S.retainGoodPrefix (S.retainFlag u joint sr.next.cube) par).2.items :=
      S.retainGoodPrefix_mem_of_ahead _ par hParNd hInPar (fun x hx => by
        rw [hAhPar, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hRetAhead x) (fun eq => eq ▸ hRetSelf))
    have hRes := sr.level_of_reset par it' ps ⟨tl1, htl1⟩ hit hcns hOut item hInRet
    have hSame : newLvl = oldLvl := Option.some.inj (hNew.symm.trans (hRes.trans hParOld))
    subst hSame
    obtain ⟨rg, hrg⟩ := hOldIsGood
    exact ⟨Nat.le_refl _, fun r hr => by rw [hrg] at hr; cases hr⟩

/-- Helper: if all items strictly ahead of `item` in `u.queue` are in good layers of `u.cfg`,
    and `¬ Member u.cube (q ∨ d)` for `item`, then `item` MUST be configured in `u.cfg`. -/
private theorem configured_if_ahead_good (u : TreeNode S) (item : S.sys.Item)
    (hInQ : item ∈ u.queue)
    (hAheadGood : ∀ x ∈ QueueOrder.ahead item u.queue, ∃ r, u.cfg.levelOf x = some (.good r))
    (hNoQD : ¬ Member u.cube (disj (S.sys.itemQ item).val (S.sys.spec item.1).d.val)) :
    ∃ lvl, u.cfg.levelOf item = some lvl := by
  by_cases hInCfg : item ∈ u.cfg.items
  · exact S.cfg_levelOf_some_of_mem hInCfg
  · exfalso
    obtain ⟨tl, htl⟩ := u.cfg_prefix
    -- Since `item ∈ u.queue = u.cfg.items ++ tl` and `item ∉ u.cfg.items`, `tl` is nonempty!
    -- Even more: every `x ∈ u.cfg.items` is in `QueueOrder.ahead item u.queue`!
    have hCfgInAh : ∀ x ∈ u.cfg.items, x ∈ QueueOrder.ahead item u.queue := by
      have hAllNe : ∀ x ∈ u.cfg.items, (x != item) = true :=
        fun x hx => bne_iff_ne.mpr (fun eq => hInCfg (eq ▸ hx))
      have hTake : QueueOrder.ahead item u.queue = u.cfg.items ++ QueueOrder.ahead item tl := by
        rw [htl]; exact takeWhile_append_all _ _ _ hAllNe
      intro x hx
      exact hTake ▸ List.mem_append_left _ hx
    cases hCfg : u.cfg with
    | trans par it' hc' r' =>
      have hIt'In : it' ∈ u.cfg.items := by simp [hCfg, RequestSystem.ConfiguredPrefix.items]
      obtain ⟨rg, hrg⟩ := hAheadGood it' (hCfgInAh it' hIt'In)
      simp [hCfg, RequestSystem.ConfiguredPrefix.levelOf] at hrg
    | good P =>
      cases hTl : tl with
      | nil =>
        rw [hTl, List.append_nil] at htl
        exact hInCfg (htl ▸ hInQ)
      | cons next rest =>
        -- Check whether `next = item` or `next ∈ ahead item u.queue`!
        by_cases hEq : next = item
        · subst hEq
          have hSplit : u.queue = P.items ++ next :: rest := by
            simpa [hCfg, RequestSystem.ConfiguredPrefix.items, hTl] using htl
          exact hNoQD (u.cfg_max P next rest hCfg hSplit)
        · -- `next ∈ ahead item u.queue`, so `next` is in `u.cfg.items` (contradicting Nodup!)
          have hAllNe : ∀ x ∈ u.cfg.items ++ [next], (x != item) = true := by
            intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            exact bne_iff_ne.mpr (hx.elim (fun h eq => hInCfg (eq ▸ h)) (fun eq1 eq2 => hEq (eq1.symm.trans eq2)))
          have hTake : QueueOrder.ahead item u.queue = (u.cfg.items ++ [next]) ++ QueueOrder.ahead item rest := by
            rw [htl, hTl]
            have hAssoc : u.cfg.items ++ next :: rest = (u.cfg.items ++ [next]) ++ rest := by
              rw [List.append_assoc]; rfl
            rw [hAssoc]
            exact takeWhile_append_all _ _ _ hAllNe
          have hNextAh : next ∈ QueueOrder.ahead item u.queue :=
            hTake ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
          obtain ⟨rg, hrg⟩ := hAheadGood next hNextAh
          have hNextInCfg : next ∈ u.cfg.items := S.cfg_mem_items_of_levelOf_some hrg
          have hnd := u.queue_nodup
          rw [htl, hTl] at hnd
          exact (List.nodup_append.mp hnd).2.2 next hNextInCfg next List.mem_cons_self rfl

/-- Helper: if `u.cfg.levelOf item = some (.good r)`, then `¬ Member u.cube (itemP item)`. -/
private theorem good_level_avoids_p (u : TreeNode S) (item : S.sys.Item) (r : Nat)
    (hGood : u.cfg.levelOf item = some (.good r)) :
    ¬ Member u.cube (S.sys.itemP item).val := by
  intro hp
  have hImp : Proves (imp u.cfg.current.val (neg (S.sys.itemP item).val)) := by
    cases hCfg : u.cfg with
    | good P =>
      have hMem : item ∈ P.items := RequestSystem.GoodPrefix.mem_items_of_levelOf_some
        (by simpa [hCfg, RequestSystem.ConfiguredPrefix.levelOf] using hGood)
      exact P.J_implies_neg_p item hMem
    | trans par it' hc' r' =>
      have hne : it' ≠ item := by
        intro eq; subst eq
        simp [hCfg, RequestSystem.ConfiguredPrefix.levelOf] at hGood
      have hParLvl : par.levelOf item = some (.good r) := by
        simpa [hCfg, RequestSystem.ConfiguredPrefix.levelOf, hne] using hGood
      exact imp_trans (RequestSystem.ConfiguredPrefix.trans_implies_parent par it' hc' r')
        (par.J_implies_neg_p item (RequestSystem.GoodPrefix.mem_items_of_levelOf_some hParLvl))
  obtain ⟨v, ⟨hCube, hCur⟩, hRules⟩ := assignment u.cfg_cons [imp u.cfg.current.val (neg (S.sys.itemP item).val)]
    (by simpa using hImp)
  exact (eval_imp ..).mp (hRules _ List.mem_cons_self) hCur (hp v hCube)

/-- Lemma 10.1 (Persistent request fairness): along any sequence of tree transitions
    where a tracked request `reqSeq t` is active at every step `t ≥ start` and follows `nextReq`,
    after its rank stabilizes at `r*`, every Streett pair `(p, q)` of `r*` is satisfied. -/
theorem fairness_of_triggered_path
    (nodes : Nat → TreeNode S) (joints : Nat → Profile n S.numPos S.numNeg)
    (hStep : ∀ t, nodes (t + 1) = S.stepNode (nodes t) (joints t))
    (start : Nat) (reqSeq : Nat → S.sys.ReqId)
    (hInitW : Member (nodes start).cube (S.sys.spec (reqSeq start)).W.val)
    (hTrack : ∀ t, start ≤ t → reqSeq (t + 1) = S.nextReq (nodes t).cube (reqSeq t))
    (hActive : ∀ t, start ≤ t → S.activeReq (joints t) (reqSeq t)) :
    ∃ stable, start ≤ stable ∧
      (∀ t, stable ≤ t → reqSeq t = reqSeq stable ∧
        ¬ Member (nodes t).cube (S.sys.spec (reqSeq stable)).d.val) ∧
      ∀ idx : Fin (S.sys.spec (reqSeq stable)).streett.length,
        let it : S.sys.Item := ⟨reqSeq stable, idx⟩
        InfinitelyOften (fun t => Member (nodes t).cube (S.sys.itemP it).val) →
        InfinitelyOften (fun t => Member (nodes t).cube (S.sys.itemQ it).val) := by
  classical
  -- Step 1: Member W holds for all t ≥ start (and items enter queue at t+1)
  have hAllW : ∀ t, start ≤ t → Member (nodes t).cube (S.sys.spec (reqSeq t)).W.val := by
    intro t ht
    induction t with
    | zero =>
      have h0 : start = 0 := by omega
      exact h0 ▸ hInitW
    | succ t ih =>
      by_cases hEq : start = t + 1
      · exact hEq ▸ hInitW
      · have hle : start ≤ t := by omega
        have hWt := ih hle
        rw [hStep t, hTrack t hle]
        let sr := S.stepResult (nodes t) (joints t)
        have hInInc : ∀ idx : Fin (S.sys.spec (S.nextReq (nodes t).cube (reqSeq t))).streett.length,
            (⟨S.nextReq (nodes t).cube (reqSeq t), idx⟩ : S.sys.Item) ∈ S.incomingItems (nodes t) (joints t) := by
          intro idx
          exact List.mem_filter.mpr ⟨S.mem_allItems _, decide_eq_true ⟨reqSeq t, hWt, hActive t hle, rfl⟩⟩
        have hNonempty := (S.sys.spec (S.nextReq (nodes t).cube (reqSeq t))).streett_nonempty
        have hPosLen : 0 < (S.sys.spec (S.nextReq (nodes t).cube (reqSeq t))).streett.length :=
          List.length_pos_iff.mpr hNonempty
        let it0 : S.sys.Item := ⟨S.nextReq (nodes t).cube (reqSeq t), ⟨0, hPosLen⟩⟩
        have hInQ : it0 ∈ sr.next.queue := by
          rw [sr.queue_eq, QueueOrder.update]
          exact MonitorOrder.mem_scan _ _ (Or.inr (hInInc ⟨0, hPosLen⟩))
        exact sr.next.queue_W it0 hInQ
  -- Step 2: Rank stabilizes at some T0 ≥ start
  have hRankDesc : ∀ t, start ≤ t → S.rank (reqSeq (t + 1)) ≤ S.rank (reqSeq t) := by
    intro t ht
    rw [hTrack t ht]
    exact S.nextReq_rank_le (nodes t).cube (nodes t).cube_mem (nodes t).cube_cons (reqSeq t)
  obtain ⟨T0, hT0ge, hRankConst⟩ := descending_stabilizes (fun t => S.rank (reqSeq t)) start hRankDesc
  have hNoDrop : ∀ t, T0 ≤ t → ¬ Member (nodes t).cube (S.sys.spec (reqSeq t)).d.val := by
    intro t ht hd
    have hlt := S.nextReq_rank_lt (nodes t).cube (nodes t).cube_mem (nodes t).cube_cons (reqSeq t) hd
    rw [← hTrack t (by omega), hRankConst (t + 1) (by omega), hRankConst t ht] at hlt
    exact Nat.lt_irrefl _ hlt
  have hReqConst : ∀ t, T0 ≤ t → reqSeq t = reqSeq T0 := by
    intro t ht
    induction t with
    | zero =>
      have h0 : T0 = 0 := by omega
      rw [h0]
    | succ t ih =>
      by_cases hEq : T0 = t + 1
      · rw [hEq]
      · have hle : T0 ≤ t := by omega
        rw [hTrack t (by omega), S.nextReq_same (nodes t).cube (nodes t).cube_mem (nodes t).cube_cons (reqSeq t) (hNoDrop t hle)]
        exact ih hle
  refine ⟨T0, hT0ge, fun t ht => ⟨hReqConst t ht, hReqConst t ht ▸ hNoDrop t ht⟩, ?_⟩
  -- Step 3: For each Streett item of `reqSeq T0`, apply `QueueProgress.streett`
  intro idx
  let itStar : S.sys.Item := ⟨reqSeq T0, idx⟩
  apply QueueProgress.streett
  intro T1 hNoQ
  let T1' := max T0 T1
  -- From T1' + 1 onwards, `itStar ∈ (nodes t).queue` and `retain t itStar = true`
  have hInQStar : ∀ t, T1' + 1 ≤ t → itStar ∈ (nodes t).queue := by
    intro t ht
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht', hStep (t - 1)]
    let sr := S.stepResult (nodes (t - 1)) (joints (t - 1))
    change itStar ∈ sr.next.queue
    rw [sr.queue_eq, QueueOrder.update]
    apply MonitorOrder.mem_scan _ _
    right
    apply List.mem_filter.mpr
    refine ⟨S.mem_allItems itStar, decide_eq_true ⟨reqSeq (t - 1), hAllW (t - 1) (by omega),
      hActive (t - 1) (by omega), ?_⟩⟩
    rw [← hTrack (t - 1) (by omega)]
    exact hReqConst ((t - 1) + 1) (by omega)
  let retFn (t : Nat) (it : S.sys.Item) : Bool :=
    S.retainFlag (nodes t) (joints t) (nodes (t + 1)).cube it
  have hRetStar : ∀ t, T1' + 1 ≤ t → retFn t itStar = true := by
    intro t ht
    have hAct : S.activeReq (joints t) itStar.1 := by
      simpa [itStar, hReqConst t (by omega)] using hActive t (by omega)
    have hNd : ¬ Member (nodes t).cube (S.sys.spec itStar.1).d.val := by
      simpa [itStar, hReqConst t (by omega)] using hNoDrop t (by omega)
    have hNoQDNext : ¬ Member (nodes (t + 1)).cube (disj (S.sys.itemQ itStar).val (S.sys.spec itStar.1).d.val) := by
      intro hQD
      obtain ⟨v, hCubeV, _⟩ := assignment (nodes (t + 1)).cfg_cons [] (by simp)
      have htv : eval v (nodes (t + 1)).cube := hCubeV.1
      rcases (eval_disj ..).mp (hQD v htv) with hqv | hdv
      · exact hNoQ (t + 1) (by omega) ((decides (nodes (t + 1)).cube_mem (S.base_has_Q itStar) v htv).mpr hqv)
      · exact (hReqConst (t + 1) (by omega) ▸ hNoDrop (t + 1) (by omega))
          ((decides (nodes (t + 1)).cube_mem (S.base_has_d itStar.1) v htv).mpr hdv)
    exact decide_eq_true ⟨hAct, hNd, hNoQDNext⟩
  have hEvolves : ∀ t, (nodes (t + 1)).queue =
      QueueOrder.update (nodes t).queue (retFn t) (S.incomingItems (nodes t) (joints t)) := by
    intro t
    have h1 := (S.stepResult (nodes t) (joints t)).queue_eq
    dsimp only [retFn]
    rw [hStep t]
    exact h1
  -- Step 4: Persistent prefix of `itStar` stabilizes at `T2 ≥ T1' + 1`
  obtain ⟨T2, hT2ge, hAheadConst⟩ := QueueOrder.persistent_prefix
    (fun t => (nodes t).queue) retFn (fun t => S.incomingItems (nodes t) (joints t))
    itStar (T1' + 1) hEvolves (fun t ht => ⟨hInQStar t ht, hRetStar t ht⟩)
  let order := QueueOrder.ahead itStar (nodes T2).queue
  -- Every item in `order` is retained at every step `t ≥ T2`!
  have hOrderRet : ∀ t, T2 ≤ t → ∀ x ∈ order, retFn t x = true := by
    intro t ht x hx
    have hxNext : x ∈ QueueOrder.ahead itStar (nodes (t + 1)).queue := by
      rw [hAheadConst (t + 1) (by omega)]; exact hx
    rw [hEvolves t, QueueOrder.ahead_update itStar _ _ _ (hInQStar t (by omega)) (hRetStar t (by omega))] at hxNext
    exact (List.mem_filter.mp hxNext).2
  -- Step 5: Settle every item in `order ++ [itStar]` by `QueueProgress.settle_prefix`!
  let fullOrder := order ++ [itStar]
  let layer (t : Nat) (it : S.sys.Item) : Option Level := (nodes t).cfg.levelOf it
  have hFullMem : ∀ (t : Nat), T2 ≤ t → ∀ (i : Fin fullOrder.length), fullOrder[i] ∈ (nodes t).queue := by
    intro t ht i
    have hMem : fullOrder[i] ∈ order ++ [itStar] := List.getElem_mem i.isLt
    rw [List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hInOrd | hEq
    · have hInAh : fullOrder[i] ∈ QueueOrder.ahead itStar (nodes t).queue := by
        rw [hAheadConst t ht]; exact hInOrd
      obtain ⟨tl, htl⟩ := ahead_split (hInQStar t (by omega))
      exact htl ▸ List.mem_append_left _ hInAh
    · exact hEq ▸ hInQStar t (by omega)
  have hFullAhead : ∀ (t : Nat), T2 ≤ t → ∀ (i : Fin fullOrder.length),
      ∀ x ∈ QueueOrder.ahead fullOrder[i] (nodes t).queue,
        ∃ j : Fin fullOrder.length, j < i ∧ fullOrder[j] = x := by
    intro t ht i x hx
    have hAhEq : QueueOrder.ahead itStar (nodes t).queue = order := hAheadConst t ht
    obtain ⟨tl, htl⟩ := ahead_split (hInQStar t (by omega))
    rw [hAhEq] at htl
    have hQueueSplit : (nodes t).queue = fullOrder ++ tl := by
      simpa [fullOrder, List.append_assoc] using htl
    have hAhFull : QueueOrder.ahead fullOrder[i] (nodes t).queue =
        QueueOrder.ahead fullOrder[i] fullOrder :=
      hQueueSplit ▸ ahead_prefix_eq (List.getElem_mem i.isLt)
    rw [hAhFull] at hx
    have hFullNodup : fullOrder.Nodup := (List.nodup_append.mp (hQueueSplit ▸ (nodes t).queue_nodup)).1
    have hSplitI : fullOrder = fullOrder.take i.val ++ fullOrder[i] :: fullOrder.drop (i.val + 1) := by
      have h1 := List.take_append_drop i.val fullOrder
      have h2 : fullOrder.drop i.val = fullOrder[i] :: fullOrder.drop (i.val + 1) :=
        List.drop_eq_getElem_cons i.isLt
      rw [← h2]; exact h1.symm
    obtain ⟨tli, htli⟩ := ahead_split (xs := fullOrder) (List.getElem_mem i.isLt)
    have hTakeEq : QueueOrder.ahead fullOrder[i] fullOrder = fullOrder.take i.val :=
      nodup_prefix_eq (htli ▸ hFullNodup) (htli.symm.trans hSplitI)
    rw [hTakeEq] at hx
    obtain ⟨k, hkLt, hkEq⟩ := List.mem_iff_getElem.mp hx
    have hkLtI : k < i.val := by
      have := hkLt
      rw [List.length_take] at this
      omega
    refine ⟨⟨k, by omega⟩, hkLtI, ?_⟩
    simpa [List.getElem_take] using hkEq
  obtain ⟨T3, hT3ge, hAllSettled⟩ := QueueProgress.settle_prefix layer fullOrder (T2 + 1) (by
    intro i lower hLow hEarlier
    let curItem := fullOrder[i]
    -- Every item in `fullOrder` is retained from T2 onwards
    have hCurRet : ∀ t, T2 ≤ t → retFn t curItem = true := by
      intro t ht
      have hMem : curItem ∈ order ++ [itStar] := List.getElem_mem i.isLt
      rw [List.mem_append, List.mem_singleton] at hMem
      exact hMem.elim (hOrderRet t ht curItem) (fun eq => eq ▸ hRetStar t (by omega))
    -- At every `t ≥ lower`, `curItem` is configured (since predecessors are in good layers and `¬(q∨d)` at `t`)
    have hConfigured : ∀ t, lower ≤ t → ∃ l, layer t curItem = some l := by
      intro t ht
      apply S.configured_if_ahead_good (nodes t) curItem (hFullMem t (by omega) i)
      · intro x hx
        obtain ⟨j, hji, rfl⟩ := hFullAhead t (by omega) i x hx
        obtain ⟨r, hr⟩ := hEarlier j hji
        exact ⟨r, hr t ht⟩
      · have hRetPrev : retFn (t - 1) curItem = true := hCurRet (t - 1) (by omega)
        have hNoQD := (of_decide_eq_true hRetPrev).2.2
        simpa [show (t - 1) + 1 = t by omega] using hNoQD
    -- At every `t ≥ lower`, level of `curItem` is non-increasing and drops from `.transition`
    have hAdvances : ∀ t, lower ≤ t → ∀ a b, layer t curItem = some a →
        layer (t + 1) curItem = some b → b.index ≤ a.index ∧ (∀ r, a = .transition r → b.index < a.index) := by
      intro t ht a b ha hb
      have hB' : (S.stepNode (nodes t) (joints t)).cfg.levelOf curItem = some b := by
        simpa [layer, hStep t] using hb
      apply S.stepNode_level_progress (nodes t) (joints t) curItem (hFullMem t (by omega) i) a b ha hB'
      · intro x hx
        obtain ⟨j, hji, rfl⟩ := hFullAhead t (by omega) i x hx
        have hMemJ : fullOrder[j] ∈ order ++ [itStar] := List.getElem_mem j.isLt
        rw [List.mem_append, List.mem_singleton] at hMemJ
        have hRetJ : retFn t fullOrder[j] = true :=
          hMemJ.elim (hOrderRet t (by omega) fullOrder[j]) (fun eq => eq ▸ hRetStar t (by omega))
        simpa [retFn, hStep t] using hRetJ
      · simpa [retFn, hStep t] using hCurRet t (by omega)
      · intro x hx
        obtain ⟨j, hji, rfl⟩ := hFullAhead t (by omega) i x hx
        obtain ⟨r, hr⟩ := hEarlier j hji
        exact ⟨r, hr t ht, by simpa [layer, hStep t] using hr (t + 1) (by omega)⟩
    exact QueueProgress.settle_item layer curItem lower hConfigured hAdvances)
  -- Step 6: Extract `itStar` (the last element of `fullOrder`) settling in a good layer → `¬p`!
  let lastIdx : Fin fullOrder.length := ⟨order.length, by simp [fullOrder]⟩
  have hLastEq : fullOrder[lastIdx] = itStar := by simp [fullOrder, lastIdx]
  obtain ⟨rStar, hFixedStar⟩ := hAllSettled lastIdx
  rw [hLastEq] at hFixedStar
  refine ⟨T3, by omega, fun t ht => ?_⟩
  exact S.good_level_avoids_p (nodes t) itStar rStar (hFixedStar t ht)

/-! ### Positive strategy and negative counter-path realization (Section 10.2) -/

/-- Follow a request along a sequence of joint profiles (most recent at head) starting from a base history length. -/
noncomputable def trackReq (root : Vertex S.base) (startLen : Nat)
    (startReq : S.sys.ReqId) : List (Profile n S.numPos S.numNeg) → S.sys.ReqId
  | [] => startReq
  | j :: rest =>
    if (j :: rest).length = startLen then startReq
    else S.nextReq (S.nodeAt root rest).cube (trackReq root startLen startReq rest)

/-- Positive strategy for coalition `(S.posReq i).coal` realizing a true positive request `i`
    from history length `startLen` (Section 10.2). -/
noncomputable def positiveStrategy (root : Vertex S.base)
    (startLen : Nat) (i : Fin S.numPos) :
    (S.treeGame.{u} root).Strategy := by
  classical
  exact fun _ state _ =>
    match S.trackReq root startLen (.inl i) state.down with
    | .inl i' => ⟨(some i', 0)⟩
    | .inr _ => ⟨(none, 0)⟩

theorem positive_strategy_fair (root : Vertex S.base) (word : (S.treeGame.{u} root).Path)
    (start : Nat) (i : Fin S.numPos)
    (hInitW : Member (S.nodeAt root (word.val start).down).cube (S.posReq i).W.val) :
    ∃ σ : (S.treeGame.{u} root).Strategy,
      ∀ v : (S.treeGame.{u} root).Path,
        (S.treeGame.{u} root).Outcome word start (S.posReq i).coal σ v →
        ∃ (reqSeq : Nat → S.sys.ReqId) (stable : Nat),
          reqSeq start = .inl i ∧ start ≤ stable ∧
          (∀ t, start ≤ t → reqSeq (t + 1) = S.nextReq (S.nodeAt root (v.val t).down).cube (reqSeq t)) ∧
          (∀ t, stable ≤ t → reqSeq t = reqSeq stable ∧
            ¬ Member (S.nodeAt root (v.val t).down).cube (S.sys.spec (reqSeq stable)).d.val) ∧
          ∀ idx : Fin (S.sys.spec (reqSeq stable)).streett.length,
            let it : S.sys.Item := ⟨reqSeq stable, idx⟩
            InfinitelyOften (fun t => Member (S.nodeAt root (v.val t).down).cube (S.sys.itemP it).val) →
            InfinitelyOften (fun t => Member (S.nodeAt root (v.val t).down).cube (S.sys.itemQ it).val) := by
  classical
  let startHist := (word.val start).down
  refine ⟨S.positiveStrategy.{u} root startHist.length i, fun v hOut => ?_⟩
  let joints : Nat → Profile n S.numPos S.numNeg := fun t =>
    Classical.choose (S.treeGame_step_profile root v t)
  have hJointSpec (t : Nat) := Classical.choose_spec (S.treeGame_step_profile root v t)
  have hLenGrow : ∀ t, start ≤ t → (v.val t).down.length = startHist.length + (t - start) := by
    intro t ht
    induction t with
    | zero =>
      have h0 : start = 0 := by omega
      subst h0
      have hSame := hOut.1 0 (Nat.le_refl _)
      simp [startHist, hSame]
    | succ t ih =>
      by_cases hEq : start = t + 1
      · have hSame := hOut.1 (t + 1) (by omega)
        simp [startHist, hEq, hSame]
      · have hle : start ≤ t := by omega
        rw [(hJointSpec t).1, List.length_cons, ih hle]
        omega
  let reqSeq (t : Nat) : S.sys.ReqId := S.trackReq root startHist.length (.inl i) (v.val t).down
  have hReqStart : reqSeq start = .inl i := by
    have hSame : (v.val start).down = startHist := congrArg ULift.down (hOut.1 start (Nat.le_refl _))
    dsimp only [reqSeq]
    rw [hSame]
    cases hS : startHist with
    | nil => rfl
    | cons _ _ => simp [trackReq]
  have hReqStep : ∀ t, start ≤ t → reqSeq (t + 1) = S.nextReq (S.nodeAt root (v.val t).down).cube (reqSeq t) := by
    intro t ht
    dsimp only [reqSeq]
    rw [(hJointSpec t).1]
    have hNe : (v.val t).down.length + 1 ≠ startHist.length := by
      rw [hLenGrow t ht]
      omega
    simp [trackReq, hNe]
  have hReqPos : ∀ t, start ≤ t → ∃ i', reqSeq t = .inl i' ∧ (S.posReq i').coal = (S.posReq i).coal := by
    intro t ht
    induction t with
    | zero =>
      have h0 : start = 0 := by omega
      subst h0
      exact ⟨i, hReqStart, rfl⟩
    | succ t ih =>
      by_cases hEq : start = t + 1
      · subst hEq; exact ⟨i, hReqStart, rfl⟩
      · obtain ⟨i', hi', hCoal⟩ := ih (by omega)
        obtain ⟨i'', hi'', hCoal'⟩ := S.nextReq_pos (S.nodeAt root (v.val t).down).cube i'
        exact ⟨i'', by rw [hReqStep t (by omega), hi', hi''], hCoal'.trans hCoal⟩
  have hActive : ∀ t, start ≤ t → S.activeReq (joints t) (reqSeq t) := by
    intro t ht
    obtain ⟨i', hi', hCoal⟩ := hReqPos t ht
    rw [hi']
    intro a ha
    obtain ⟨move, hAgrees, hOutMove⟩ := hOut.2 t ht
    have hMoveEq : (fun x => (move x).down) = joints t := by
      have h1 : (fun x => (move x).down) :: (v.val t).down = (v.val (t + 1)).down :=
        congrArg ULift.down hOutMove
      have h2 := (hJointSpec t).1
      exact (List.cons.inj (h1.trans h2)).1
    have hMemOrig : (S.posReq i).coal.getLsbD a.val = true := hCoal ▸ ha
    have hA := hAgrees a hMemOrig
    have hPosMove : (S.positiveStrategy.{u} root startHist.length i
        ((S.treeGame.{u} root).earlier v.val start t) (v.val t) a).down = (some i', 0) := by
      simp [positiveStrategy, reqSeq] at hi' ⊢
      rw [hi']
    have hJ := congrFun hMoveEq a
    rw [← hJ, hA, hPosMove]
  obtain ⟨stable, hStGe, hStConst, hFair⟩ := S.fairness_of_triggered_path
    (fun t => S.nodeAt root (v.val t).down) joints (fun t => (hJointSpec t).2)
    start reqSeq (by
      rw [hReqStart, congrArg ULift.down (hOut.1 start (Nat.le_refl _))]
      exact hInitW)
    hReqStep hActive
  exact ⟨reqSeq, stable, hReqStart, hStGe, hReqStep, hStConst, hFair⟩

private noncomputable def negCounterStep (root : Vertex S.base) (j : Fin S.numNeg)
    (σ : (S.treeGame.{u} root).Strategy) :
    (List (S.treeGame.{u} root).State × (S.treeGame.{u} root).State ×
      { j' : Fin S.numNeg // (S.negReq j').coal = (S.negReq j).coal }) →
    (List (S.treeGame.{u} root).State × (S.treeGame.{u} root).State ×
      { j' : Fin S.numNeg // (S.negReq j').coal = (S.negReq j).coal })
  | ⟨hist, st, ⟨j', hCoal⟩⟩ =>
    let prop : Profile n S.numPos S.numNeg := fun a => (σ hist st a).down
    let hProper : (S.negReq j').coal ≠ Effectivity.grand n := (S.negReq j').proper (S.neg_pol j')
    let hActEx := JointAction.activate_negative (S.nodeReqs (S.nodeAt root st.down)) j' hProper prop
    let resp : Profile n S.numPos S.numNeg := Classical.choose hActEx
    let nextSt : (S.treeGame.{u} root).State := ⟨resp :: st.down⟩
    let hNextEx := S.nextReq_neg (S.nodeAt root st.down).cube j'
    let j'' : Fin S.numNeg := Classical.choose hNextEx
    let hCoal'' : (S.negReq j'').coal = (S.negReq j).coal :=
      (Classical.choose_spec hNextEx).2.trans hCoal
    (hist ++ [st], nextSt, ⟨j'', hCoal''⟩)

private noncomputable def negCounterSeq (root : Vertex S.base) (j : Fin S.numNeg)
    (σ : (S.treeGame.{u} root).Strategy) (st0 : (S.treeGame.{u} root).State) :
    Nat → (List (S.treeGame.{u} root).State × (S.treeGame.{u} root).State ×
      { j' : Fin S.numNeg // (S.negReq j').coal = (S.negReq j).coal })
  | 0 => ([], st0, ⟨j, rfl⟩)
  | d + 1 => S.negCounterStep.{u} root j σ (negCounterSeq root j σ st0 d)

/-- Negative counter-path realization: for any true negative request `j` at `w.val start`
    and any `(S.negReq j).coal`-strategy `σ`, there is an outcome path of `σ` along which
    the tracked negative request satisfies every Streett condition (Section 10.2). -/
theorem negative_counterpath_fair (root : Vertex S.base) (word : (S.treeGame.{u} root).Path)
    (start : Nat) (j : Fin S.numNeg)
    (hInitW : Member (S.nodeAt root (word.val start).down).cube (S.negReq j).W.val)
    (σ : (S.treeGame.{u} root).Strategy) :
    ∃ (v : (S.treeGame.{u} root).Path) (reqSeq : Nat → S.sys.ReqId) (stable : Nat),
      (S.treeGame.{u} root).Outcome word start (S.negReq j).coal σ v ∧
      reqSeq start = .inr j ∧ start ≤ stable ∧
      (∀ t, start ≤ t → reqSeq (t + 1) = S.nextReq (S.nodeAt root (v.val t).down).cube (reqSeq t)) ∧
      (∀ t, stable ≤ t → reqSeq t = reqSeq stable ∧
        ¬ Member (S.nodeAt root (v.val t).down).cube (S.sys.spec (reqSeq stable)).d.val) ∧
      ∀ idx : Fin (S.sys.spec (reqSeq stable)).streett.length,
        let it : S.sys.Item := ⟨reqSeq stable, idx⟩
        InfinitelyOften (fun t => Member (S.nodeAt root (v.val t).down).cube (S.sys.itemP it).val) →
        InfinitelyOften (fun t => Member (S.nodeAt root (v.val t).down).cube (S.sys.itemQ it).val) := by
  classical
  let G := S.treeGame.{u} root
  let seq := S.negCounterSeq.{u} root j σ (word.val start)
  let vWord (t : Nat) : G.State :=
    if t < start then word.val t else (seq (t - start)).2.1
  have hSeqHist : ∀ d, (seq d).1 = G.earlier vWord start (start + d) := by
    intro d
    induction d with
    | zero =>
      simp only [seq, negCounterSeq, Game.earlier]
      rw [show start + 0 - start = 0 by omega]
      rfl
    | succ d ih =>
      have hStep1 : (seq (d + 1)).1 = (seq d).1 ++ [(seq d).2.1] := rfl
      rw [hStep1, ih]
      unfold Game.earlier
      have hSub1 : start + d - start = d := by omega
      have hSub2 : start + (d + 1) - start = d + 1 := by omega
      rw [hSub1, hSub2]
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton] at hk1
        by_cases hlt : k < d
        · simp [List.getElem_append_left, hlt]
        · have hEq : k = d := by omega
          subst hEq
          simp [vWord, show ¬ start + k < start by omega]
  have hStepData : ∀ d,
      let st := (seq d).2.1
      let j' := (seq d).2.2.1
      let resp : Profile n S.numPos S.numNeg :=
        Classical.choose (JointAction.activate_negative (S.nodeReqs (S.nodeAt root st.down)) j'
          ((S.negReq j').proper (S.neg_pol j')) (fun a => (σ (seq d).1 st a).down))
      (seq (d + 1)).2.1 = ⟨resp :: st.down⟩ ∧
      S.activeNeg resp j' ∧
      (∀ a, Reports.Member (S.negReq j).coal a → resp a = (σ (seq d).1 st a).down) ∧
      S.nextReq (S.nodeAt root st.down).cube (.inr j') = .inr (seq (d + 1)).2.2.1 := by
    intro d
    dsimp only [seq, negCounterSeq, negCounterStep]
    let st := (S.negCounterSeq.{u} root j σ (word.val start) d).2.1
    let j' := (S.negCounterSeq.{u} root j σ (word.val start) d).2.2.1
    let hCoal := (S.negCounterSeq.{u} root j σ (word.val start) d).2.2.2
    have hSpec := Classical.choose_spec (JointAction.activate_negative (S.nodeReqs (S.nodeAt root st.down)) j'
      ((S.negReq j').proper (S.neg_pol j')) (fun a => (σ (S.negCounterSeq.{u} root j σ (word.val start) d).1 st a).down))
    have hNextSpec := Classical.choose_spec (S.nextReq_neg (S.nodeAt root st.down).cube j')
    have hCoal' : ((S.nodeReqs (S.nodeAt root st.down)).negative j').coalition = (S.negReq j).coal := hCoal
    exact ⟨rfl, hSpec.1, fun a ha => hSpec.2 a (hCoal'.symm ▸ ha), hNextSpec.1⟩
  have hValidPath : ∀ t, G.Successor (vWord t) (vWord (t + 1)) := by
    intro t
    by_cases h1 : t + 1 < start
    · have h0 : t < start := by omega
      simpa [vWord, h0, h1] using word.property t
    · by_cases h0 : t < start
      · have hEq : t + 1 = start := by omega
        have hSub : t + 1 - start = 0 := by omega
        simp only [vWord, h0, h1, ↓reduceIte, hSub, seq, negCounterSeq]
        exact hEq ▸ word.property t
      · have hSub : t + 1 - start = (t - start) + 1 := by omega
        simp only [vWord, h0, h1, ↓reduceIte, hSub]
        obtain ⟨hNext, _, _, _⟩ := hStepData (t - start)
        let resp := Classical.choose (JointAction.activate_negative
          (S.nodeReqs (S.nodeAt root (seq (t - start)).2.1.down)) (seq (t - start)).2.2.1
          ((S.negReq (seq (t - start)).2.2.1).proper (S.neg_pol _))
          (fun a => (σ (seq (t - start)).1 (seq (t - start)).2.1 a).down))
        exact ⟨fun a => ⟨resp a⟩, hNext.symm⟩
  let v : G.Path := ⟨vWord, hValidPath⟩
  have hOut : G.Outcome word start (S.negReq j).coal σ v := by
    refine ⟨?_, ?_⟩
    · intro k hk
      by_cases hlt : k < start
      · simp [v, vWord, hlt]
      · have hEq : k = start := by omega
        subst hEq; simp [v, vWord, seq, negCounterSeq]
    · intro t ht
      have hnot0 : ¬ t < start := by omega
      have hnot1 : ¬ t + 1 < start := by omega
      have hSub : t + 1 - start = (t - start) + 1 := by omega
      obtain ⟨hNext, _, hAg, _⟩ := hStepData (t - start)
      have hEarEq : G.earlier v.val start t = (seq (t - start)).1 := by
        have := hSeqHist (t - start)
        simpa [v, show start + (t - start) = t by omega] using this.symm
      have hStEq : v.val t = (seq (t - start)).2.1 := by simp [v, vWord, hnot0]
      have hSt1Eq : v.val (t + 1) = (seq ((t - start) + 1)).2.1 := by simp [v, vWord, hnot1, hSub]
      let resp := Classical.choose (JointAction.activate_negative
        (S.nodeReqs (S.nodeAt root (seq (t - start)).2.1.down)) (seq (t - start)).2.2.1
        ((S.negReq (seq (t - start)).2.2.1).proper (S.neg_pol _))
        (fun a => (σ (seq (t - start)).1 (seq (t - start)).2.1 a).down))
      refine ⟨fun a => ⟨resp a⟩, ?_, ?_⟩
      · intro a ha
        rw [hEarEq, hStEq]
        exact congrArg ULift.up (hAg a ha)
      · rw [hStEq, hSt1Eq, hNext]
        rfl
  let joints : Nat → Profile n S.numPos S.numNeg := fun t =>
    Classical.choose (S.treeGame_step_profile root v t)
  have hJointSpec (t : Nat) := Classical.choose_spec (S.treeGame_step_profile root v t)
  let reqSeq (t : Nat) : S.sys.ReqId := .inr (seq (t - start)).2.2.1
  have hReqStart : reqSeq start = .inr j := by simp [reqSeq, seq, negCounterSeq]
  have hReqStep : ∀ t, start ≤ t → reqSeq (t + 1) = S.nextReq (S.nodeAt root (v.val t).down).cube (reqSeq t) := by
    intro t ht
    have hnot0 : ¬ t < start := by omega
    have hSub : t + 1 - start = (t - start) + 1 := by omega
    obtain ⟨_, _, _, hNextR⟩ := hStepData (t - start)
    simp only [reqSeq, hSub, v, vWord, hnot0, ↓reduceIte]
    exact hNextR.symm
  have hActive : ∀ t, start ≤ t → S.activeReq (joints t) (reqSeq t) := by
    intro t ht
    have hnot0 : ¬ t < start := by omega
    have hnot1 : ¬ t + 1 < start := by omega
    have hSub : t + 1 - start = (t - start) + 1 := by omega
    obtain ⟨hNext, hActN, _, _⟩ := hStepData (t - start)
    have hv1 : (v.val (t + 1)).down = (seq ((t - start) + 1)).2.1.down := by
      simp [v, vWord, hnot1, hSub]
    have h1 : (seq ((t - start) + 1)).2.1.down = joints t :: (v.val t).down :=
      hv1.symm.trans (hJointSpec t).1
    have hEqJ := (List.cons.inj (h1.symm.trans (congrArg ULift.down hNext))).1
    change S.activeNeg (joints t) _
    rw [hEqJ]
    exact hActN
  obtain ⟨stable, hStGe, hStConst, hFair⟩ := S.fairness_of_triggered_path
    (fun t => S.nodeAt root (v.val t).down) joints (fun t => (hJointSpec t).2)
    start reqSeq (by
      rw [hReqStart]
      simpa [v, vWord, seq, negCounterSeq, RequestSystem.spec] using hInitW)
    hReqStep hActive
  exact ⟨v, reqSeq, stable, hOut, hReqStart, hStGe, hReqStep, hStConst, hFair⟩

end SteppedRequestSystem
end ATLstarPast.HistoryTree

