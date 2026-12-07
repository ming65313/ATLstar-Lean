import ATLstarPast.JointSuccessor

/-! One action at a node declares at most one positive request. The XOR
ticket selects at most one negative request, which needs neutral outsiders.
Successor selection is over the entire joint action and uses one fixed
source effectivity table. -/
namespace ATLstarPast.JointAction
open Effectivity JointSuccessor

universe u
variable {n p m : Nat} {V : Type u}

structure Requests (n p m : Nat) (V : Type u) where
  positive : Fin p → Goal n V
  negative : Fin m → Goal n V

abbrev Vote (p m : Nat) := Option (Fin p) × BitVec m
abbrev Profile (n p m : Nat) := Fin n → Vote p m

def Positive (req : Requests n p m V) (joint : Profile n p m) (i : Fin p) : Prop :=
  ∀ a, Reports.Member (req.positive i).coalition a → (joint a).1 = some i

def Negative (req : Requests n p m V) (joint : Profile n p m) (j : Fin m) : Prop :=
  (Reports.tally (fun a => (joint a).2) (List.finRange n)).toNat = j.val ∧
    ∀ a, ¬ Reports.Member (req.negative j).coalition a → (joint a).1 = none

theorem positive_disjoint (req : Requests n p m V) (joint : Profile n p m)
    {i j : Fin p} (hi : Positive req joint i) (hj : Positive req joint j) (ne : i ≠ j) :
    (req.positive i).coalition &&& (req.positive j).coalition = 0 :=
  disjoint_of_no_shared_member (fun a ai aj =>
    ne (Option.some.inj ((hi a ai).symm.trans (hj a aj))))

theorem negative_unique (req : Requests n p m V) (joint : Profile n p m)
    {i j : Fin m} (hi : Negative req joint i) (hj : Negative req joint j) : i = j :=
  Fin.ext (hi.1.symm.trans hj.1)

theorem positive_inside_negative (req : Requests n p m V) (joint : Profile n p m)
    {i : Fin p} {j : Fin m} (hi : Positive req joint i) (hj : Negative req joint j)
    {a : Fin n} (member : Reports.Member (req.positive i).coalition a) :
    Reports.Member (req.negative j).coalition a := by
  apply Classical.byContradiction
  intro outside
  have clash : (some i : Option (Fin p)) = none := (hi a member).symm.trans (hj.2 a outside)
  cases clash

theorem activate_negative (req : Requests n p m V) (j : Fin m)
    (proper : (req.negative j).coalition ≠ grand n) (proposal : Profile n p m) :
    ∃ response : Profile n p m, Negative req response j ∧
      ∀ a, Reports.Member (req.negative j).coalition a → response a = proposal a := by
  classical
  obtain ⟨outside, notMember⟩ := Reports.outsider _ proper
  obtain ⟨ticket, unchanged, exactTotal⟩ :=
    Reports.set_tally (fun a => (proposal a).2) outside (BitVec.ofNat m j.val)
  let response : Profile n p m := fun a =>
    (if Reports.Member (req.negative j).coalition a then (proposal a).1 else none, ticket a)
  refine ⟨response, ⟨?_, fun a no => by simp [response, no]⟩, fun a yes => ?_⟩
  · change (Reports.tally ticket (List.finRange n)).toNat = j.val
    rw [exactTotal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans j.isLt Nat.lt_two_pow_self)]
  · have distinct : a ≠ outside := fun eq => notMember (eq ▸ yes)
    change ((if Reports.Member (req.negative j).coalition a then (proposal a).1 else none), ticket a) =
      proposal a
    rw [ite_eq_left yes, unchanged a distinct]

structure Prefix (p m : Nat) (V : Type u) where
  positives : List (Fin p)
  negative : Option (Fin m)
  target : Target V

def Prefix.coalition (plan : Prefix p m V) (req : Requests n p m V) :=
  coalitionOf (plan.positives.map req.positive)

structure Prefix.Ready (plan : Prefix p m V) (req : Requests n p m V)
    (joint : Profile n p m) (power : Coalition n → Target V → Prop) : Prop where
  allPositive : ∀ i ∈ plan.positives, Positive req joint i
  allNegative : ∀ j, plan.negative = some j → Negative req joint j
  step : match plan.negative with
    | none => power (plan.coalition req) plan.target
    | some j => Hit power ⟨(req.negative j).coalition &&& ~~~(plan.coalition req), plan.target⟩

def Selected (req : Requests n p m V) (joint : Profile n p m)
    (plan : Prefix p m V) (power : Coalition n → Target V → Prop) (v : V) : Prop :=
  support power v ∧ plan.target v ∧
    (∀ i, Positive req joint i → i ∉ plan.positives → (req.positive i).target v) ∧
    (∀ j, Negative req joint j → plan.negative ≠ some j → (req.negative j).target v)

private noncomputable def extra (req : Requests n p m V)
    (joint : Profile n p m) (plan : Prefix p m V) : List (Fin p) := by
  classical
  exact (List.finRange p).filter (fun i => decide (Positive req joint i ∧ i ∉ plan.positives))

private theorem mem_extra (req : Requests n p m V)
    (joint : Profile n p m) (plan : Prefix p m V) (i : Fin p) :
    i ∈ extra req joint plan ↔ Positive req joint i ∧ i ∉ plan.positives := by
  classical
  simp [extra]

private theorem compatible_map (req : Requests n p m V) (joint : Profile n p m)
    (ids : List (Fin p)) (unique : ids.Nodup) (active : ∀ i ∈ ids, Positive req joint i) :
    compatible (ids.map req.positive) := by
  induction ids with
  | nil => simp [compatible]
  | cons i ids ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (List.nodup_cons.mp unique).2 (fun j mem => active j (List.mem_cons_of_mem _ mem))⟩
    intro g hg
    obtain ⟨j, listed, rfl⟩ := List.mem_map.mp hg
    exact positive_disjoint req joint (active i List.mem_cons_self) (active j (List.mem_cons_of_mem _ listed))
      (fun eq => (List.nodup_cons.mp unique).1 (eq ▸ listed))

private theorem prefix_disjoint (req : Requests n p m V) (joint : Profile n p m)
    (plan : Prefix p m V) (allPositive : ∀ i ∈ plan.positives, Positive req joint i)
    {i : Fin p} (active : Positive req joint i) (outside : i ∉ plan.positives) :
    plan.coalition req &&& (req.positive i).coalition = 0 := by
  apply disjoint_of_no_shared_member
  intro a pre incoming
  obtain ⟨g, hg, member⟩ := (coalitionOf_member _ a).mp pre
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact outside (Option.some.inj ((active a incoming).symm.trans (allPositive j hj a member)) ▸ hj)

private theorem prefix_inside (req : Requests n p m V) (joint : Profile n p m)
    (plan : Prefix p m V) (allPositive : ∀ i ∈ plan.positives, Positive req joint i)
    {j : Fin m} (active : Negative req joint j) {a : Fin n}
    (member : Reports.Member (plan.coalition req) a) :
    Reports.Member (req.negative j).coalition a := by
  obtain ⟨g, hg, member'⟩ := (coalitionOf_member _ a).mp member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  exact positive_inside_negative req joint (allPositive i hi) active member'

/-- For one profile, choose one supported label for the configured
plan and all other requests triggered by this very profile. -/
theorem select (req : Requests n p m V) (joint : Profile n p m)
    (plan : Prefix p m V) {power : Coalition n → Target V → Prop}
    (laws : Laws power) (finite : FinitelyMany V) (ready : plan.Ready req joint power)
    (positivePower : ∀ i, power (req.positive i).coalition (req.positive i).target)
    (negativePower : ∀ j, Hit power (req.negative j)) :
    ∃ v, Selected req joint plan power v := by
  classical
  let ids := extra req joint plan
  let others := ids.map req.positive
  let head : Goal n V := ⟨plan.coalition req, plan.target⟩
  have listOk : compatible others :=
    compatible_map req joint ids ((List.nodup_finRange _).filter _)
      (fun i mem => ((mem_extra req joint plan i).mp mem).1)
  have otherPower (g : Goal n V) (mem : g ∈ others) : power g.coalition g.target := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact positivePower i
  have headOk : compatible (head :: others) := by
    apply List.pairwise_cons.mpr
    refine ⟨?_, listOk⟩
    intro g mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    exact prefix_disjoint req joint plan ready.allPositive
      ((mem_extra req joint plan i).mp hi).1 ((mem_extra req joint plan i).mp hi).2
  have decode {v : V} (tail : ∀ g ∈ others, g.target v)
      (i : Fin p) (active : Positive req joint i) (notCovered : i ∉ plan.positives) :
      (req.positive i).target v :=
    tail _ (List.mem_map.mpr ⟨i, (mem_extra req joint plan i).mpr ⟨active, notCovered⟩, rfl⟩)
  cases neg : plan.negative with
  | some j =>
    have active := ready.allNegative j neg
    have hits : Hit power ⟨(req.negative j).coalition &&& ~~~(plan.coalition req), plan.target⟩ := by
      have step := ready.step
      rwa [neg] at step
    have included (g : Goal n V) (mem : g ∈ others) (a : Fin n)
        (member : Reports.Member g.coalition a) :
        Reports.Member ((req.negative j).coalition &&& ~~~(plan.coalition req)) a := by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      obtain ⟨triggers, outside⟩ := (mem_extra req joint plan i).mp hi
      have inside := positive_inside_negative req joint triggers active member
      have split := congrArg (fun c : Coalition n => c.getLsbD a.val)
        (prefix_disjoint req joint plan ready.allPositive triggers outside)
      have memberBit : (req.positive i).coalition[a.val] = true := member
      have insideBit : (req.negative j).coalition[a.val] = true := inside
      have noPrefix : (plan.coalition req)[a.val] = false := by
        simpa [memberBit] using split
      change ((req.negative j).coalition &&& ~~~(plan.coalition req)).getLsbD a.val = true
      simp [insideBit, noPrefix, a.isLt]
    obtain ⟨v, ⟨supported, tail⟩, main⟩ :=
      choose_mixed laws finite others listOk otherPower _ hits included
    refine ⟨v, supported, main, decode tail, fun k hk notCovered => ?_⟩
    exact (notCovered (neg.trans (congrArg some (negative_unique req joint active hk)))).elim
  | none =>
    have headPower : power head.coalition head.target := by
      have step := ready.step
      rwa [neg] at step
    have allPower (g : Goal n V) (mem : g ∈ head :: others) : power g.coalition g.target :=
      (List.mem_cons.mp mem).elim (fun eq => eq ▸ headPower) (otherPower g)
    have decodeAll {v : V} (common : common power (head :: others) v) :
        support power v ∧ plan.target v ∧
          ∀ i, Positive req joint i → i ∉ plan.positives → (req.positive i).target v :=
      ⟨common.1, common.2 head List.mem_cons_self,
        decode (fun g mem => common.2 g (List.mem_cons_of_mem _ mem))⟩
    by_cases any : ∃ j, Negative req joint j
    · obtain ⟨j, active⟩ := any
      have inside (g : Goal n V) (mem : g ∈ head :: others) (a : Fin n)
          (member : Reports.Member g.coalition a) : Reports.Member (req.negative j).coalition a := by
        rcases List.mem_cons.mp mem with rfl | inOthers
        · exact prefix_inside req joint plan ready.allPositive active member
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp inOthers
          exact positive_inside_negative req joint ((mem_extra req joint plan i).mp hi).1 active member
      obtain ⟨v, all, last⟩ := choose_mixed laws finite (head :: others) headOk allPower
        (req.negative j) (negativePower j) inside
      obtain ⟨supported, first, tail⟩ := decodeAll all
      exact ⟨v, supported, first, tail, fun k hk _ => negative_unique req joint active hk ▸ last⟩
    · obtain ⟨v, all⟩ := choose_positive laws finite (head :: others) headOk allPower
      obtain ⟨supported, first, tail⟩ := decodeAll all
      exact ⟨v, supported, first, tail, fun j hit _ => (any ⟨j, hit⟩).elim⟩

/-- Make one total table on the fixed source by selecting a successor for
each joint profile. The retained plan can depend on that profile. -/
theorem joint_table (req : Requests n p m V)
    (plan : Profile n p m → Prefix p m V) {power : Coalition n → Target V → Prop}
    (laws : Laws power) (finite : FinitelyMany V)
    (ready : ∀ joint, (plan joint).Ready req joint power)
    (positivePower : ∀ i, power (req.positive i).coalition (req.positive i).target)
    (negativePower : ∀ j, Hit power (req.negative j)) :
    ∃ outcome : Profile n p m → V, ∀ joint, Selected req joint (plan joint) power (outcome joint) := by
  classical
  let able := fun joint => select req joint (plan joint) laws finite (ready joint) positivePower negativePower
  exact ⟨fun j => Classical.choose (able j), fun j => Classical.choose_spec (able j)⟩

end ATLstarPast.JointAction

