import ATLstarPast.Effectivity

/-! A finite game form for the one-step effectivity laws of c8. Each agent
may co-sign one proposal (coalition, target). A proposal takes effect when
every member signs it. Distinct effective proposals are therefore disjoint. -/
namespace ATLstarPast.Effectivity
universe u
variable {n : Nat} {V : Type u}

structure GameForm (n : Nat) (V : Type u) where
  Action : Type u
  available : Nonempty Action
  finite : FinitelyMany Action
  outcome : (Fin n → Action) → V

def GameForm.Enforces (T : GameForm n V) (c : Coalition n) (X : Target V) :=
  ∃ proposal : Fin n → T.Action, ∀ joint : Fin n → T.Action,
    (∀ i : Fin n, c.getLsbD i.val=true → joint i=proposal i) → X (T.outcome joint)

namespace Reports

private def subsets : List V → List (List V)
  | [] => [[]]
  | v::vs => subsets vs ++ (subsets vs).map (v :: ·)

private theorem filter_list (xs : List V) (f : V → Bool) : xs.filter f∈subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih => by_cases h : f x=true <;> simp [subsets,h,ih]

variable (G : Coalition n → Target V → Prop) (L : Laws G) (pool : List V)

def catalog : List (Coalition n × List V) :=
  (List.range (2^n)).flatMap (fun k => (subsets pool).map (fun xs => (BitVec.ofNat n k,xs)))

abbrev Id (n : Nat) (pool : List V) := Fin (catalog (n:=n) pool).length

def group (b : Id n pool) : Coalition n := ((catalog pool)[b.val]).1
def target (b : Id n pool) : Target V := (· ∈ ((catalog pool)[b.val]).2)

theorem code_for (full : ∀ v, v∈pool) (c : Coalition n) (X : Target V) :
    ∃ b : Id n pool, group pool b=c ∧ target pool b=X := by
  classical
  let xs := pool.filter fun v => decide (X v)
  have mem : (c,xs)∈catalog pool := List.mem_flatMap.mpr ⟨c.toNat,List.mem_range.mpr c.isLt,
    List.mem_map.mpr ⟨xs,filter_list ..,by simp⟩⟩
  obtain ⟨b,eq⟩ := List.mem_iff_get.mp mem
  refine ⟨b,congrArg Prod.fst eq,?_⟩
  funext v
  change (v∈((catalog pool).get b).2)=_
  rw [eq]
  simp [xs,full]

abbrev Ballot (n : Nat) (pool : List V) := Option (Id n pool)
abbrev Member (c : Coalition n) (i : Fin n) := c.getLsbD i.val=true

def Active (votes : Fin n → Ballot n pool) (b : Id n pool) :=
  group pool b ≠ 0 ∧ G (group pool b) (target pool b) ∧
    ∀ i, Member (group pool b) i → votes i=some b

noncomputable def approved (votes : Fin n → Ballot n pool) : List (Id n pool) := by
  classical
  exact (List.finRange _).filter (fun b => decide (Active G pool votes b))

theorem approved_iff (votes : Fin n → Ballot n pool) (b) :
    b∈approved G pool votes ↔ Active G pool votes b := by classical simp [approved]

private theorem separate {votes : Fin n → Ballot n pool} {a b : Id n pool}
    (ha : Active G pool votes a) (hb : Active G pool votes b) (ne : a≠b)
    (i) (ma : Member (group pool a) i) (mb : Member (group pool b) i) : False :=
  ne (Option.some.inj ((ha.2.2 i ma).symm.trans (hb.2.2 i mb)))

def join : List (Id n pool) → Coalition n
  | [] => 0
  | b::bs => group pool b ||| join bs

theorem join_member (bs : List (Id n pool)) (i) :
    Member (join pool bs) i ↔ ∃ b∈bs, Member (group pool b) i := by
  induction bs with
  | nil => simp [join,Member]
  | cons b bs ih =>
    change ((group pool b ||| join pool bs).getLsbD i.val=true) ↔ _
    simp only [BitVec.getLsbD_or,Bool.or_eq_true]
    change (Member (group pool b) i ∨ Member (join pool bs) i) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    grind

def allowed (bs : List (Id n pool)) : Target V :=
  fun v => support G v ∧ ∀ b∈bs, target pool b v

include L

theorem combine (fin : FinitelyMany V) (votes : Fin n → Ballot n pool)
    (bs : List (Id n pool)) (nd : bs.Nodup) (ok : ∀ b∈bs, Active G pool votes b) :
    G (join pool bs) (allowed G pool bs) := by
  induction bs with
  | nil =>
    exact L.up 0 (support G) _ (fun v hv => ⟨hv,by simp⟩) (support_enforceable L fin)
  | cons b bs ih =>
    have hb := ok b (by simp)
    have rest (a) (ma : a∈bs) := ok a (List.mem_cons_of_mem _ ma)
    have dis : group pool b &&& join pool bs=0 := by
      apply BitVec.eq_of_getElem_eq
      intro j hj
      simp
      intro h
      apply Bool.eq_false_iff.mpr
      change ¬ Member (join pool bs) ⟨j,hj⟩
      rintro joined
      obtain ⟨a,mem,ha⟩ := (join_member pool bs _).mp joined
      exact separate G pool hb (rest a mem) (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ mem)) _ h ha
    have law := L.union _ _ _ _ dis hb.2.1 (ih (List.nodup_cons.mp nd).2 rest)
    exact L.up _ _ _ (fun v hv => ⟨hv.2.1,fun a ma =>
      (List.mem_cons.mp ma).elim (fun eq => eq ▸ hv.1) (hv.2.2 a)⟩) law

theorem allowed_some (fin : FinitelyMany V) (votes : Fin n → Ballot n pool) :
    ∃ v, allowed G pool (approved G pool votes) v := by
  classical
  let bs := approved G pool votes
  have nd : bs.Nodup := (List.nodup_finRange _).filter _
  have en := combine G L pool fin votes bs nd (fun b mem => (approved_iff G pool votes b).mp mem)
  exact Classical.byContradiction (fun no => L.safe _ (L.up _ _ empty (fun v hv => no ⟨v,hv⟩) en))

/-- With outsiders abstaining, the intersection of all effective requests
is itself enforceable by c. This includes the empty coalition. -/
theorem response_target (fin : FinitelyMany V) (votes : Fin n → Ballot n pool) (c : Coalition n)
    (abstain : ∀ i, ¬ Member c i → votes i=none) : G c (allowed G pool (approved G pool votes)) := by
  classical
  let bs := approved G pool votes
  apply coalition_mono L (c:=join pool bs)
  · intro i hi
    obtain ⟨b,mem,hb⟩ := (join_member pool bs i).mp hi
    have active := (approved_iff G pool votes b).mp mem
    apply Classical.byContradiction
    intro no
    have clash := (abstain i no).symm.trans (active.2.2 i hb)
    contradiction
  · exact combine G L pool fin votes bs ((List.nodup_finRange _).filter _)
      (fun b mem => (approved_iff G pool votes b).mp mem)

end Reports
end ATLstarPast.Effectivity


