import ATLstarPast.CoalitionReports

/-! A total finite game form for c8. With all other actions fixed a free
agent can adjust an XOR vote to select any permitted outcome. A vote only
breaks ties and never invalidates an effective signed proposal. -/
namespace ATLstarPast.Effectivity.Reports
universe u
variable {n : Nat} {V : Type u}
variable (G : Coalition n → Target V → Prop) (L : Laws G) (pool : List V)
variable (fin : FinitelyMany V) (full : ∀ v, v∈pool)

abbrev Action (n : Nat) (pool : List V) := ULift.{u} (Ballot n pool × BitVec pool.length)

private theorem finite_list {Q : Type u} (xs : List Q) (all : ∀ q, q∈xs) : FinitelyMany Q :=
  ⟨xs.length,(fun i => xs.get i),fun q => List.mem_iff_get.mp (all q)⟩

theorem finite_actions : FinitelyMany (Action n pool) := by
  let choices : List (Ballot n pool) := none :: (List.finRange _).map some
  have covers (c : Ballot n pool) : c∈choices := by cases c <;> simp [choices]
  let votes := (List.range (2^pool.length)).map (BitVec.ofNat pool.length)
  have codes (v : BitVec pool.length) : v∈votes :=
    List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr v.isLt,by simp⟩
  apply finite_list (choices.flatMap (fun c => votes.map (fun v => ULift.up (c,v))))
  intro a
  exact List.mem_flatMap.mpr ⟨a.down.1,covers _,List.mem_map.mpr ⟨a.down.2,codes _,rfl⟩⟩

def tally {k} (f : Fin n → BitVec k) (xs : List (Fin n)) := xs.foldr (fun i acc => f i ^^^ acc) 0

private theorem flip_tally {k} (f : Fin n → BitVec k) (i : Fin n) (d : BitVec k)
    (xs : List (Fin n)) (nd : xs.Nodup) :
    tally (fun j => if j=i then f j ^^^ d else f j) xs =
      if i∈xs then tally f xs ^^^ d else tally f xs := by
  induction xs with
  | nil => simp [tally]
  | cons h xs ih =>
    change (if h=i then _ else f h) ^^^ tally _ xs = if i∈h::xs then _ else _
    rw [ih (List.nodup_cons.mp nd).2]
    by_cases eq : h=i
    · subst h
      have no := (List.nodup_cons.mp nd).1
      simp [tally,no,BitVec.xor_assoc,BitVec.xor_comm]
    · by_cases mem : i∈xs <;> simp [tally,eq,Ne.symm eq,mem,BitVec.xor_assoc]

theorem set_tally {k} (f : Fin n → BitVec k) (i : Fin n) (desired : BitVec k) :
    ∃ adjusted : Fin n → BitVec k,
      (∀ j, j ≠ i → adjusted j = f j) ∧ tally adjusted (List.finRange n) = desired := by
  let old := tally f (List.finRange n)
  let diff := old ^^^ desired
  refine ⟨fun j => if j = i then f j ^^^ diff else f j, fun j ne => by simp [ne], ?_⟩
  rw [flip_tally f i diff _ (List.nodup_finRange n)]
  simp [diff, old, ← BitVec.xor_assoc]

private noncomputable def select (votes : Fin n → Ballot n pool) (k : BitVec pool.length) : V := by
  classical
  let good := allowed G pool (approved G pool votes)
  let fallback := Classical.choose (allowed_some G L pool fin votes)
  exact match pool[k.toNat]? with
    | none => fallback
    | some v => if good v then v else fallback

private theorem select_allowed (votes : Fin n → Ballot n pool) (k) :
    allowed G pool (approved G pool votes) (select G L pool fin votes k) := by
  classical
  unfold select
  dsimp only
  split
  · exact Classical.choose_spec (allowed_some G L pool fin votes)
  · split <;> first | assumption | exact Classical.choose_spec (allowed_some G L pool fin votes)

private noncomputable def key (v : V) := by
  classical
  exact BitVec.ofNat pool.length (pool.idxOf v)

include full in
private theorem select_key (votes : Fin n → Ballot n pool) (v : V)
    (ok : allowed G pool (approved G pool votes) v) :
    select G L pool fin votes (key pool v)=v := by
  classical
  have lt := List.idxOf_lt_length_of_mem (full v)
  have fits : pool.idxOf v < 2^pool.length := Nat.lt_trans lt Nat.lt_two_pow_self
  have look : pool[pool.idxOf v]?=some v := List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf _⟩
  simp only [select,key,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,look,ok,↓reduceIte]

noncomputable def form : GameForm n V where
  Action := Action n pool
  available := ⟨⟨none,0⟩⟩
  finite := finite_actions pool
  outcome := fun a => select G L pool fin (fun i => (a i).down.1)
    (tally (fun i => (a i).down.2) (List.finRange _))

theorem outcome_support (joint : Fin n → Action n pool) :
    support G ((form G L pool fin).outcome joint) := (select_allowed G L pool fin _ _).1

theorem outsider (c : Coalition n) (notGrand : c≠grand n) : ∃ i : Fin n, ¬ Member c i := by
  classical
  apply Classical.byContradiction
  intro all
  apply notGrand
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have mem : Member c ⟨i,hi⟩ := Classical.byContradiction (fun no => all ⟨⟨i,hi⟩,no⟩)
  change c[i]=true at mem
  simpa [grand] using mem

include full in
theorem form_enforces (c : Coalition n) (X : Target V) :
    (form G L pool fin).Enforces c X ↔ G c X := by
  classical
  let F := form G L pool fin
  constructor
  · rintro ⟨offer,force⟩
    by_cases grandEq : c=grand n
    · subst c
      exact (grand_coalition_iff L fin X).mpr ⟨F.outcome offer,force offer (by simp),outcome_support G L pool fin offer⟩
    obtain ⟨j,out⟩ := outsider c grandEq
    let votes := fun i => if Member c i then (offer i).down.1 else none
    let bs := approved G pool votes
    have enf := response_target G L pool fin votes c (fun i no => by simp [votes,no])
    apply L.up c (allowed G pool bs) X _ enf
    intro v good
    let ticket := fun i => (offer i).down.2
    let old := tally ticket (List.finRange n)
    let diff := old ^^^ key pool v
    let changeVote := fun i => if i=j then ticket i ^^^ diff else ticket i
    let response := fun i => (⟨votes i,changeVote i⟩ : Action n pool)
    have total : tally changeVote (List.finRange n) = key pool v := by
      rw [show tally changeVote (List.finRange n)=_ from flip_tally ticket j diff _ (List.nodup_finRange n)]
      simp only [List.mem_finRange,↓reduceIte]
      change old ^^^ (old ^^^ key pool v) = _
      rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
    have result : F.outcome response = v := by
      change select G L pool fin votes (tally changeVote (List.finRange n)) = v
      rw [total,select_key G L pool fin full votes v good]
    have wins := force response (fun i hi => by
      have ne : i≠j := fun eq => out (eq ▸ hi)
      change Member c i at hi
      have voteEq : votes i=(offer i).down.1 := by unfold votes; split <;> first | rfl | contradiction
      change ULift.up (votes i,changeVote i)=offer i
      rw [voteEq]
      simp [changeVote,ticket,ne]
      rfl)
    exact result ▸ wins
  · intro h
    by_cases emptyC : c=0
    · subst c
      exact ⟨fun _ => ⟨none,0⟩,fun joint _ => (empty_coalition_iff L fin X).mp h _ (outcome_support G L pool fin joint)⟩
    obtain ⟨b,coal,targetEq⟩ := code_for pool full c X
    refine ⟨fun _ => ⟨some b,0⟩,fun joint agrees => ?_⟩
    let votes := fun i => (joint i).down.1
    have active : Active G pool votes b := by
      refine ⟨coal ▸ emptyC,?_,?_⟩
      · rw [coal,targetEq]; exact h
      · intro i mem
        exact congrArg (fun a : Action n pool => a.down.1) (agrees i (coal ▸ mem))
    have ok := select_allowed G L pool fin votes (tally (fun i => (joint i).down.2) (List.finRange n))
    exact targetEq ▸ ok.2 b ((approved_iff G pool votes b).mpr active)

end ATLstarPast.Effectivity.Reports

namespace ATLstarPast.Effectivity
universe u

/-- Finite representation of every one-step effectivity family. The outcome
uses only the support and has precisely the requested power for every coalition. -/
theorem finite_game_form {n : Nat} {V : Type u} {G : Coalition n → Target V → Prop}
    (L : Laws G) (fin : FinitelyMany V) :
    ∃ T : GameForm n V, (∀ joint, support G (T.outcome joint)) ∧
      ∀ c X, T.Enforces c X ↔ G c X := by
  obtain ⟨k,enumerate,onto⟩ := fin
  let pool := List.ofFn enumerate
  have finite : FinitelyMany V := ⟨k,enumerate,onto⟩
  have covers (x) : x∈pool := List.mem_ofFn.mpr (onto x)
  exact ⟨Reports.form G L pool finite,Reports.outcome_support G L pool finite,
    Reports.form_enforces G L pool finite covers⟩

end ATLstarPast.Effectivity


