import ATLstarCounterMemory

/-! Decode the previous-vertex bits on the path provided by LC, and use
the actual memory rule to discharge them in (c-10.2). -/
namespace ATLstar.CounterMemory.Rows
open Formula BooleanReasoning ModalDerivations StrategicGoal FineTypes FineTypes.Register
variable {n m : Nat} (R : Rows n m) (base : Nat)
local notation "F" => Formula n

theorem gamma_pure : R.gamma.PureLTL := by
  refine ⟨⟨True.intro,IsBoolean_pure R.region_bool⟩,True.intro,(Formula.pure_andList _).mpr ?_⟩
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact ⟨IsBoolean_pure (R.sourceBool i),IsBoolean_pure (a:=R.dest i) (R.destBool i)⟩

theorem linear_path_pure : (R.linear base).PureLTL := by
  apply (Formula.pure_andList _).mpr
  intro f hf
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have h := IsBoolean_pure (R.sourceBool i)
  exact ⟨⟨h,True.intro⟩,⟨True.intro,h⟩⟩

theorem decode_path (overlap : ∀ i j v,eval v (R.source i) → eval v (R.source j) → R.dest i=R.dest j) :
    Entails (conj (always (R.linear base)) (always (R.admissible base))) R.gamma := by
  have pure : (imp (conj (always (R.linear base)) (always (R.admissible base))) R.gamma).PureLTL :=
    ⟨⟨⟨True.intro,R.linear_path_pure base⟩,True.intro,IsBoolean_pure (R.admissible_bool base)⟩,R.gamma_pure⟩
  apply Formula.PureLTL.provable.{0} pure
  intro M w k
  apply (M.holds_imp ..).mpr
  intro both
  have laws t (le : k≤t) (i : Fin m) : M.Holds (R.source i) w t ↔ M.Holds (cell base i) w (t+1) := by
    have h := (M.holds_always ..).mp both.1 t le
    apply (M.holds_iff (R.source i) (nextTime (cell base i)) w t).mp
    exact (M.holds_andList ..).mp h _ (List.mem_map.mpr ⟨_,R.entry base i,rfl⟩)
  have visits := (M.holds_always ..).mp both.2
  constructor
  · exact (M.holds_always ..).mpr (fun t le => (visits t le).1)
  · apply (M.holds_always ..).mpr
    intro t le
    apply (M.holds_andList ..).mpr
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    apply (M.holds_imp ..).mpr
    intro atI
    have bit := (laws t le i).mp atI
    rcases (M.holds_disj ..).mp (visits (t+1) (by omega)).2 with init | remembered
    · exact ((M.holds_andList ..).mp init _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩) bit).elim
    · obtain ⟨_,mem,hit⟩ := (M.holds_orList ..).mp remembered
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      have atJ := (laws t le j).mpr hit.1
      have eq := overlap i j _ ((eval_holds M w t _).mpr atI) ((eval_holds M w t _).mpr atJ)
      change M.Holds (R.dest i) w (t+1)
      rw [eq]
      exact hit.2

/-- A complete object-calculus derivation of the path assertion from the
one-step obligations, including freshness and state checks of M. -/
theorem path_rule (body : F) (steps : ∀ i, Entails (conj (ag body) (R.source i)) (ex (R.dest i)))
    (inside : ∀ i,Entails (R.dest i) R.region)
    (overlap : ∀ i j v,eval v (R.source i) → eval v (R.source j) → R.dest i=R.dest j) :
    Entails (conj (ag body) R.region) (somePath R.gamma) := by
  let source := conj (ag body) R.region
  let result := imp source (somePath R.gamma)
  let base := result.letters.foldr Nat.max 0 + 1
  have below (xs : List Nat) (j) (mem : j∈xs) : j≤xs.foldr Nat.max 0 := by
    induction xs with
    | nil => cases mem
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih h) (Nat.le_max_right ..)
  have fresh : avoids result (List.range' base m)=true := by
    apply List.all_eq_true.mpr
    intro j mem
    have lt : j<base := Nat.lt_succ_of_le (below _ j mem)
    have absent : j∉List.range' base m := fun h => (Nat.not_le_of_lt lt) (List.mem_range'_1.mp h).1
    simp [absent]
  have state : result.isState=true := by
    change ((true && R.region.isState) && true)=true
    simp [R.region_bool.state]
  have tests : (R.entries base).all (fun x => memoryTest (List.range' base m) x.2)=true := by
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact IsBoolean_memory (R.sourceBool i) _
  have checked : memoryClause (R.entries base) result=some ([imp (memoryCondition (R.entries base)) result],result) := by
    simp [memoryClause,R.keys,List.nodup_range',state,fresh,tests]
  have lookup : Entails (memoryCondition (R.entries base)) (ag (R.kernel base)) := by
    rw [R.memory_eq]; exact entails_right ..
  let memory := memoryCondition (R.entries base)
  have linear := chain (chain (entails_right source memory) lookup) (map_AG (linearize_updates (R.entries base)))
  have path := R.path_exists base body steps inside
  have actual := chain (chain (pair_under linear path) (mix_A_E ..)) (map_E (R.decode_path base overlap))
  have elim : Entails memory result := from_one actual (fun _ p => (eval_imp ..).mpr (fun x =>
    (eval_imp ..).mpr (fun y => (eval_imp ..).mp p ⟨y,x⟩)))
  exact .infer (.memory (R.entries base) result) _ _ checked (by simpa using elim)

end ATLstar.CounterMemory.Rows
