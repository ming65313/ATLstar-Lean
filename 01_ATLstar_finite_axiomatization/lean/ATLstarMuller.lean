import ATLstarLTL

/-! Finite deterministic tables of c3. The state at time k precedes the
letter at k. Acceptance depends on the set of states occurring infinitely
often. Aperiodicity is checked on every state, including unreachable ones. -/
namespace ATLstar.Automata
variable {A B Q R : Type}

def Inf (r : Nat → Q) (q : Q) := ∀ k, ∃ j, k≤j ∧ r j=q

private theorem eventually_absent {r : Nat → Q} {q} (h : ¬ Inf r q) :
    ∃ k, ∀ j, k≤j → r j≠q := by
  classical
  apply Classical.byContradiction
  intro no
  apply h
  intro k
  exact Classical.byContradiction (fun none => no ⟨k,fun j hj eq => none ⟨j,hj,eq⟩⟩)

private theorem finite_bound (xs : List R) (bad : R → Nat → Prop)
    (bounded : ∀ x ∈ xs, ∃ k, ∀ j, k≤j → ¬ bad x j) :
    ∃ k, ∀ x ∈ xs, ∀ j, k≤j → ¬ bad x j := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,head⟩ := bounded x (by simp)
    obtain ⟨l,tail⟩ := ih (fun z hz => bounded z (List.mem_cons_of_mem _ hz))
    refine ⟨max k l,fun z hz j hj => ?_⟩
    rcases List.mem_cons.mp hz with rfl | mem
    · exact head j (by omega)
    · exact tail z mem j (by omega)

/-- Taking a projection commutes with infinitely recurring states when the
other coordinate ranges over a finite set. -/
theorem inf_pair (r : Nat → Q) (s : Nat → R) (states : List R) (full : ∀ t, t∈states) (q) :
    Inf r q ↔ ∃ t, Inf (fun j => (r j,s j)) (q,t) := by
  classical
  constructor
  · intro inf
    apply Classical.byContradiction
    intro none
    obtain ⟨k,off⟩ := finite_bound states (fun t j => (r j,s j)=(q,t))
      (fun t _ => eventually_absent (r:=fun j => (r j,s j)) (q:=(q,t)) (fun h => none ⟨t,h⟩))
    obtain ⟨j,hj,eq⟩ := inf k
    exact off _ (full (s j)) j hj (Prod.ext eq rfl)
  · rintro ⟨t,inf⟩ k
    obtain ⟨j,hj,eq⟩ := inf k
    exact ⟨j,hj,congrArg Prod.fst eq⟩

def power (f : Q → Q) : Nat → Q → Q
  | 0,q => q
  | k+1,q => f (power f k q)

def Aperiodic (step : Q → A → Q) := ∀ u : List A, u≠[] →
  ∃ k, 0<k ∧ ∀ q, power (fun s => u.foldl step s) k q = power (fun s => u.foldl step s) (k+1) q

theorem stable_later {f : Q → Q} {k : Nat} (eq : ∀ q, power f k q=power f (k+1) q)
    (j : Nat) (hj : k≤j) (q : Q) : power f j q=power f (j+1) q := by
  induction j with
  | zero => have same : k=0 := by omega
            exact same ▸ eq q
  | succ j ih =>
    by_cases h : k≤j
    · exact congrArg f (ih h)
    · have same : k=j+1 := by omega
      exact same ▸ eq q

structure Table (A : Type) where
  State : Type
  states : List State
  full : ∀ q, q∈states
  initial : State
  step : State → A → State
  accept : (State → Prop) → Prop
  stable : Aperiodic step

namespace Table
variable (M : Table A)

def runFrom (q : M.State) (w : Nat → A) : Nat → M.State
  | 0 => q
  | j+1 => M.step (runFrom q w j) (w j)

def Accepts (w : Nat → A) := M.accept (Inf (M.runFrom M.initial w))

def complement : Table A := { M with accept := fun U => ¬ M.accept U }

@[simp] theorem complement_accepts (w : Nat → A) : M.complement.Accepts w ↔ ¬ M.Accepts w := by
  have same (j : Nat) : M.complement.runFrom M.initial w j=M.runFrom M.initial w j := by
    induction j with | zero => rfl | succ j ih => exact congrArg (fun q => M.step q (w j)) ih
  exact not_congr (iff_of_eq (congrArg (fun r => M.accept (Inf r)) (funext same)))

def product (N : Table A) : Table A where
  State := M.State × N.State
  states := M.states.flatMap (fun q => N.states.map (fun t => (q,t)))
  full := fun (q,t) => List.mem_flatMap.mpr ⟨q,M.full q,List.mem_map.mpr ⟨t,N.full t,rfl⟩⟩
  initial := (M.initial,N.initial)
  step := fun (q,t) a => (M.step q a,N.step t a)
  accept := fun U => M.accept (fun q => ∃ t, U (q,t)) ∧ N.accept (fun t => ∃ q, U (q,t))
  stable := by
    intro u nonempty
    let both := fun (z : M.State × N.State) (a : A) => (M.step z.1 a,N.step z.2 a)
    have block (xs : List A) (z : M.State × N.State) :
        xs.foldl both z=(xs.foldl M.step z.1,xs.foldl N.step z.2) := by
      induction xs generalizing z with | nil => rfl | cons a xs ih => exact ih (both z a)
    have iter (k : Nat) (z : M.State × N.State) :
        power (fun s => u.foldl both s) k z =
          (power (fun s => u.foldl M.step s) k z.1,power (fun s => u.foldl N.step s) k z.2) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change u.foldl both (power _ k z) = _
        rw [ih,block]
        rfl
    obtain ⟨k,hk,eqM⟩ := M.stable u nonempty
    obtain ⟨l,_,eqN⟩ := N.stable u nonempty
    refine ⟨max k l,by omega,fun z => ?_⟩
    change power (fun s => u.foldl both s) _ z=power (fun s => u.foldl both s) _ z
    rw [iter,iter]
    exact Prod.ext (stable_later eqM _ (by omega) _) (stable_later eqN _ (by omega) _)

theorem product_run (N : Table A) (z : M.State × N.State) (w : Nat → A) (j) :
    (M.product N).runFrom z w j = (M.runFrom z.1 w j,N.runFrom z.2 w j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact congrArg (fun v : M.State × N.State => (M.step v.1 (w j),N.step v.2 (w j))) ih

theorem product_accepts (N : Table A) (w : Nat → A) :
    (M.product N).Accepts w ↔ M.Accepts w ∧ N.Accepts w := by
  let r := M.runFrom M.initial w
  let s := N.runFrom N.initial w
  have paired : (M.product N).runFrom (M.product N).initial w = fun j => (r j,s j) :=
    funext (M.product_run N _ w)
  have first : (fun q => ∃ t, Inf (fun j => (r j,s j)) (q,t)) = Inf r :=
    funext (fun q => propext (inf_pair r s N.states N.full q).symm)
  have second : (fun t => ∃ q, Inf (fun j => (r j,s j)) (q,t)) = Inf s := by
    funext t
    apply propext
    rw [inf_pair s r M.states M.full t]
    apply exists_congr
    intro q
    simp [Inf,Prod.ext_iff,and_comm]
  change (M.accept _ ∧ N.accept _) ↔ _
  rw [paired]
  exact and_congr (iff_of_eq (congrArg M.accept first)) (iff_of_eq (congrArg N.accept second))

/-- Restrict a larger input alphabet by forgetting tracks. -/
def preimage (p : B → A) : Table B where
  State := M.State
  states := M.states
  full := M.full
  initial := M.initial
  step := fun q b => M.step q (p b)
  accept := M.accept
  stable := by
    intro u nonempty
    have fold (xs : List B) (q : M.State) :
        xs.foldl (fun q b => M.step q (p b)) q = (xs.map p).foldl M.step q := by
      induction xs generalizing q with | nil => rfl | cons b xs ih => exact ih _
    simpa only [fold] using M.stable (u.map p) (by simpa using nonempty)

theorem preimage_accepts (p : B → A) (w : Nat → B) :
    (M.preimage p).Accepts w ↔ M.Accepts (fun j => p (w j)) := by
  have run (j) : (M.preimage p).runFrom M.initial w j=M.runFrom M.initial (fun k => p (w k)) j := by
    induction j with | zero => rfl | succ j ih => exact congrArg (fun q => M.step q (p (w j))) ih
  exact iff_of_eq (congrArg (fun r => M.accept (Inf r)) (funext run))
end Table
end ATLstar.Automata
