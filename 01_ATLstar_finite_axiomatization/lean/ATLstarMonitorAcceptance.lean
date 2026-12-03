import ATLstarMonitorCoding

/-! Relate the numbered LTL monitor's least recurring state to its path
formula, and internalize its correctness as a pure Hilbert derivation. -/
namespace ATLstar.Automata.Numbered
open Formula FineTypes FineTypes.Register StrategicGoal ModalDerivations
universe u
variable {n p : Nat} (N : Numbered (BitVec p)) (base : Nat)
local notation "F" => Formula n

def GoodRun (r : Nat → N.Idx) := ∃ i, N.good i=true ∧ Inf r i ∧ ∀ h,h<i → ¬Inf r h

noncomputable def parityFormula : F :=
  let ids := List.finRange (N.extra+1)
  let q := (N.register base).number (n:=n)
  orList ((ids.filter N.good).map fun i => conj (always (eventually (q i)))
    (andList ((ids.filter (fun h => decide (h<i))).map (fun h => eventually (always (neg (q h)))))))

theorem parity_pure : (N.parityFormula (n:=n) base).PureLTL := by
  apply (Formula.pure_orList _).mpr
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  have q (i : N.Idx) : ((N.register base).number (n:=n) i).PureLTL := IsBoolean_pure (tau_boolean ..)
  refine ⟨⟨True.intro,True.intro,q i⟩,(Formula.pure_andList _).mpr ?_⟩
  intro g hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨True.intro,True.intro,q j⟩

variable (M : CGS.{u} n) (w : M.Path)
noncomputable def observed (k : Nat) := N.decodeState base (label M (N.bits base) w k)

theorem parity_at (k) : M.Holds (N.parityFormula base) w k ↔ N.GoodRun (N.observed base M w) := by
  classical
  let q := (N.register base).number (n:=n)
  have bit (i : N.Idx) (j) : M.Holds (q i) w j ↔ N.observed base M w j=i := (N.register base).holds_number .. 
  have gf (i : N.Idx) : M.Holds (always (eventually (q i))) w k ↔ Inf (N.observed base M w) i := by
    simp only [M.holds_always,M.holds_eventually,bit]
    constructor
    · intro h j
      obtain ⟨t,lt,hit⟩ := h (max j k) (Nat.le_max_right ..)
      exact ⟨t,Nat.le_trans (Nat.le_max_left ..) lt,hit⟩
    · exact fun h j _ => h j
  have fg (i : N.Idx) : M.Holds (eventually (always (neg (q i)))) w k ↔ ¬ Inf (N.observed base M w) i := by
    simp only [M.holds_eventually,M.holds_always,M.holds_neg,bit]
    constructor
    · rintro ⟨t,_,never⟩ inf
      obtain ⟨j,le,hit⟩ := inf t
      exact never j le hit
    · intro absent
      apply Classical.byContradiction
      intro none
      apply absent
      intro j
      apply Classical.byContradiction
      intro never
      exact none ⟨max j k,Nat.le_max_right ..,fun l hl hit =>
        never ⟨l,Nat.le_trans (Nat.le_max_left ..) hl,hit⟩⟩
  unfold parityFormula
  simp only [M.holds_orList,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  change (∃ f, (∃ i, N.good i=true ∧ _=f) ∧ M.Holds f w k) ↔ _
  constructor
  · rintro ⟨_,⟨i,good,rfl⟩,actual⟩
    refine ⟨i,good,(gf i).mp actual.1,?_⟩
    intro j lt
    apply (fg j).mp
    exact (M.holds_andList ..).mp actual.2 _ (List.mem_map.mpr ⟨j,by simp [lt],rfl⟩)
  · rintro ⟨i,good,recurs,low⟩
    refine ⟨_,⟨i,good,rfl⟩,(gf i).mpr recurs,(M.holds_andList ..).mpr ?_⟩
    intro f hf
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hf
    exact (fg j).mpr (low j (by simpa using mem))

def Recognizes (f : LTL) := ∀ input w, (∀ k j, j<p → ((input k : BitVec p).getLsbD j=true ↔ w k j)) →
  (N.Accepts input ↔ f.holds w 0)

theorem run_from_reset (f : LTL) (reads : N.Recognizes f)
    (initial : M.Holds ((N.register base).number N.initial) w 0)
    (updates : M.Holds (always (N.register base).linearLaw) w 0) :
    M.Holds f.embed w 0 ↔ M.Holds (N.parityFormula base) w 0 := by
  let val := fun k (a : F) => M.Holds a w k
  let input := fun k => N.inputCode base (reading (N.names base) (val k))
  have tracks (k) : N.observed base M w k=N.run N.initial input k := by
    induction k with
    | zero => exact ((N.register base).holds_number ..).mp initial
    | succ k ih =>
      have advance := (N.register base).run_next M w k ((M.holds_always ..).mp updates k (Nat.zero_le _))
      change N.observed base M w (k+1)=N.step (N.currentCode base (reading (N.names base) (val k))) (input k) at advance
      rw [N.current_read] at advance
      exact advance.trans (congrArg (fun q => N.step q (input k)) ih)
  have meaning := LTL.holds_inst M w Formula.atom f 0
  rw [Formula.subst_id] at meaning
  rw [N.parity_at base M w 0,show N.observed base M w=N.run N.initial input from funext tracks]
  exact meaning.trans (reads input (fun k j => val k (atom j)) (fun k j hj => N.input_bit base (val k) j hj)).symm

theorem checked_run (f : LTL) (reads : N.Recognizes f) :
    Provable (imp (conj ((N.register base).number (n:=n) N.initial) (always (N.register base).linearLaw))
      (iffF f.embed (N.parityFormula base))) := by
  have q := IsBoolean_pure (tau_boolean (n:=n) (N.bits base) (fun b => N.decodeState base b=N.initial))
  have pure : (imp (conj ((N.register base).number (n:=n) N.initial) (always (N.register base).linearLaw))
      (iffF f.embed (N.parityFormula base))).PureLTL :=
    ⟨⟨q,True.intro,(N.register base).linear_pure⟩,⟨pure_embed _,N.parity_pure _⟩,⟨N.parity_pure _,pure_embed _⟩⟩
  apply Formula.PureLTL.provable.{0} pure
  intro A v k
  apply (A.holds_imp ..).mpr
  intro h
  apply (A.holds_iff ..).mpr
  let tail := A.suffix v k
  have atZero (a : F) : A.Holds a tail 0 ↔ A.Holds a v k := by simpa using A.holds_suffix a v k 0
  have zero := N.run_from_reset base A tail f reads ((atZero _).mpr h.1) ((atZero _).mpr h.2)
  exact (atZero _).symm.trans (zero.trans (atZero _))

end ATLstar.Automata.Numbered
