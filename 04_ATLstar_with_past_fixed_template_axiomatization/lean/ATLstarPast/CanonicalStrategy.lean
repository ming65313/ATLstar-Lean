import ATLstarPast.CanonicalTypes
import ATLstarPast.GameForm
import ATLstarPast.OneStep

/-! The finite target formulas and the complete one-step descriptions of c7. -/
namespace ATLstarPast.CanonicalStrategy
open Expr BooleanReasoning CanonicalTypes Effectivity OneStep
variable {n : Nat}
local notation "F" => Formula n

/-- Encode a subset of the valuations of a finite list of proposition letters. -/
def alphabet (p : Nat) := (List.range (2^p)).map (BitVec.ofNat p)

theorem alphabet_mem {p} (a : BitVec p) : a∈alphabet p :=
  List.mem_map.mpr ⟨a.toNat,List.mem_range.mpr a.isLt,by simp⟩

theorem finite_alphabet (p : Nat) : FinitelyMany (BitVec p) :=
  ⟨2^p,fun i => BitVec.ofNat _ i.val,fun a => ⟨⟨a.toNat,a.isLt⟩,by simp⟩⟩

def letter (names : List (Formula n)) (a : BitVec names.length) : F :=
  (List.finRange names.length).foldr (fun (i : Fin names.length) tail =>
    conj (if a.getLsbD i then names[i] else neg (names[i])) tail) top

noncomputable def reading (names : List (Formula n)) (v : F → Prop) : BitVec names.length := by
  classical
  exact (BitVec.ofBoolListLE (names.map (fun j => decide (eval v j)))).cast (by simp)

theorem read_bit (names : List (Formula n)) (v : F → Prop) (i : Fin names.length) :
    (reading names v).getLsbD i=true ↔ eval v names[i] := by
  classical
  simp only [reading,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem letter_correct (names : List (Formula n)) (a : BitVec names.length) (v : F → Prop) :
    eval v (letter names a) ↔ reading names v=a := by
  classical
  have bits (xs : List (Fin names.length)) :
      eval v (xs.foldr (fun (i : Fin names.length) tail =>
        conj (if a.getLsbD i then names[i] else neg (names[i])) tail) top) ↔
        ∀ i∈xs, (reading names v).getLsbD i=a.getLsbD i := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons,eval_conj,ih,List.forall_mem_cons]
      apply and_congr_left
      intro _
      have h := read_bit names v i
      cases ha : a.getLsbD i <;> cases hr : (reading names v).getLsbD i <;>
        simp_all
  rw [letter,bits]
  constructor
  · intro yes
    exact BitVec.eq_of_getElem_eq fun j hj => yes ⟨j,hj⟩ (List.mem_finRange _)
  · intro eq i _
    rw [eq]

noncomputable def tau (names : List (Formula n)) (X : Target (BitVec names.length)) : F := by
  classical
  exact orList (((alphabet _).filter (fun a => decide (X a))).map (letter names))

theorem tau_correct (names : List (Formula n)) (X : Target (BitVec names.length)) (v : F → Prop) :
    eval v (tau names X) ↔ X (reading names v) := by
  classical
  simp only [tau,eval_orList,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨a,⟨_,ha⟩,rfl⟩,occurs⟩
    exact (letter_correct .. |>.mp occurs) ▸ ha
  · intro yes
    exact ⟨_,⟨_,⟨alphabet_mem _,yes⟩,rfl⟩,(letter_correct ..).mpr rfl⟩

/-- Which path formula the coalition is tested against. Both modes are
metatheorem parameters, with derivations in the same fixed calculus. -/
inductive Timing where
  | current
  | next
  deriving DecidableEq

def payload (timing : Timing) (a : F) : F :=
  match timing with
  | .current => a
  | .next => nextTime a

def query (timing : Timing) (c : Coalition n) (a : F) : F := can c (payload timing a)

theorem mapQuery (timing : Timing) (c : Coalition n) {a b : F} (law : Proves (imp a b)) :
    Proves (imp (query timing c a) (query timing c b)) := by
  cases timing
  · exact mapCan c law
  · exact mapStep c law

private theorem liveQuery (timing : Timing) (c : Coalition n) : Proves (query timing c (top : F)) := by
  cases timing
  · exact canTop c
  · exact live c

private theorem safeQuery (timing : Timing) (c : Coalition n) : Proves (neg (query timing c (bot : F))) := by
  cases timing
  · exact denies c Propositional.Axiom.truth.proves
  · exact safe c

private theorem mergeQuery (timing : Timing) (c e : Coalition n)
    (disjoint : c &&& e = 0) (a b : F) :
    Proves (imp (conj (query timing c a) (query timing e b)) (query timing (c ||| e) (conj a b))) := by
  cases timing
  · exact mergeCan c e disjoint a b
  · exact mergeStep c e disjoint a b

private theorem maximalQuery (timing : Timing) (a : F) :
    Proves (imp (neg (query timing 0 (neg a))) (query timing (grand n) a)) := by
  cases timing
  · have law : Proves (iffF (query .current (grand n) a) (neg (query .current 0 (neg a)))) :=
      grandCan a
    exact fromOne law (by simp; grind)
  · exact OneStep.maximal a

/-- Enumerate all coalition/target tests, including the empty coalition and empty target. -/
noncomputable def tests (timing : Timing) (names : List (Formula n)) : List F :=
  let pool := alphabet names.length
  (List.finRange (Reports.catalog (n:=n) pool).length).map fun b =>
    query timing (Reports.group pool b) (tau names (Reports.target pool b))

theorem test_mem (timing : Timing) (names : List (Formula n)) (c : Coalition n) (X : Target (BitVec names.length)) :
    query timing c (tau names X)∈tests timing names := by
  obtain ⟨b,hc,hX⟩ := Reports.code_for (pool:=alphabet names.length) alphabet_mem c X
  exact List.mem_map.mpr ⟨b,List.mem_finRange b,by rw [hc,hX]⟩

/-- The sign assigned by a fine type to a one-query timing test. -/
noncomputable def powers (timing : Timing) (names : List (Formula n)) (d : F) (c : Coalition n)
    (X : Target (BitVec names.length)) := Member d (query timing c (tau names X))

theorem type_laws (timing : Timing) (names : List (Formula n)) {d : F} (cube : d∈cubes (tests timing names))
    (consistent : Consistent d) : Laws (powers timing names d) := by
  classical
  have sign (v : F → Prop) (dv : eval v d) (c : Coalition n) (X : Target (BitVec names.length)) :
      powers timing names d c X ↔ eval v (query timing c (tau names X)) :=
    decides cube (test_mem timing names c X) v dv
  have promote {c : Coalition n} {X Y : Target (BitVec names.length)} (inc : Included X Y) :
      Proves (imp (query timing c (tau names X)) (query timing c (tau names Y))) :=
    mapQuery timing c (tautology _ (fun v =>
      (eval_imp ..).mpr (fun h => (tau_correct ..).mpr (inc _ ((tau_correct ..).mp h)))))
  constructor
  · intro c
    have yes : Proves (query timing c (top : F)) := liveQuery timing c
    have goal : Proves (query timing c (tau names whole)) :=
      yes.mp (mapQuery timing c (tautology _ (fun v =>
        (eval_imp ..).mpr (fun _ => (tau_correct ..).mpr True.intro))))
    obtain ⟨v,dv,h⟩ := assignment consistent [query timing c (tau names whole)] (by simpa using goal)
    exact (sign v dv c whole).mpr (h _ (by simp))
  · intro c bad
    have no : Proves (neg (query timing c (bot : F))) := safeQuery timing c
    have reduce : Proves (imp (query timing c (tau names empty)) (query timing c bot)) :=
      mapQuery timing c (tautology _ (fun v =>
        (eval_imp ..).mpr (fun h => ((tau_correct ..).mp h : False).elim)))
    obtain ⟨v,dv,h⟩ := assignment consistent [imp (query timing c (tau names empty)) (query timing c bot), neg (query timing c bot)] (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact reduce
      · exact no)
    exact (h _ (by simp) : eval v (neg (query timing c bot)))
      ((eval_imp ..).mp (h _ (by simp)) ((sign v dv c empty).mp bad))
  · intro c X Y included yes
    obtain ⟨v,dv,rule⟩ := assignment consistent [imp (query timing c (tau names X)) (query timing c (tau names Y))]
      (by simpa using promote (c := c) included)
    exact (sign v dv c Y).mpr ((eval_imp ..).mp (rule _ (by simp)) ((sign v dv c X).mp yes))
  · intro c e X Y disjoint hx hy
    let a : F := tau names X
    let b : F := tau names Y
    have merge : Proves (imp (conj (query timing c a) (query timing e b)) (query timing (c ||| e) (conj a b))) :=
      mergeQuery timing c e disjoint a b
    have rewriteTarget : Proves (imp (query timing (c ||| e) (conj a b)) (query timing (c ||| e) (tau names (meet X Y)))) :=
      mapQuery timing _ (tautology _ (fun v =>
        (eval_imp ..).mpr (fun h => (tau_correct ..).mpr ⟨(tau_correct ..).mp h.1,(tau_correct ..).mp h.2⟩)))
    obtain ⟨v,dv,h⟩ := assignment consistent
      [imp (conj (query timing c a) (query timing e b)) (query timing (c ||| e) (conj a b)),
        imp (query timing (c ||| e) (conj a b)) (query timing (c ||| e) (tau names (meet X Y)))]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact merge
        · exact rewriteTarget)
    exact (sign v dv _ _).mpr ((eval_imp v (query timing (c ||| e) (conj a b)) _).mp (h _ (by simp)) ((eval_imp v (conj (query timing c a) (query timing e b)) _).mp (h _ (by simp))
      ⟨(sign v dv c X).mp hx,(sign v dv e Y).mp hy⟩))
  · intro X absent
    let a : F := tau names X
    let complement : Target (BitVec names.length) := fun v => ¬ X v
    have grandAxiom : Proves (imp (neg (query timing 0 (neg a))) (query timing (grand n) a)) :=
      maximalQuery timing a
    have complementRule : Proves (imp (query timing 0 (neg a)) (query timing 0 (tau names complement))) :=
      mapQuery timing 0 (tautology _ (fun v => (eval_imp ..).mpr
        (fun h => (tau_correct ..).mpr (fun yes => h ((tau_correct ..).mpr yes)))))
    obtain ⟨v,dv,h⟩ := assignment consistent
      [imp (neg (query timing 0 (neg a))) (query timing (grand n) a),
        imp (query timing 0 (neg a)) (query timing 0 (tau names complement))] (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact grandAxiom
      · exact complementRule)
    apply (sign v dv _ _).mpr
    change eval v (query timing (grand n) a)
    apply (eval_imp v (neg (query timing 0 (neg a))) (query timing (grand n) a)).mp (h _ List.mem_cons_self)
    exact fun negStep => absent ((sign v dv 0 complement).mpr ((eval_imp v (query timing 0 (neg a)) _).mp (h _ (by simp)) negStep))


/-- A consistent requirement admits a fine refinement that realizes all its
positive and negative one-query timing signs in a single finite game form. -/
theorem refine_with_game_form (timing : Timing) {base : F} (consistent : Consistent base)
    (names : List (Formula n)) :
    ∃ d ∈ cubes (tests timing names), Consistent (conj base d) ∧
      ∃ T : GameForm n (BitVec names.length),
        (∀ joint, Effectivity.support (powers timing names d) (T.outcome joint)) ∧
        ∀ c X, T.Enforces c X ↔ powers timing names d c X := by
  obtain ⟨d, refined⟩ := choose_initial (tests timing names) consistent
  exact ⟨d.val, d.property.1, refined,
    finite_game_form (type_laws timing names d.property.1 d.property.2) (finite_alphabet _)⟩



/-- A supported label is possible for the grand coalition under the
signed description. This is one implication of the original calculus. -/
theorem supported_grand (timing : Timing) {d : F} (consistent : Consistent d)
    (names : List F) (a : BitVec names.length) (cube : d ∈ cubes (tests timing names))
    (allowed : Effectivity.support (powers timing names d) a) :
    Proves (imp d (query timing (Effectivity.grand n) (letter names a))) := by
  let target : Target (BitVec names.length) := fun v => v = a
  have hasPower : powers timing names d (Effectivity.grand n) target :=
    (grand_coalition_iff (type_laws timing names cube consistent) (finite_alphabet _) target).mpr
      ⟨a, rfl, allowed⟩
  have readLabel : Proves (imp (tau names target) (letter names a)) :=
    tautology _ (fun v => (eval_imp ..).mpr (fun hit =>
      (letter_correct ..).mpr ((tau_correct ..).mp hit)))
  exact fromOne (mapQuery timing (Effectivity.grand n) readLabel) (fun v push =>
    (eval_imp ..).mpr (fun here => (eval_imp ..).mp push (hasPower v here)))

/-- A supported outcome label is compatible with the full source
description, including its history tests. -/
theorem supported_successor (timing : Timing) {base d : F} (state : Formula.isState (conj base d) = true)
    (consistent : Consistent (conj base d)) (names : List (Formula n)) (a : BitVec names.length)
    (cube : d ∈ cubes (tests timing names)) (allowed : Effectivity.support (powers timing names d) a) :
    Consistent (conj (conj base d) (payload timing (letter names a))) := by
  intro impossible
  let current := conj base d
  let label := letter names a
  have consistentFine : Consistent d :=
    fun no => consistent (fromOne no (by simp <;> grind))
  have some := supported_grand timing consistentFine names a cube allowed
  have separate := extractState (Effectivity.grand n) ⟨current, state⟩ (payload timing label)
  have must : Proves (imp current (can (Effectivity.grand n) (conj current (payload timing label)))) := by
    apply fromTwo some separate
    change ∀ v, eval v (imp d (query timing (Effectivity.grand n) label)) →
      eval v (iffF (can (Effectivity.grand n) (conj current (payload timing label)))
        (conj current (query timing (Effectivity.grand n) label))) →
      eval v (imp current (can (Effectivity.grand n) (conj current (payload timing label))))
    simp [current]
    grind
  exact consistent (fromTwo must (denies (Effectivity.grand n) impossible) (fun v gives refutes here =>
    refutes ((eval_imp ..).mp gives here)))

theorem tests_state (timing : Timing) (names : List (Formula n)) {test : F} (mem : test ∈ tests timing names) :
    test.isState = true := by
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp mem
  rfl

theorem cube_state {d : F} (fs : List F) (flags : ∀ f ∈ fs, f.isState = true)
    (mem : d ∈ cubes fs) : d.isState = true := by
  induction fs generalizing d with
  | nil =>
    have eq : d = top := by simpa [cubes] using mem
    exact eq ▸ rfl
  | cons a fs ih =>
    obtain ⟨b, hb, rfl | rfl⟩ := mem_cubes.mp mem <;>
      exact Bool.and_eq_true_iff.mpr ⟨flags a (by simp),
        ih (fun f hf => flags f (List.mem_cons_of_mem _ hf)) hb⟩

/-- Jointly realize every one-query timing sign, with compatibility of every
concrete outcome inherited from the original history-dependent state test. -/
theorem refine_with_compatible_outcomes (timing : Timing) {base : F} (state : base.isState = true)
    (consistent : Consistent base) (names : List (Formula n)) :
    ∃ d ∈ cubes (tests timing names), Consistent (conj base d) ∧
      ∃ T : GameForm n (BitVec names.length),
        (∀ joint, Consistent (conj (conj base d) (payload timing (letter names (T.outcome joint))))) ∧
        ∀ c X, T.Enforces c X ↔ powers timing names d c X := by
  obtain ⟨d, mem, fine, T, supported, exactPowers⟩ := refine_with_game_form timing consistent names
  have stateFine : Formula.isState (conj base d) = true :=
    Bool.and_eq_true_iff.mpr ⟨state, cube_state _ (fun _ hf => tests_state timing names hf) mem⟩
  exact ⟨d, mem, fine, T,
    fun joint => supported_successor timing stateFine fine names (T.outcome joint) mem (supported joint),
    exactPowers⟩

/-- A next-step refinement is the successor-label specialization. -/
theorem refine_state_with_compatible_outcomes {base : F} (state : base.isState = true)
    (consistent : Consistent base) (names : List (Formula n)) :
    ∃ d ∈ cubes (tests .next names), Consistent (conj base d) ∧
      ∃ T : GameForm n (BitVec names.length),
        (∀ joint, Consistent (conj (conj base d) (nextTime (letter names (T.outcome joint))))) ∧
        ∀ c X, T.Enforces c X ↔ powers .next names d c X :=
  refine_with_compatible_outcomes .next state consistent names


/-- The outcome set on which one listed target is true. -/
def accepts (names : List F) (goal : F) : Target (BitVec names.length) :=
  fun code => code.getLsbD (names.idxOf goal) = true

theorem accepts_reading (names : List F) {a : F} (mem : a ∈ names) (v : F → Prop) :
    accepts names a (reading names v) ↔ eval v a := by
  let index : Fin names.length := ⟨names.idxOf a, List.idxOf_lt_length_of_mem mem⟩
  have fromList : names[index.val] = a := List.getElem_idxOf _
  have bit := read_bit names v index
  change (reading names v).getLsbD index.val = true ↔ eval v names[index.val] at bit
  rw [fromList] at bit
  exact bit

theorem query_listed (timing : Timing) (names : List F) (c : Coalition n) {a : F} (mem : a ∈ names) :
    Proves (iffF (query timing c a) (query timing c (tau names (accepts names a)))) := by
  let table := tau names (accepts names a)
  have reads (v : F → Prop) : eval v table ↔ eval v a :=
    (tau_correct names (accepts names a) v).trans (accepts_reading names mem v)
  have to : Proves (imp a table) :=
    tautology _ (fun v => (eval_imp ..).mpr (reads v).mpr)
  have back : Proves (imp table a) :=
    tautology _ (fun v => (eval_imp ..).mpr (reads v).mp)
  exact fromTwo (mapQuery timing c to) (mapQuery timing c back) (by simp; grind)

end ATLstarPast.CanonicalStrategy


